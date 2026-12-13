import GapStability

/-! Converse for a finite block after enforcing the duplicated output.
No iid condition is imposed on the simulator. Conditioned on the long
source, the two endpoint blocks have arbitrary independent laws. -/
noncomputable section
open GeoEntropy GeoEntropy.Roof Real
open scoped Classical
namespace TwoScale
variable {U V T : Type} [Fintype U] [Fintype V] [Fintype T]

theorem image_sum (p : Roof.Dist U) (f : U → T) (g : T → ℝ) :
    ∑ x, (imageLaw p f).q x * g x = ∑ i, p.q i * g (f i) := by
  simp only [imageLaw,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem image_le (p : Roof.Dist U) (f : U → T) : H (imageLaw p f) ≤ H p := by
  have edge (i : U) : p.q i ≤ (imageLaw p f).q (f i) := by
    dsimp [imageLaw]
    apply le_trans _ (Finset.single_le_sum
      (f := fun j => if f j = f i then p.q j else 0) (fun j _ => ?_) (Finset.mem_univ i))
    · simp
    · dsimp only
      split
      · exact p.nn _
      · exact le_rfl
  unfold H
  rw [image_sum p f (fun x => -log ((imageLaw p f).q x))]
  apply div_le_div_of_nonneg_right _ lp.le
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nn i).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hp (edge i))) hp.le

def compose (p : Roof.Dist U) (q : U → Roof.Dist T) : Roof.Dist T where
  q x := ∑ i, p.q i * (q i).q x
  nn _ := Finset.sum_nonneg fun i _ => mul_nonneg (p.nn _) ((q i).nn _)
  total := by rw [Finset.sum_comm]; simp [← Finset.mul_sum,Roof.Dist.total]

theorem compose_le (p : Roof.Dist U) (q : U → Roof.Dist T) :
    H (compose p q) ≤ H p + ∑ i, p.q i * H (q i) := by
  have le (i : U) (x : T) : p.q i * (q i).q x ≤ (compose p q).q x :=
    Finset.single_le_sum (f := fun j => p.q j * (q j).q x)
      (fun j _ => mul_nonneg (p.nn _) ((q j).nn _)) (Finset.mem_univ i)
  have piece (i : U) (x : T) :
      p.q i * (q i).q x * -log ((compose p q).q x) ≤
      p.q i * -log (p.q i) * (q i).q x + p.q i * ((q i).q x * -log ((q i).q x)) := by
    rcases (p.nn i).eq_or_lt with hz|hp
    · simp [← hz]
    rcases ((q i).nn x).eq_or_lt with hz|hq
    · simp [← hz]
    have b := log_le_log (mul_pos hp hq) (le i x)
    rw [log_mul hp.ne' hq.ne'] at b
    linarith [mul_le_mul_of_nonneg_left b (mul_pos hp hq).le]
  unfold H
  simp_rw [← mul_div_assoc,← Finset.sum_div,← add_div]
  apply div_le_div_of_nonneg_right _ lp.le
  dsimp only [compose]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => piece i x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,(q i).total,mul_one] at h'
  exact h'

variable {m : ℕ}
abbrev Block (m : ℕ) := Fin m → Bool

def bit (d : Roof.Dist (Block m)) (j : Fin m) := imageLaw d (fun x => x j)

def pOne (d : Roof.Dist (Block m)) (j : Fin m) := (bit d j).q true

theorem bit_range (d : Roof.Dist (Block m)) (j : Fin m) : pOne d j ∈ Set.Icc (0:ℝ) 1 := by
  have e := (bit d j).total
  rw [Fintype.sum_bool] at e
  exact ⟨(bit d j).nn _,by unfold pOne; linarith [(bit d j).nn false]⟩

theorem bit_entropy (d : Roof.Dist Bool) : H d = h (d.q true) := by
  have e := d.total
  rw [Fintype.sum_bool] at e
  rw [H,Fintype.sum_bool,h,show d.q false = 1 - d.q true by linarith]

theorem block_le (d : Roof.Dist (Block m)) :
    H d ≤ ∑ j, h (pOne d j) := by
  let q : Roof.Dist (Block m) := {
    q := fun x => ∏ j, (bit d j).q (x j)
    nn := fun _ => Finset.prod_nonneg fun j _ => (bit d j).nn _
    total := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one (fun j _ => (bit d j).total) }
  have nz (x : Block m) (hx : 0 < d.q x) (j : Fin m) : 0 < (bit d j).q (x j) := by
    dsimp [bit,imageLaw]
    apply lt_of_lt_of_le hx
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun y => @ite ℝ (y j = x j) (Classical.propDecidable _) (d.q y) 0) (fun y _ => ?_) (Finset.mem_univ x))
    · simp
    · dsimp only
      split
      · exact d.nn _
      · exact le_rfl
  apply (gibbs d q (fun x hx => Finset.prod_pos (s := Finset.univ) fun j _ => nz x hx j)).trans
  have e (x : Block m) : d.q x * -log (q.q x) =
      ∑ j, d.q x * -log ((bit d j).q (x j)) := by
    rcases (d.nn x).eq_or_lt with hz|hx
    · simp [← hz]
    dsimp [q]
    rw [Real.log_prod _ _ (fun j _ => (nz x hx j).ne'),← Finset.sum_neg_distrib,← Finset.mul_sum]
  simp_rw [e]
  rw [Finset.sum_comm,Finset.sum_div]
  apply le_of_eq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pOne,← bit_entropy,H]
  exact congrArg (· / log 2) (image_sum d (fun y => y j)
    (fun z => -log ((bit d j).q z))).symm

/-- The middle source is the AB-only seed. The endpoint C may use its own
    private randomness, including all other seeds after repairing the copy. -/
structure Model (m : ℕ) where
  U : Type
  V : Type
  [fu : Fintype U]
  [fv : Fintype V]
  long : Roof.Dist U
  middle : Roof.Dist V
  encoder : U → V → Block m
  last : U → Roof.Dist (Block m)

attribute [instance] Model.fu Model.fv

namespace Model
variable (z : Model m)
def first (u : z.U) := imageLaw z.middle (z.encoder u)
def out := compose z.long (fun u => tensor (z.first u) (z.last u))
def seedCost := H z.out + 2 * H z.long + H z.middle

def time (hm : 0 < m) : Roof.Dist (Fin m) where
  q _ := (m : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [show (m:ℝ) ≠ 0 by positivity]

def summary (hm : 0 < m) : Summary where
  I := z.U × Fin m
  w := tensor z.long (time hm)
  a i := pOne (z.first i.1) i.2
  c i := pOne (z.last i.1) i.2
  d _ := 0
  b _ := 0
  pa _ := bit_range _ _
  pc _ := bit_range _ _
  pd _ := ⟨le_rfl,zero_le_one⟩
  pb _ := ⟨le_rfl,zero_le_one⟩
  acEntropy := H z.out / m
  base := H z.out / m
  shared := (H z.long + H z.middle) / m
  long := H z.long / m

theorem avgTime (hm : 0 < m) (g : z.U × Fin m → ℝ) :
    (z.summary hm).avg g = (∑ u, z.long.q u * ∑ j, g (u,j)) / m := by
  change (∑ i : z.U × Fin m, (z.long.q i.1 * (m : ℝ)⁻¹) * g i) = _
  rw [Fintype.sum_prod_type,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv]
  ring

theorem accounting (hm : 0 < m) : (z.summary hm).Accounting := by
  have main : H z.out ≤ H z.long + ∑ u, z.long.q u * (H (z.first u) + H (z.last u)) := by
    have h := compose_le z.long (fun u => tensor (z.first u) (z.last u))
    simp_rw [entropy_product] at h
    exact h
  have mp : 0 < (m:ℝ) := by positivity
  refine ⟨le_rfl,?_,?_⟩
  · rw [avgTime]
    change H z.out / m ≤ H z.long / m +
      (∑ u, z.long.q u * ∑ j, (h (pOne (z.first u) j) + h (pOne (z.last u) j))) / m
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ mp.le
    apply main.trans
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (block_le _) (block_le _)) (z.long.nn _)
  · rw [avgTime]
    change H z.out / m ≤ (H z.long + H z.middle) / m +
      (∑ u, z.long.q u * ∑ j, (h 0 + h (pOne (z.last u) j))) / m
    rw [← add_div,add_assoc]
    apply div_le_div_of_nonneg_right _ mp.le
    apply main.trans
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ u, z.long.q u * (H z.middle + ∑ j, h (pOne (z.last u) j)) := by
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          (add_le_add (image_le z.middle (z.encoder u)) (block_le _)) (z.long.nn _)
      _ = _ := by
        simp only [hZero,zero_add,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
          z.long.total,one_mul]

theorem cost_eq (hm : 0 < m) : (z.summary hm).cost = z.seedCost / m := by
  dsimp [Summary.cost,summary,seedCost]
  ring
def event {T : Type} [Fintype T] (p : Roof.Dist T) (e : T → Prop) [DecidablePred e] :=
  ∑ y, if e y then p.q y else 0

theorem coord (d : Roof.Dist (Block m)) (j : Fin m) :
    (∑ x, if x j = true then d.q x else 0) = pOne d j := by
  unfold pOne bit imageLaw
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x j = true <;> simp [hx]

theorem hit (j : Fin m) :
    event z.out (fun x => x.1 j = true) =
      ∑ u, z.long.q u * pOne (z.first u) j := by
  unfold event out
  dsimp only [compose,tensor]
  have aux (x : Block m × Block m) :
      (if x.1 j = true then ∑ u, z.long.q u * ((z.first u).q x.1 * (z.last u).q x.2) else 0)
       = ∑ u, z.long.q u * ((if x.1 j = true then (z.first u).q x.1 else 0) * (z.last u).q x.2) := by
    by_cases hx : x.1 j = true <;> simp [hx]
  simp_rw [aux]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,(z.last u).total,mul_one]
  rw [coord]

theorem forbidden (j : Fin m) :
    event z.out (fun x => x.1 j = true ∧ x.2 j = true) =
      ∑ u, z.long.q u * (pOne (z.first u) j * pOne (z.last u) j) := by
  unfold event out
  dsimp only [compose,tensor]
  have aux (x : Block m × Block m) :
      (if x.1 j = true ∧ x.2 j = true then
        ∑ u, z.long.q u * ((z.first u).q x.1 * (z.last u).q x.2) else 0) =
        ∑ u, z.long.q u * ((if x.1 j = true then (z.first u).q x.1 else 0) *
          (if x.2 j = true then (z.last u).q x.2 else 0)) := by
    by_cases hx : x.1 j = true <;> by_cases hy : x.2 j = true <;> simp [hx,hy]
  simp_rw [aux]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  rw [coord,coord]
theorem aggregate (hm : 0 < m) {ε : ℝ} (he : 0 ≤ ε)
    (hh : H (Roof.dist P) - ε ≤ H z.out / m)
    (ha : ∀ j : Fin m, 1/2 - ε ≤ event z.out (fun x => x.1 j = true))
    (hf : ∀ j : Fin m, event z.out (fun x => x.1 j = true ∧ x.2 j = true) ≤ ε) :
    (z.summary hm).Errors ε := by
  have mp : (0:ℝ) < m := by positivity
  refine ⟨hh,?_,?_,?_⟩
  · rw [avgTime,le_div_iff₀ mp]
    change _ ≤ ∑ u, z.long.q u * ∑ j, pOne (z.first u) j
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have b := Finset.sum_le_sum (s := Finset.univ) fun j _ => ha j
    simp_rw [hit] at b
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using b
  · rw [avgTime,div_le_iff₀ mp]
    change (∑ u, z.long.q u * ∑ j, (pOne (z.first u) j * pOne (z.last u) j)) ≤ _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have b := Finset.sum_le_sum (s := Finset.univ) fun j _ => hf j
    simp_rw [forbidden] at b
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using b
  · simp [Summary.avg,summary,he]

theorem block_converse {η : ℝ} (hp : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (_ : 0 < n) (p : Model n) (ε : ℝ), 0 ≤ ε →
      H (Roof.dist P) - ε ≤ H p.out / n →
      (∀ j : Fin n, 1/2 - ε ≤ event p.out (fun x => x.1 j = true)) →
      (∀ j : Fin n, event p.out (fun x => x.1 j = true ∧ x.2 j = true) ≤ ε) →
      2*L - 2*η - K*ε ≤ p.seedCost / n := by
  obtain ⟨K,hK,bound⟩ := uniform_converse hp
  refine ⟨K,hK,?_⟩
  intro n hn p ε he hh ha hf
  rw [← cost_eq p hn]
  exact bound _ _ (p.accounting hn) (p.aggregate hn he hh ha hf)

#print axioms accounting
#print axioms block_converse
end Model
end TwoScale
