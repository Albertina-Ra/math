import GapTV
import FreeClosure

/-! From arbitrary three-site block encoders to the repaired model.
Independent sources with equal delivery sets are bundled into one tuple. -/
noncomputable section
open GeoEntropy GeoEntropy.Roof Real Filter Topology
open scoped Classical
namespace TwoScale.Repair
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem nonnegative (p : Roof.Dist I) : 0 ≤ H p := by
  apply div_nonneg _ lp.le
  exact Finset.sum_nonneg fun i _ => mul_nonneg (p.nn i)
    (neg_nonneg.mpr (log_nonpos (p.nn i) (q_le p i)))

theorem expectation_ext {d e : Roof.Dist I} (h : ∀ g : I → ℝ,
    ∑ i, d.q i * g i = ∑ i, e.q i * g i) : d = e := by
  apply extLaw
  intro j
  simpa [mul_ite] using h (fun i => if i = j then 1 else 0)

theorem map_map (d : Roof.Dist I) (f : I → J) (g : J → K) :
    imageLaw (imageLaw d f) g = imageLaw d (fun i => g (f i)) := by
  apply expectation_ext
  intro u
  rw [image_sum,image_sum,image_sum]

theorem contraction (p q : Roof.Dist I) (f : I → J) :
    delta (imageLaw p f) (imageLaw q f) ≤ delta p q := by
  unfold delta
  dsimp only [imageLaw]
  simp_rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_eq_single (f := fun j =>
    |(if f i = j then p.q i else 0) - (if f i = j then q.q i else 0)|) (f i)]
  · simp
  · intro j hj
    simp [Ne.symm hj]

theorem triangle (p q r : Roof.Dist I) : delta p r ≤ delta p q + delta q r := by
  unfold delta
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

def miss (p : Roof.Dist I) (f g : I → J) :=
  ∑ i, p.q i * (if f i = g i then (0:ℝ) else 1)

theorem coupling (p : Roof.Dist I) (f g : I → J) :
    delta (imageLaw p f) (imageLaw p g) ≤ 2 * miss p f g := by
  unfold delta miss
  dsimp only [imageLaw]
  simp_rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : f i = g i
  · simp [h]
  rw [if_neg h,mul_one]
  calc
    _ ≤ ∑ j, ((if f i = j then p.q i else 0) + (if g i = j then p.q i else 0)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases a : f i = j <;> by_cases b : g i = j <;> simp [a,b,abs_of_nonneg (p.nn i),p.nn]
    _ = _ := by simp [Finset.sum_add_distrib,two_mul]

variable {m : ℕ}

abbrev Triple (m : ℕ) := Block m × Block m × Block m

def diag (x : Block m × Block m) : Triple m := (x.1,x.1,x.2)
def goal (m : ℕ) := imageLaw (target m) diag
def ends (x : Triple m) := (x.1,x.2.2)
def disagree (x : Triple m) := x.1 ≠ x.2.1

theorem clean (m : ℕ) : Model.event (goal m) disagree = 0 := by
  have e := image_sum (target m) diag (fun x => if disagree x then (1:ℝ) else 0)
  simpa [Model.event,goal,mul_ite,diag,disagree] using e

theorem ends_goal (m : ℕ) : imageLaw (goal m) ends = target m := by
  rw [goal,map_map]
  apply expectation_ext
  intro g
  rw [image_sum]
  rfl

/-- U reaches all three sites, R reaches the first two. L bundles A and AC
sources, M bundles B and BC sources, N is private to C. We even allow C
to read all of L and M, and drop their spatial surcharge. -/
structure Raw (m : ℕ) where
  U : Type
  R : Type
  L : Type
  M : Type
  N : Type
  [fu : Fintype U]
  [fr : Fintype R]
  [fl : Fintype L]
  [fm : Fintype M]
  [fn : Fintype N]
  u : Roof.Dist U
  r : Roof.Dist R
  l : Roof.Dist L
  b : Roof.Dist M
  n : Roof.Dist N
  A : U → R → L → Block m
  B : U → R → M → Block m
  C : U → L × M × N → Block m

attribute [instance] Raw.fu Raw.fr Raw.fl Raw.fm Raw.fn

namespace Raw
variable (z : Raw m)
abbrev Env := z.L × z.M × z.N
abbrev Sample := z.U × z.R × z.Env
def rest := tensor z.l (tensor z.b z.n)
def law := tensor z.u (tensor z.r z.rest)
def readout (s : z.Sample) : Triple m :=
  (z.A s.1 s.2.1 s.2.2.1,z.B s.1 s.2.1 s.2.2.2.1,z.C s.1 s.2.2)
def generated := imageLaw z.law z.readout
def bill := H z.law + 2 * H z.u + H z.r

def loss (u : z.U) (r : z.R) (v : Block m) :=
  ∑ x, z.l.q x * (if z.A u r x = v then (0:ℝ) else 1)

def mode (u : z.U) (r : z.R) : Block m :=
  (Finset.exists_min_image Finset.univ (z.loss u r) Finset.univ_nonempty).choose

theorem best (u : z.U) (r : z.R) (v : Block m) :
    z.loss u r (z.mode u r) ≤ z.loss u r v :=
  (Finset.exists_min_image Finset.univ (z.loss u r)
    Finset.univ_nonempty).choose_spec.2 v (Finset.mem_univ _)

theorem average (u : z.U) (r : z.R) :
    z.loss u r (z.mode u r) ≤ ∑ y, z.b.q y * z.loss u r (z.B u r y) := by
  calc
    _ = ∑ y, z.b.q y * z.loss u r (z.mode u r) := by
      rw [← Finset.sum_mul,z.b.total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (z.best _ _ _) (z.b.nn _)

def fix (s : z.Sample) := (z.mode s.1 s.2.1,z.C s.1 s.2.2)

theorem mismatch_bound :
    miss z.law (fun s => ends (z.readout s)) z.fix ≤ Model.event z.generated disagree := by
  have e := image_sum z.law z.readout (fun x => if disagree x then (1:ℝ) else 0)
  have rhs : Model.event z.generated disagree =
      ∑ s, z.law.q s * (if (z.readout s).1 = (z.readout s).2.1 then (0:ℝ) else 1) := by
    simpa [generated,Model.event,disagree,mul_ite,ite_not] using e
  rw [rhs,miss]
  simp only [law,rest,tensor,Fintype.sum_prod_type,readout,ends,fix,Prod.mk.injEq,
    and_true,mul_assoc,← Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (z.u.nn _)
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (z.r.nn _)
  have nc (c : ℝ) : ∑ i, z.n.q i * c = c := by rw [← Finset.sum_mul,z.n.total,one_mul]
  have bc (c : ℝ) : ∑ i, z.b.q i * c = c := by rw [← Finset.sum_mul,z.b.total,one_mul]
  dsimp only
  simp only [nc,bc]
  have b := z.average u r
  unfold loss at b
  simp_rw [Finset.mul_sum] at b
  rw [Finset.sum_comm] at b
  simp only [mul_left_comm (z.b.q _) (z.l.q _),← Finset.mul_sum] at b
  apply b.trans
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (z.l.nn x)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (z.b.nn i)
  exact le_of_eq (nc _).symm

def repaired : Model m where
  U := z.U
  V := z.R
  long := z.u
  middle := z.r
  encoder := z.mode
  last u := imageLaw z.rest (z.C u)

theorem repair_out : z.repaired.out = imageLaw z.law z.fix := by
  apply extLaw
  intro w
  dsimp only [repaired,Model.out,Model.first,compose,tensor,imageLaw,law]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : z.mode u r = w.1 <;> by_cases hf : z.C u x = w.2 <;>
    simp [fix,Prod.ext_iff,he,hf,mul_assoc]

theorem bill_bound : z.repaired.seedCost ≤ z.bill := by
  rw [Model.seedCost,bill,repair_out]
  exact add_le_add (add_le_add (image_le _ _) le_rfl) le_rfl

theorem distance_bound :
    delta (target m) z.repaired.out ≤ 3 * delta (goal m) z.generated := by
  have close := contraction (goal m) z.generated ends
  rw [ends_goal] at close
  have h := event_close (goal m) z.generated disagree
  rw [clean,zero_sub,abs_neg] at h
  have hne := (le_abs_self _).trans h
  apply (triangle _ (imageLaw z.generated ends) _).trans
  have c := coupling z.law (fun s => ends (z.readout s)) z.fix
  rw [generated,map_map,repair_out]
  have d := z.mismatch_bound
  unfold generated at close hne d
  rw [map_map] at close
  linarith only [close,hne,c,d]

theorem converse {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (g : ∀ k, Raw (n k))
    (ht : Tendsto (fun k => delta (goal (n k)) (g k).generated) atTop (𝓝 0))
    {rate : ℝ} (hr : rate < log 9 / log 2) :
    ∀ᶠ k in atTop, rate < (g k).bill / n k := by
  have hc : Tendsto (fun k => delta (target (n k)) (g k).repaired.out) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k => 3 * delta (goal (n k)) (g k).generated) atTop (𝓝 0) from
        by simpa using ht.const_mul 3)
    · exact fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact fun k => (g k).distance_bound
  filter_upwards [tv_converse hn (fun k => (g k).repaired) hc hr] with k h
  exact h.trans_le (div_le_div_of_nonneg_right (g k).bill_bound (by positivity))
end Raw

/-- Canonical unbundled three-site network. Each of the seven nonempty
delivery sets carries a finite independent source with an arbitrary alphabet. -/
structure Network (m : ℕ) where
  U : Type
  R : Type
  AC : Type
  BC : Type
  A : Type
  B : Type
  C : Type
  [fu : Fintype U]
  [fr : Fintype R]
  [fac : Fintype AC]
  [fbc : Fintype BC]
  [fa : Fintype A]
  [fb : Fintype B]
  [fc : Fintype C]
  u : Roof.Dist U
  r : Roof.Dist R
  ac : Roof.Dist AC
  bc : Roof.Dist BC
  a : Roof.Dist A
  b : Roof.Dist B
  c : Roof.Dist C
  first : U → R → AC → A → Block m
  second : U → R → BC → B → Block m
  third : U → AC → BC → C → Block m

attribute [instance] Network.fu Network.fr Network.fac Network.fbc Network.fa Network.fb Network.fc

namespace Network
variable (z : Network m)
def bundle : Raw m where
  U := z.U
  R := z.R
  L := z.AC × z.A
  M := z.BC × z.B
  N := z.C
  u := z.u
  r := z.r
  l := tensor z.ac z.a
  b := tensor z.bc z.b
  n := z.c
  A u r x := z.first u r x.1 x.2
  B u r y := z.second u r y.1 y.2
  C u t := z.third u t.1.1 t.2.1.1 t.2.2

def output := z.bundle.generated
def invoice := 3 * H z.u + 2 * H z.r + 3 * H z.ac + 2 * H z.bc + H z.a + H z.b + H z.c

theorem pays : z.bundle.bill ≤ z.invoice := by
  dsimp only [Raw.bill,Raw.law,Raw.rest,bundle,invoice]
  simp_rw [entropy_product]
  linarith [nonnegative z.ac,nonnegative z.bc]

theorem full_converse {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (g : ∀ k, Network (n k))
    (ht : Tendsto (fun k => delta (goal (n k)) (g k).output) atTop (𝓝 0))
    {rate : ℝ} (hr : rate < log 9 / log 2) :
    ∀ᶠ k in atTop, rate < (g k).invoice / n k := by
  filter_upwards [Raw.converse hn (fun k => (g k).bundle) ht hr] with k h
  exact h.trans_le (div_le_div_of_nonneg_right (g k).pays (by positivity))

theorem full_gap {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (g : ∀ k, Network (n k))
    (ht : Tendsto (fun k => delta (goal (n k)) (g k).output) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, geometric linePrice X P + (log 9 / log 2 - 3)/2 <
      (g k).invoice / n k := by
  apply full_converse hn g ht
  linarith [oldValue,separation.2.2]
end Network

#print axioms Raw.mismatch_bound
#print axioms Raw.repair_out
#print axioms Raw.bill_bound
#print axioms Raw.distance_bound
#print axioms Network.full_converse
#print axioms Network.full_gap
end TwoScale.Repair
