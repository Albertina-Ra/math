import TreeGeometry

/-! The AND test. After fixing the all-recipient source, the A-observers
see the two edge variables. The terminals may share arbitrary additional
randomness. They must use the same local functions on every realization. -/
noncomputable section
open Real GeoEntropy.Roof
open scoped Classical
namespace GeoEntropy.Tree.Gate
abbrev Bits := Bool × Bool
abbrev Prob := Roof.Dist Bits

variable {I T : Type} [Fintype I] [Fintype T]

def avg (d : Roof.Dist T) (f : T → ℝ) := ∑ t, d.q t * f t

def blend (w : Roof.Dist I) (d : I → Prob) : Prob where
  q t := ∑ i, w.q i * (d i).q t
  nn t := Finset.sum_nonneg fun i _ => mul_nonneg (w.nn i) ((d i).nn _)
  total := by rw [Finset.sum_comm]; simp [← Finset.mul_sum,Roof.Dist.total,w.total]

theorem tower (w : Roof.Dist I) (d : I → Prob) (f : Bits → ℝ) :
    avg (blend w d) f = avg w (fun i => avg (d i) f) := by
  dsimp only [blend,avg]
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

theorem avg_const (w : Roof.Dist I) (c : ℝ) : avg w (fun _ => c) = c := by
  simp [avg,← Finset.sum_mul,w.total]

theorem mono (w : Roof.Dist I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nn _)

theorem bounded (w : Roof.Dist I) {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    avg w f ≤ c := (mono w (g := fun _ => c) h).trans_eq (avg_const w c)

def surpr (p : Roof.Dist T) (x : T) := -log (p.q x) / log 2

theorem tangent (d p : Roof.Dist T) (f : T → ℝ)
    (h : ∀ x, 0 < d.q x → 0 < p.q x ∧ surpr p x = f x) : H d ≤ avg d f := by
  apply (gibbs d p (fun x hx => (h x hx).1)).trans_eq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (d.nn i).eq_or_lt with z|pos
  · simp [← z]
  rw [← (h i pos).2,surpr,mul_div_assoc]

def pureB (b : Bool) : Roof.Dist Bool where
  q i := if i = b then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

abbrev asDist (w : GeoMI.Law Bool) := Roof.dist w
def left (w : GeoMI.Law Bool) (x : Bits) := surpr (asDist w) x.1
def right (w : GeoMI.Law Bool) (x : Bits) := surpr (asDist w) x.2

theorem both (w : GeoMI.Law Bool) (d : Prob) :
    H d ≤ avg d (left w) + avg d (right w) := by
  have j : H d ≤ avg d (fun x => left w x + right w x) := by
    apply tangent _ (tensor (asDist w) (asDist w))
    intro x _
    refine ⟨mul_pos (w.pos _) (w.pos _),?_⟩
    dsimp [left,right,surpr,tensor,asDist,Roof.dist]
    rw [log_mul (w.pos _).ne' (w.pos _).ne']
    ring
  simpa only [avg,mul_add,Finset.sum_add_distrib] using j

theorem two (d : Prob) : H d ≤ 2 := by
  let w : GeoMI.Law Bool := ⟨fun _ => 1/2,fun _ => by norm_num,by simp⟩
  have h (b : Bool) : surpr (asDist w) b = 1 := by
    change -log (1/2) / log 2 = 1
    rw [one_div,log_inv,neg_neg,div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have g := both w d
  rw [show left w = fun _ => (1:ℝ) from funext fun x => h x.1,
    show right w = fun _ => (1:ℝ) from funext fun x => h x.2,avg_const] at g
  linarith

structure Branch where
  I : Type
  J : Type
  K : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fk : Fintype K]
  r : Roof.Dist I
  t : Roof.Dist J
  g : Roof.Dist K
  b : I → K → Bool
  c : J → K → Bool
  fixed : ∀ i j k l, (b i k && c j k) = (b i l && c j l)

attribute [instance] Branch.fi Branch.fj Branch.fk
namespace Branch
variable (s : Branch)
def cell (j : s.J) (i : s.I) : Prob := imageLaw s.g (fun k => (s.b i k,s.c j k))
def row (j : s.J) := blend s.r (s.cell j)
def law := blend s.t s.row

def saving (a b D : ℝ) :=
  (D-b)*H s.law + (b-a)*avg s.t (fun j => H (s.row j)) +
    a*avg s.t (fun j => avg s.r (fun i => H (s.cell j i)))

def Live := ∃ i j k, s.b i k = true ∧ s.c j k = true

theorem rigid (h : s.Live) :
    (∀ i k l, s.b i k = s.b i l) ∧ (∀ j k l, s.c j k = s.c j l) := by
  obtain ⟨i,j,k,hb,hc⟩ := h
  have all (l : s.K) : s.b i l = true ∧ s.c j l = true := by
    have e := s.fixed i j l k
    simpa [hb,hc] using e
  constructor
  · intro v x y
    simpa [(all x).2,(all y).2] using s.fixed v j x y
  · intro v x y
    simpa [(all x).1,(all y).1] using s.fixed i v x y

theorem cell_zero (h : s.Live) (j : s.J) (i : s.I) : H (s.cell j i) ≤ 0 := by
  obtain ⟨_,_,k,_⟩ := id h
  let d := tensor (pureB (s.b i k)) (pureB (s.c j k))
  rw [← avg_const (s.cell j i) 0]
  apply tangent _ d
  intro z hz
  have e : z = (s.b i k,s.c j k) := by
    by_contra ne
    apply not_lt.mpr (le_of_eq _) hz
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [(s.rigid h).1 i l k,(s.rigid h).2 j l k,Ne.symm ne]
  subst z
  simp [surpr,d,tensor,pureB]

theorem row_bound (w : GeoMI.Law Bool) (h : s.Live) (j : s.J) :
    H (s.row j) ≤ avg (s.row j) (left w) := by
  obtain ⟨_,_,k,_⟩ := id h
  apply tangent _ (tensor (asDist w) (pureB (s.c j k)))
  intro z hz
  have e : z.2 = s.c j k := by
    by_contra ne
    apply not_lt.mpr (le_of_eq _) hz
    refine Finset.sum_eq_zero fun i _ => ?_
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun l _ => ?_
    have no : (s.b i l,s.c j l) ≠ z := fun e =>
      ne ((congrArg Prod.snd e).symm.trans ((s.rigid h).2 j l k))
    simp [no]
  simp [surpr,tensor,pureB,left,e,asDist,Roof.dist,w.pos]

theorem dead (h : ¬ s.Live) : s.law.q (true,true) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun k _ => ?_
  have no : (s.b i k,s.c j k) ≠ (true,true) := fun e =>
    h ⟨i,j,k,Prod.mk.inj e⟩
  simp [no]

end Branch

def plane (w : GeoMI.Law Bool) (a b D : ℝ) (x : Bits) :=
  (D-a)*left w x + (D-b)*right w x

theorem eval_plane (d : Prob) (w : GeoMI.Law Bool) (a b D : ℝ) :
    avg d (plane w a b D) = (D-a)*avg d (left w) + (D-b)*avg d (right w) := by
  unfold avg plane
  simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (d.q _) (D-a),
    mul_left_comm (d.q _) (D-b),← Finset.mul_sum]

theorem nonneg_surpr (w : GeoMI.Law Bool) (x : Bool) : 0 ≤ surpr (asDist w) x := by
  have h : w.q x ≤ 1 := w.total ▸
    Finset.single_le_sum (f := w.q) (fun i _ => (w.pos i).le) (Finset.mem_univ x)
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (w.pos x).le h))
    (log_pos (by norm_num : (1:ℝ) < 2)).le

variable (w : GeoMI.Law Bool) {a b D : ℝ}

theorem envelope (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D)
    (rare : 2*D ≤ (D-b)*surpr (asDist w) false) (s : Branch) :
    s.saving a b D ≤ avg s.law (plane w a b D) := by
  have ab := sub_nonneg.mpr hab
  have bd := sub_nonneg.mpr hb
  have ad := sub_nonneg.mpr (hab.trans hb)
  by_cases live : s.Live
  · rw [eval_plane]
    have top := mul_le_mul_of_nonneg_left (both w s.law) bd
    have mid : avg s.t (fun j => H (s.row j)) ≤ avg s.law (left w) := by
      rw [Branch.law,tower]
      exact mono s.t (s.row_bound w live)
    have bot : avg s.t (fun j => avg s.r (fun i => H (s.cell j i))) ≤ 0 :=
      bounded s.t fun j => bounded s.r (s.cell_zero live j)
    unfold Branch.saving
    linarith only [top,mul_le_mul_of_nonneg_left mid ab,mul_le_mul_of_nonneg_left bot ha]
  apply le_trans (b := 2*D)
  · have mid : avg s.t (fun j => H (s.row j)) ≤ 2 := bounded _ fun _ => two _
    have bot : avg s.t (fun j => avg s.r (fun i => H (s.cell j i))) ≤ 2 :=
      bounded _ fun _ => bounded _ fun _ => two _
    unfold Branch.saving
    linarith only [mul_le_mul_of_nonneg_left (two s.law) bd,
      mul_le_mul_of_nonneg_left mid ab,mul_le_mul_of_nonneg_left bot ha]
  rw [← avg_const s.law (2*D)]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  by_cases no : (i,j) = (true,true)
  · rw [no,s.dead live]
    simp
  apply mul_le_mul_of_nonneg_left _ (s.law.nn _)
  unfold plane left right
  dsimp only
  cases i
  · have h := mul_le_mul_of_nonneg_right (show D-b ≤ D-a by linarith) (nonneg_surpr w false)
    linarith only [h,rare,mul_nonneg bd (nonneg_surpr w j)]
  cases j
  · linarith only [rare,mul_nonneg ad (nonneg_surpr w true)]
  exact (no rfl).elim

def target := tensor (asDist w) (asDist w)

theorem touch (a b D : ℝ) :
    avg (target w) (plane w a b D) = (2*D-a-b)*H (asDist w) := by
  have l : avg (target w) (left w) = H (asDist w) := by
    unfold avg target left
    rw [Fintype.sum_prod_type]
    dsimp only [tensor]
    simp_rw [mul_right_comm _ ((asDist w).q _) (surpr _ _),← Finset.mul_sum,
      (asDist w).total,mul_one]
    simp only [H,surpr,Finset.sum_div,mul_div_assoc]
  have r : avg (target w) (right w) = H (asDist w) := by
    unfold avg target right
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    dsimp only [tensor]
    simp_rw [← Finset.sum_mul,(asDist w).total,one_mul]
    simp only [H,surpr,Finset.sum_div,mul_div_assoc]
  rw [eval_plane,l,r]
  ring

structure Scheme where
  U : Type
  [fin : Fintype U]
  weights : Roof.Dist U
  part : U → Branch

attribute [instance] Scheme.fin

def Scheme.output (m : Scheme) := blend m.weights (fun u => (m.part u).law)

def Scheme.cost (m : Scheme) (a b D : ℝ) := (1+D)*H m.output -
  avg m.weights (fun u => (m.part u).saving a b D)

theorem lower (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D)
    (rare : 2*D ≤ (D-b)*surpr (asDist w) false) (m : Scheme) (he : m.output = target w) :
    (2+a+b)*H (asDist w) ≤ m.cost a b D := by
  have h : avg m.weights (fun u => (m.part u).saving a b D) ≤
      avg m.output (plane w a b D) := by
    rw [Scheme.output,tower]
    exact mono _ fun u => envelope w ha hab hb rare _
  rw [he,touch] at h
  rw [Scheme.cost,he,target,entropy_product]
  linarith only [h]

theorem bias (hb : 0 ≤ b) (hD : b < D) :
    ∃ v : GeoMI.Law Bool, 2*D ≤ (D-b)*surpr (asDist v) false := by
  have pos := hb.trans_lt hD
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have e := sub_pos.mpr hD
  let t := 2*D*log 2/(D-b)
  have ht : 0 < t := div_pos (mul_pos (by positivity) l) e
  let v : GeoMI.Law Bool := {
    q := fun i => if i then 1-exp (-t) else exp (-t)
    pos := by
      intro i
      cases i
      · exact exp_pos _
      exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
    total := by simp }
  refine ⟨v,?_⟩
  change 2*D ≤ (D-b)*(-log (exp (-t))/log 2)
  rw [log_exp,neg_neg]
  dsimp [t]
  apply le_of_eq
  field_simp
  ring

#print axioms Branch.rigid
#print axioms envelope
#print axioms lower
#print axioms bias
end GeoEntropy.Tree.Gate
