import GeoMI

/-!
# Geometric cost of distributed generation

Positive finite laws.  A price includes the spatial scale, but not the unit
entropy fee.  Components are taken on the positive support of the law.
The convention for a cheap step is strict, so the layer at t charges L ≥ t.
-/

open MeasureTheory
noncomputable section
namespace GeoEntropy

variable {V T U A B E : Type}

structure Price (V : Type) where
  len : Finset V → ℝ
  empty : len ∅ = 0
  mono : Monotone len

variable (p : Price V) (X : T → V → A)

def Step (t : ℝ) (x y : T) : Prop :=
  ∃ S, p.len S < t ∧ ∀ i ∉ S, X x i = X y i

def Connected (t : ℝ) := Relation.ReflTransGen (Step p X t)

variable [Fintype T] [Fintype U]

def layer (Q : GeoMI.Law T) (t : ℝ) := GeoMI.entropy Q (Connected p X t)

variable [Fintype V]

def score (Q : GeoMI.Law T) : ℝ :=
  GeoMI.entropy Q (fun x y => X x = X y) +
    ∫ t in (0:ℝ)..p.len Finset.univ, layer p X Q t

omit [Fintype V] in
theorem nonneg (S : Finset V) : 0 ≤ p.len S :=
  p.empty ▸ p.mono (Finset.empty_subset S)

theorem entropy_refine (Q : GeoMI.Law T) {R S : T → T → Prop}
    (hr : Reflexive R) (h : ∀ x y, R x y → S x y) :
    GeoMI.entropy Q S ≤ GeoMI.entropy Q R := by
  classical
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (GeoMI.mass_pos Q R hr x) ?_)) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le) (Q.pos x).le
  unfold GeoMI.mass
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases a : R x y
  · rw [if_pos a, if_pos (h x y a)]
  · rw [if_neg a]
    split
    · exact (Q.pos y).le
    · exact le_rfl

omit [Fintype V] in
theorem decreasing (Q : GeoMI.Law T) : Antitone (layer p X Q) := by
  intro s t h
  apply entropy_refine Q (fun _ => Relation.ReflTransGen.refl)
  intro x y path
  exact Relation.ReflTransGen.lift id (fun a b ⟨S,hS,hout⟩ =>
    ⟨S,lt_of_lt_of_le hS h,hout⟩) path

theorem processing (Q : GeoMI.Law T) (Y : T → V → B)
    (h : ∀ i x y, X x i = X y i → Y x i = Y y i) :
    score p Y Q ≤ score p X Q := by
  unfold score
  apply add_le_add
  · apply entropy_refine Q (R := fun x y => X x = X y) (fun _ => rfl)
    exact fun x y he => funext fun i => h i x y (congrFun he i)
  · apply intervalIntegral.integral_mono_on (nonneg p _)
      (decreasing p Y Q).intervalIntegrable (decreasing p X Q).intervalIntegrable
    intro t _
    apply entropy_refine Q (fun _ => Relation.ReflTransGen.refl)
    intro x y path
    exact Relation.ReflTransGen.lift id (fun a b ⟨S,hS,hout⟩ =>
      ⟨S,hS,fun i hi => h i a b (hout i hi)⟩) path

theorem collapsed (Q : GeoMI.Law T) (h : p.len Finset.univ = 0) :
    score p X Q = GeoMI.entropy Q (fun x y => X x = X y) := by
  simp [score,h]

def Pushes (P : GeoMI.Law U) (Q : GeoMI.Law T) (f : U → T) : Prop :=
  ∀ g : T → ℝ, ∑ x, P.q x * g (f x) = ∑ y, Q.q y * g y

theorem entropy_push {P : GeoMI.Law U} {Q : GeoMI.Law T} {f : U → T}
    (hf : Pushes P Q f) (R : T → T → Prop) :
    GeoMI.entropy P (fun a b => R (f a) (f b)) = GeoMI.entropy Q R := by
  classical
  have hm (x : U) : GeoMI.mass P (fun a b => R (f a) (f b)) x =
      GeoMI.mass Q R (f x) := by
    simpa [GeoMI.mass, mul_ite] using hf (fun z => if R (f x) z then 1 else 0)
  unfold GeoMI.entropy
  simp_rw [hm]
  exact hf (fun z => -Real.log (GeoMI.mass Q R z) / Real.log 2)

section Sources
variable [Fintype E] [DecidableEq E] {D : E → Type} [∀ e, Fintype (D e)]
variable (q : ∀ e, GeoMI.Law (D e))

def seeds : GeoMI.Law (∀ e, D e) where
  q x := ∏ e, (q e).q (x e)
  pos x := Finset.prod_pos (fun e _ => (q e).pos (x e))
  total := by rw [← Fintype.prod_sum]; simp [GeoMI.Law.total]

def same (s : Finset E) (x y : ∀ e, D e) := ∀ e ∈ s, x e = y e

theorem seed_mass (s : Finset E) (x : ∀ e, D e) :
    GeoMI.mass (seeds q) (same s) x = ∏ e ∈ s, (q e).q (x e) := by
  classical
  let g (e : E) (y : D e) := if e ∈ s then (if x e = y then (q e).q y else 0)
                             else (q e).q y
  have hg (e : E) : ∑ y, g e y = if e ∈ s then (q e).q (x e) else 1 := by
    by_cases h : e ∈ s <;> simp [g,h,(q e).total]
  have hy (y : ∀ e, D e) :
      (if same s x y then (seeds q).q y else 0) = ∏ e, g e (y e) := by
    by_cases h : same s x y
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ s
      · simp [g,he,h e he]
      · simp [g,he]
    · rw [if_neg h]
      unfold same at h
      push_neg at h
      obtain ⟨e,he,ne⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [g,he,ne])).symm
  unfold GeoMI.mass
  simp_rw [hy]
  rw [← Fintype.prod_sum]
  simp_rw [hg]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

def bits (e : E) : ℝ := GeoMI.entropy (seeds q) (fun x y => x e = y e)

theorem seed_entropy (s : Finset E) :
    GeoMI.entropy (seeds q) (same s) = ∑ e ∈ s, bits q e := by
  apply GeoMI.entropy_indep (seeds q) (fun e x y => x e = y e) (fun _ _ => rfl)
  intro B x
  change GeoMI.mass (seeds q) (same B) x = _
  rw [seed_mass]
  refine Finset.prod_congr rfl fun e _ => ?_
  have one : same {e} = (fun a b : (∀ e, D e) => a e = b e) := by
    funext a b
    simp [same]
  simpa [one] using (seed_mass q {e} x).symm

variable (S : E → Finset V)

def Local (f : (∀ e, D e) → T) : Prop :=
  ∀ i x y, (∀ e, i ∈ S e → x e = y e) → X (f x) i = X (f y) i

def high (t : ℝ) := Finset.univ.filter (fun e => t ≤ p.len (S e))

def invoice : ℝ := ∑ e, (1 + p.len (S e)) * bits q e

/- Resample one cheap coordinate at a time. All intermediate tuples are legal. -/
omit [Fintype V] [Fintype T] [∀ e, Fintype (D e)] in
theorem splice {f : (∀ e, D e) → T} (hl : Local X S f) (t : ℝ)
    (x y : ∀ e, D e) (h : same (high p S t) x y) :
    Connected p X t (f x) (f y) := by
  suffices aux : ∀ s : Finset E, (∀ e ∈ s, p.len (S e) < t) →
      ∀ z : ∀ e, D e, (∀ e ∉ s, z e = y e) → Connected p X t (f z) (f y) by
    apply aux (high p S t)ᶜ _ x
    · simpa [same] using h
    · simp [high]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ z hz
    rw [show z = y from funext (fun e => hz e (by simp))]
    exact .refl
  | @insert e s he ih =>
    intro hs z hz
    let w := Function.update z e (y e)
    have hop : Step p X t (f z) (f w) := by
      refine ⟨S e, hs e (Finset.mem_insert_self _ _), fun i hi => hl i z w ?_⟩
      intro j hj
      have ne : j ≠ e := by rintro rfl; exact hi hj
      simp [w,ne]
    refine Relation.ReflTransGen.trans (.single hop)
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) w ?_)
    intro j hj
    by_cases ne : j = e
    · subst j
      simp [w]
    · simpa [w,ne] using hz j (by simp [ne,hj])

def due (t : ℝ) := GeoMI.entropy (seeds q) (same (high p S t))

omit [Fintype V] in
theorem due_integrable (a b : ℝ) : IntervalIntegrable (due p q S) volume a b := by
  have h : Antitone (due p q S) := by
    intro s t hst
    apply entropy_refine (seeds q) (R := same (high p S s)) (fun _ _ _ => rfl)
    exact fun _ _ he e h => he e (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hst.trans (Finset.mem_filter.mp h).2⟩)
  exact h.intervalIntegrable

theorem bill_integral :
    invoice p q S = GeoMI.entropy (seeds q) Eq +
      ∫ t in (0:ℝ)..p.len Finset.univ, due p q S t := by
  have allEq : same (Finset.univ : Finset E) = (@Eq (∀ e, D e)) := by
    funext a b
    simp [same,funext_iff]
  let charge (e : E) (t : ℝ) := if t ≤ p.len (S e) then bits q e else 0
  have hint (e : E) (_ : e ∈ (Finset.univ : Finset E)) :
      IntervalIntegrable (charge e) volume 0 (p.len Finset.univ) := by
    have dec : Antitone (fun t : ℝ => if t ≤ p.len (S e) then (1:ℝ) else 0) := by
      intro s t st
      dsimp only
      split_ifs <;> linarith
    simpa [charge,ite_mul] using
      (dec.intervalIntegrable (μ := volume) (a := 0) (b := p.len Finset.univ)).mul_const (bits q e)
  have price (e : E) : (∫ t in (0:ℝ)..p.len Finset.univ, charge e t) =
      p.len (S e) * bits q e := by
    have eq : charge e = (Set.Iic (p.len (S e))).indicator (fun _ => bits q e) := by
      funext t
      simp [charge,Set.indicator]
    rw [eq,intervalIntegral.integral_of_le (nonneg p _),
      setIntegral_indicator measurableSet_Iic, Set.inter_comm,
      Set.Iic_inter_Ioc_of_le (p.mono (Finset.subset_univ _)),setIntegral_const,
      Real.volume_real_Ioc_of_le (nonneg p _),sub_zero,smul_eq_mul]
  have decomp : due p q S = fun t => ∑ e, charge e t := by
    funext t
    rw [due,seed_entropy,high,Finset.sum_filter]
  rw [← allEq,seed_entropy,decomp,intervalIntegral.integral_finset_sum hint]
  simp_rw [price]
  simp [invoice,add_mul,Finset.sum_add_distrib]

theorem lower {f : (∀ e, D e) → T} {Q : GeoMI.Law T}
    (hl : Local X S f) (hf : Pushes (seeds q) Q f) :
    score p X Q ≤ invoice p q S := by
  rw [bill_integral,score,← entropy_push hf]
  apply add_le_add
  · exact entropy_refine _ (R := Eq) (fun _ => rfl) (fun _ _ h => by rw [h])
  · apply intervalIntegral.integral_mono_on (nonneg p _)
      (decreasing p X Q).intervalIntegrable (due_integrable _ _ _ _ _)
    intro t _
    rw [layer,← entropy_push hf]
    exact entropy_refine _ (R := same (high p S t)) (fun _ _ _ => rfl)
      (splice p X S hl t)

/- A certificate for equality. Every cheap output step preserves all expensive
coordinates, and the output determines the original tuple of seeds. -/
theorem tight (Y : (∀ e, D e) → V → A) (hl : Local Y S id)
    (hinj : Function.Injective Y)
    (hex : ∀ t x y, Step p Y t x y → same (high p S t) x y) :
    score p Y (seeds q) = invoice p q S := by
  refine le_antisymm (lower p Y q S hl (fun _ => rfl)) ?_
  rw [bill_integral,score]
  apply add_le_add
  · exact entropy_refine _ (R := fun a b => Y a = Y b) (fun _ => rfl)
      (fun _ _ h => hinj h)
  · apply intervalIntegral.integral_mono_on (nonneg p _)
      (due_integrable _ _ _ _ _) (decreasing p Y (seeds q)).intervalIntegrable
    intro t _
    apply entropy_refine _ (R := Connected p Y t) (fun _ => .refl)
    intro x y path e he
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans (hex _ _ _ step e he)
end Sources
end GeoEntropy
