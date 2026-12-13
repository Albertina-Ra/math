import Roof

/-! Conditional generation on a positive support. The event labels in a
mixture may repeat. Its conditional law is stored on the target alphabet. -/
noncomputable section
open GeoMI Real
open scoped Classical
namespace GeoEntropy.Roof
variable {T U V A : Type} [Fintype T] [Fintype U]

def dist (P : Law T) : Dist T := ⟨P.q, fun x => (P.pos x).le, P.total⟩

theorem mass_eq (P : Law T) {R : T → T → Prop} (hr : Equivalence R)
    {x y : T} (h : R x y) : mass P R x = mass P R y := by
  have eq : R x = R y := by
    funext z
    exact propext ⟨hr.trans (hr.symm h), hr.trans h⟩
  unfold mass
  simp_rw [eq]

def conditional (P : Law T) {R : T → T → Prop} (hr : Equivalence R) (x : T) : Dist T where
  q y := (if R x y then P.q y else 0) / mass P R x
  nn y := div_nonneg (by split; exact (P.pos _).le; exact le_rfl) (mass_pos P R hr.refl x).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (mass_pos P R hr.refl x).ne'

def imageLaw (p : Dist U) (f : U → T) : Dist T where
  q z := ∑ y, if f y = z then p.q y else 0
  nn z := Finset.sum_nonneg fun y _ => by split; exact p.nn y; exact le_rfl
  total := by rw [Finset.sum_comm]; simp [p.total]

theorem class_bound (P : Law T) {R : T → T → Prop} (hr : Equivalence R)
    {A : Dist T → Prop} (m₀ : Mix (dist P) A)
    (ha : ∀ d, A d → ∃ z, ∀ x, 0 < d.q x → R z x) :
    entropy P R ≤ W (dist P) A := by
  let g := fun x => -log (P.q x / mass P R x) / log 2
  have hg (d : Dist T) (hd : A d) : H d ≤ ∑ x, d.q x * g x := by
    obtain ⟨z,hz⟩ := ha d hd
    have pos (x : T) (hp : 0 < d.q x) :
        (conditional P hr z).q x = P.q x / mass P R x := by
      simp only [conditional,if_pos (hz x hp),mass_eq P hr (hz x hp)]
    apply (gibbs d (conditional P hr z) (fun x hp => by
      rw [pos x hp]
      exact div_pos (P.pos _) (mass_pos P R hr.refl _))).trans
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (d.nn x).eq_or_lt with h|h
    · simp [← h]
    · rw [pos x h,mul_div_assoc]
  apply le_trans _ (certificate m₀ g hg)
  apply le_of_eq
  unfold H entropy
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp [g,dist]
  rw [log_div (P.pos x).ne' (mass_pos P R hr.refl x).ne']
  ring

variable {P : Law U} {Q : Law T} {f : U → T} {R : U → U → Prop}

theorem fiberwise (hf : Pushes P Q f) (x : T) :
    (∑ y, if f y = x then P.q y else 0) = Q.q x := by
  simpa [mul_ite] using hf (fun z => if z = x then 1 else 0)

theorem disintegrate (P : Law U) (hr : Equivalence R) (y : U) :
    ∑ x, P.q x * (conditional P hr x).q y = P.q y := by
  have eq (x : U) : P.q x * (conditional P hr x).q y =
      (if R y x then P.q x else 0) * (P.q y / mass P R y) := by
    by_cases h : R x y
    · simp only [conditional,if_pos h,if_pos (hr.symm h),mass_eq P hr h]
    · have hn : ¬R y x := fun hh => h (hr.symm hh)
      simp [conditional,h,hn]
  simp_rw [eq]
  rw [← Finset.sum_mul]
  exact mul_div_cancel₀ _ (mass_pos P R hr.refl y).ne'

def splitLaw (hf : Pushes P Q f) (hr : Equivalence R) {A : Dist T → Prop}
    (ha : ∀ x, A (imageLaw (conditional P hr x) f)) : Mix (dist Q) A where
  I := U
  w := dist P
  part x := imageLaw (conditional P hr x) f
  free := ha
  avg z := by
    dsimp [dist,imageLaw]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,← fiberwise hf]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : f y = z <;> simp [h,disintegrate P hr y]

theorem conditioning_upper (hf : Pushes P Q f) (hr : Equivalence R) {A : Dist T → Prop}
    (ha : ∀ x, A (imageLaw (conditional P hr x) f)) :
    W (dist Q) A ≤ entropy P R := by
  apply le_trans (event_upper (splitLaw hf hr ha) (mass P R) (mass_pos P R hr.refl) ?_)
  · change (∑ i, P.q i * -log (mass P R i)) / log 2 ≤ entropy P R
    rw [Finset.sum_div]
    simp only [entropy,mul_div_assoc,le_refl]
  · intro x z
    change mass P R x * (∑ y, if f y = z then (conditional P hr x).q y else 0) ≤ Q.q z
    rw [← fiberwise hf,Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : f y = z
    · simp only [if_pos hy,conditional,mul_div_cancel₀ _ (mass_pos P R hr.refl x).ne']
      split
      · exact le_rfl
      · exact (P.pos _).le
    · simp [hy]

section Network
variable (p : Price V) (X : T → V → A)
variable {E : Type} [Fintype E] [DecidableEq E] {D : E → Type} [∀ e, Fintype (D e)]

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)] in
theorem sameEquiv (s : Finset E) : Equivalence (@same E D s) :=
  ⟨fun _ _ _ => rfl, fun h e he => (h e he).symm,
   fun h k e he => (h e he).trans (k e he)⟩

omit [Fintype T] in
theorem connectedEquiv (t : ℝ) : Equivalence (Connected p X t) := by
  refine ⟨fun _ => .refl,?_,fun h k => Relation.ReflTransGen.trans h k⟩
  intro x y path
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨S,hS,hout⟩ := step
    exact Relation.ReflTransGen.trans (.single ⟨S,hS,fun i hi => (hout i hi).symm⟩) ih

/- Freeze any collection of independent seeds containing all expensive seeds.
   The unfrozen seeds keep their original product law. Taking no frozen
   seeds realizes any ordinary cheap network. -/
inductive Free (t : ℝ) : Dist T → Prop where
  | freeze {J : Type} [Fintype J] [DecidableEq J] {B : J → Type} [∀ j, Fintype (B j)]
      (q : ∀ j, Law (B j)) (S : J → Finset V) (f : (∀ j, B j) → T)
      (hl : Local X S f) (s : Finset J) (cover : high p S t ⊆ s) (x : ∀ j, B j) :
      Free t (imageLaw (conditional (seeds q) (sameEquiv s) x) f)

def priceAt (Q : Law T) (t : ℝ) := W (dist Q) (Free p X t)

theorem one_class (t : ℝ) (d : Dist T) (hd : Free p X t d) :
    ∃ z, ∀ y, 0 < d.q y → Connected p X t z y := by
  cases hd with
  | freeze q S f hl s cover x =>
    refine ⟨f x,fun y hy => ?_⟩
    by_contra h
    apply not_lt.mpr (le_of_eq _) hy
    dsimp [imageLaw]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : f u = y
    · have hn : ¬ same s x u := by
        intro k
        exact h (hu ▸ splice p X S hl t x u (fun e he => k e (cover he)))
      simp [hu,conditional,hn]
    · simp [hu]

theorem weakening {s t : ℝ} (hst : s ≤ t) {d : Dist T} (hd : Free p X s d) :
    Free p X t d := by
  cases hd with
  | freeze q S f hl u cover x =>
    refine .freeze q S f hl u (fun e he => cover ?_) x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hst.trans (Finset.mem_filter.mp he).2⟩

variable (q : ∀ e, Law (D e)) (S : E → Finset V)
    {f : (∀ e, D e) → T} (hl : Local X S f) (hf : Pushes (seeds q) Q f)

def mixOfModel (hl : Local X S f) (hf : Pushes (seeds q) Q f) (t : ℝ) :
    Mix (dist Q) (Free p X t) :=
  splitLaw hf (sameEquiv (high p S t))
    (fun x => .freeze q S f hl _ (Finset.Subset.refl _) x)

include hl hf in
theorem sandwich (t : ℝ) :
    layer p X Q t ≤ priceAt p X Q t ∧ priceAt p X Q t ≤ due p q S t := by
  refine ⟨class_bound Q (connectedEquiv p X t) (mixOfModel p X q S hl hf t)
    (one_class p X t),?_⟩
  exact conditioning_upper hf (sameEquiv (high p S t)) (A := Free p X t)
    (fun x => .freeze q S f hl _ (Finset.Subset.refl _) x)

include hl hf in
theorem price_decreases : Antitone (priceAt p X Q) := by
  intro s t hst
  apply sub_le_sub_left
  apply csSup_le (inhabited (mixOfModel p X q S hl hf s))
  rintro v ⟨m,rfl⟩
  exact mean_le (P := dist Q) (A := Free p X t)
    { I := m.I, w := m.w, part := m.part, avg := m.avg,
      free := fun i => weakening p X hst (m.free i) }

variable [Fintype V]

def geometric (Q : Law T) :=
  entropy Q (fun x y => X x = X y) + ∫ t in (0:ℝ)..p.len Finset.univ, priceAt p X Q t

include hl hf in
theorem integrated :
    score p X Q ≤ geometric p X Q ∧ geometric p X Q ≤ invoice p q S := by
  have h := (price_decreases p X q S hl hf).intervalIntegrable
    (μ := MeasureTheory.volume) (a := 0) (b := p.len Finset.univ)
  rw [score,geometric,bill_integral]
  constructor
  · exact add_le_add le_rfl (intervalIntegral.integral_mono_on (nonneg p _)
      (decreasing p X Q).intervalIntegrable h (fun t _ => (sandwich p X q S hl hf t).1))
  · apply add_le_add
    · rw [← entropy_push hf]
      exact entropy_refine _ (R := Eq) (fun _ => rfl) (fun _ _ h => by rw [h])
    · exact intervalIntegral.integral_mono_on (nonneg p _) h (due_integrable _ _ _ _ _)
        (fun t _ => (sandwich p X q S hl hf t).2)

end Network
end GeoEntropy.Roof
