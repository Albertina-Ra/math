import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Half the angular integral of cut information
No probabilistic independence is needed for the signed theorem.
An entropy profile is just a real function on the subsets of the site set.
-/
open MeasureTheory Real
open scoped BigOperators
noncomputable section
namespace GeoMI
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Profile (V : Type) := Finset V → ℝ
abbrev Place (V : Type) := V → ℝ × ℝ

def cut (H : Profile V) (A : Finset V) : ℝ :=
  H A + H Aᶜ - H Finset.univ

def left (u : V → ℝ) (t : ℝ) : Finset V := Finset.univ.filter (fun i => u i ≤ t)
def proj (p : Place V) (θ : ℝ) (i : V) : ℝ :=
  (p i).1 * cos θ + (p i).2 * sin θ

def line (H : Profile V) (u : V → ℝ) : ℝ := ∫ t : ℝ, cut H (left u t)
def G (H : Profile V) (p : Place V) : ℝ :=
  (∫ θ in (0:ℝ)..π, line H (proj p θ)) / 2

def cross (S A : Finset V) : Prop :=
  (∃ i ∈ S, i ∈ A) ∧ (∃ i ∈ S, i ∉ A)

def term (S A : Finset V) (w : ℝ) : ℝ := by
  classical
  exact if cross S A then w else 0

def width (S : Finset V) (u : V → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h u - S.inf' h u else 0

def L (p : Place V) (S : Finset V) : ℝ :=
  (∫ θ in (0:ℝ)..π, width S (proj p θ)) / 2

omit [DecidableEq V] in
theorem strip {S : Finset V} (h : S.Nonempty) (u : V → ℝ) (w : ℝ) :
    (fun t => term S (left u t) w) =
      (Set.Ico (S.inf' h u) (S.sup' h u)).indicator (fun _ => w) := by
  classical
  funext t
  have e : cross S (left u t) ↔ t ∈ Set.Ico (S.inf' h u) (S.sup' h u) := by
    simp [cross, left, Finset.inf'_le_iff, Finset.lt_sup'_iff]
  simp only [term, Set.indicator, e]

omit [DecidableEq V] in
theorem strip_integrable (S : Finset V) (u : V → ℝ) (w : ℝ) :
    Integrable (fun t => term S (left u t) w) := by
  by_cases h : S.Nonempty
  · rw [strip h, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const.mpr (.inr measure_Ico_lt_top)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, term, cross]

omit [DecidableEq V] in
theorem strip_integral (S : Finset V) (u : V → ℝ) (w : ℝ) :
    (∫ t : ℝ, term S (left u t) w) = width S u * w := by
  by_cases h : S.Nonempty
  · have hle : S.inf' h u ≤ S.sup' h u := by
      obtain ⟨i, hi⟩ := h
      exact le_trans (Finset.inf'_le u hi) (Finset.le_sup' u hi)
    rw [strip h, integral_indicator_const w measurableSet_Ico,
        Real.volume_real_Ico_of_le hle, smul_eq_mul, width, dif_pos h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, term, cross, width]

omit [Fintype V] [DecidableEq V] in
theorem width_cont (S : Finset V) (p : Place V) :
    Continuous (fun θ => width S (proj p θ)) := by
  have hc : ∀ i ∈ S, Continuous (fun θ => proj p θ i) :=
    fun i _ => (continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)
  by_cases h : S.Nonempty
  · simp only [width, dif_pos h]
    exact (Continuous.finset_sup'_apply (f := fun i θ => proj p θ i) h hc).sub
      (Continuous.finset_inf'_apply (f := fun i θ => proj p θ i) h hc)
  · simp only [width, dif_neg h]
    exact continuous_const

variable {E : Type} (J : Finset E) (S : E → Finset V) (w : E → ℝ)

def Represents (H : Profile V) : Prop :=
  ∀ A, cut H A = ∑ e ∈ J, term (S e) A (w e)

theorem line_formula {H : Profile V} (h : Represents J S w H) (u : V → ℝ) :
    line H u = ∑ e ∈ J, width (S e) u * w e := by
  unfold line
  unfold Represents at h
  simp_rw [h]
  rw [integral_finset_sum J (f := fun e t => term (S e) (left u t) (w e))
        (fun e _ => strip_integrable _ _ _)]
  simp_rw [strip_integral]

theorem geometric_formula {H : Profile V} (h : Represents J S w H) (p : Place V) :
    G H p = ∑ e ∈ J, L p (S e) * w e := by
  unfold G
  simp_rw [line_formula J S w h]
  rw [intervalIntegral.integral_finset_sum
        (f := fun e θ => width (S e) (proj p θ) * w e)
        (fun e _ => ((width_cont (S e) p).mul continuous_const).intervalIntegrable _ _)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [intervalIntegral.integral_mul_const, L]
  ring

/- Entropies of independent shared sources are weighted coverage functions. -/
def hit (B A : Finset V) (v : ℝ) : ℝ := by
  classical
  exact if ∃ i ∈ B, i ∈ A then v else 0

def coverage (A : Finset V) : ℝ := ∑ e ∈ J, hit (S e) A (w e)

theorem coverage_rep : Represents J S w (coverage J S w) := by
  classical
  intro A
  unfold cut coverage
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hu : (∃ i ∈ S e, i ∈ (Finset.univ : Finset V)) ↔
      ((∃ i ∈ S e, i ∈ A) ∨ (∃ i ∈ S e, i ∉ A)) := by
    simp only [Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi⟩
      by_cases a : i ∈ A
      · exact .inl ⟨i, hi, a⟩
      · exact .inr ⟨i, hi, a⟩
    · rintro (⟨i,hi,_⟩|⟨i,hi,_⟩) <;> exact ⟨i,hi⟩
  simp only [hit, term, cross, hu, Finset.mem_compl]
  by_cases a : ∃ i ∈ S e, i ∈ A <;> by_cases b : ∃ i ∈ S e, i ∉ A <;> simp [a,b]

theorem shared_sources (p : Place V) :
    G (coverage J S w) p = ∑ e ∈ J, L p (S e) * w e :=
  geometric_formula J S w (coverage_rep J S w) p


/- Complementary zeta inversion on the finite Boolean lattice. -/
def atom (H : Profile V) (B : Finset V) : ℝ :=
  H Finset.univ - H Bᶜ -
    ∑ T ∈ B.ssubsets.attach, atom H T.val
termination_by B.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_ssubsets.mp T.property)

theorem cumulative (H : Profile V) (B : Finset V) :
    ∑ T ∈ B.powerset, atom H T = H Finset.univ - H Bᶜ := by
  have h : B ∈ B.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl B)
  rw [← Finset.sum_erase_add _ _ h]
  conv_lhs => rhs; rw [atom]
  rw [Finset.sum_attach]
  unfold Finset.ssubsets
  ring

theorem reconstruct {H : Profile V} (h0 : H ∅ = 0) :
    coverage (Finset.univ : Finset V).powerset id (atom H) = H := by
  classical
  funext A
  have e : (Finset.univ : Finset V).powerset.filter (fun T => T ⊆ Aᶜ)
      = (Aᶜ : Finset V).powerset := by
    ext T
    simp
  have part : ∀ T : Finset V, hit T A (atom H T) =
      atom H T - (if T ⊆ Aᶜ then atom H T else 0) := by
    intro T
    have k : (T ⊆ Aᶜ) ↔ ¬ ∃ i ∈ T, i ∈ A := by
      simp [Finset.subset_iff]
    by_cases b : ∃ i ∈ T, i ∈ A <;> simp [hit, k, b]
  unfold coverage
  simp only [id_eq, part, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter, e, cumulative, cumulative, compl_compl]
  simp [h0]

theorem signed_formula {H : Profile V} (h0 : H ∅ = 0) (p : Place V) :
    G H p = ∑ S ∈ (Finset.univ : Finset V).powerset, L p S * atom H S := by
  have e := shared_sources (Finset.univ : Finset V).powerset id (atom H) p
  rw [reconstruct h0] at e
  exact e

/- A binary arrangement reads any one cut, even with coincident sites. -/
def probe (A : Finset V) : Place V := fun i => (0, if i ∈ A then 0 else 1)

theorem line_probe {H : Profile V} (h0 : H ∅ = 0) (A : Finset V)
    (θ : ℝ) (hs : 0 ≤ sin θ) :
    line H (proj (probe A) θ) = sin θ * cut H A := by
  have f : (fun t => cut H (left (proj (probe A) θ) t)) =
      (Set.Ico 0 (sin θ)).indicator (fun _ => cut H A) := by
    funext t
    by_cases h : t ∈ Set.Ico 0 (sin θ)
    · have eq : left (proj (probe A) θ) t = A := by
        ext i
        by_cases a : i ∈ A <;> simp [left, proj, probe, a, h.1, not_le.mpr h.2]
      rw [Set.indicator_of_mem h, eq]
    · rw [Set.indicator_of_not_mem h]
      by_cases ht : 0 ≤ t
      · have hu : sin θ ≤ t := le_of_not_gt (fun g => h ⟨ht,g⟩)
        have eq : left (proj (probe A) θ) t = Finset.univ := by
          ext i
          by_cases a : i ∈ A <;> simp [left, proj, probe, a, ht, hu]
        simp [eq, cut, h0]
      · have hu : ¬sin θ ≤ t := fun q => ht (hs.trans q)
        have eq : left (proj (probe A) θ) t = ∅ := by
          ext i
          by_cases a : i ∈ A <;> simp [left, proj, probe, a, ht, hu]
        simp [eq, cut, h0]
  unfold line
  rw [f, integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico_of_le hs, sub_zero, smul_eq_mul]

theorem read_cut {H : Profile V} (h0 : H ∅ = 0) (A : Finset V) :
    G H (probe A) = cut H A := by
  have e : (∫ θ in (0:ℝ)..π, line H (proj (probe A) θ)) =
      ∫ θ in (0:ℝ)..π, sin θ * cut H A := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact line_probe h0 A θ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  unfold G
  rw [e, intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

theorem distinguish {H K : Profile V} (h0 : H ∅ = 0) (k0 : K ∅ = 0) :
    (∀ p : Place V, G H p = G K p) ↔ ∀ A, cut H A = cut K A := by
  constructor
  · intro h A
    simpa only [read_cut h0, read_cut k0] using h (probe A)
  · intro h p
    unfold G line
    simp_rw [h]


/- Shannon information on the positive support of a finite probability law.
   Events are represented as equivalence relations on samples. -/
variable {Ω : Type} [Fintype Ω]
structure Law (Ω : Type) [Fintype Ω] where
  q : Ω → ℝ
  pos : ∀ x, 0 < q x
  total : ∑ x, q x = 1

def mass (P : Law Ω) (R : Ω → Ω → Prop) (x : Ω) : ℝ := by
  classical
  exact ∑ y, if R x y then P.q y else 0

def entropy (P : Law Ω) (R : Ω → Ω → Prop) : ℝ :=
  ∑ x, P.q x * (-Real.log (mass P R x) / Real.log 2)

def marg (P : Law Ω) (X : V → Ω → Ω → Prop) (A : Finset V) : ℝ :=
  entropy P (fun x y => ∀ i ∈ A, X i x y)

omit [Fintype V] [DecidableEq V] in
theorem marg_empty (P : Law Ω) (X : V → Ω → Ω → Prop) : marg P X ∅ = 0 := by
  simp [marg, entropy, mass, P.total]

theorem shannon_formula (P : Law Ω) (X : V → Ω → Ω → Prop) (p : Place V) :
    G (marg P X) p =
      ∑ T ∈ (Finset.univ : Finset V).powerset, L p T * atom (marg P X) T :=
  signed_formula (marg_empty P X) p

variable [Fintype E] [DecidableEq E]

def Independent (P : Law Ω) (R : E → Ω → Ω → Prop) : Prop :=
  ∀ (B : Finset E) (x : Ω),
    mass P (fun a b => ∀ e ∈ B, R e a b) x = ∏ e ∈ B, mass P (R e) x

theorem mass_pos (P : Law Ω) (R : Ω → Ω → Prop) (hr : Reflexive R) (x : Ω) :
    0 < mass P R x := by
  classical
  unfold mass
  apply Finset.sum_pos'
  · intro i _
    split
    · exact (P.pos i).le
    · exact le_rfl
  · exact ⟨x, Finset.mem_univ _, by rw [if_pos (hr x)]; exact P.pos x⟩

omit [Fintype E] [DecidableEq E] in
theorem entropy_indep (P : Law Ω) (R : E → Ω → Ω → Prop)
    (hr : ∀ e, Reflexive (R e)) (hi : Independent P R) (B : Finset E) :
    entropy P (fun a b => ∀ e ∈ B, R e a b) = ∑ e ∈ B, entropy P (R e) := by
  unfold entropy
  rw [Finset.sum_comm (s := B)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hi B x, Real.log_prod B _ (fun e _ => (mass_pos P (R e) (hr e) x).ne')]
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum]

def observe (R : E → Ω → Ω → Prop) (i : V) (a b : Ω) : Prop :=
  ∀ e, i ∈ S e → R e a b

omit [Fintype V] [DecidableEq E] in
theorem source_profile (P : Law Ω) (R : E → Ω → Ω → Prop)
    (hr : ∀ e, Reflexive (R e)) (hi : Independent P R) :
    marg P (observe S R) = coverage Finset.univ S (fun e => entropy P (R e)) := by
  classical
  funext A
  let B := Finset.univ.filter fun e => ∃ i ∈ S e, i ∈ A
  have h : (fun a b => ∀ i ∈ A, observe S R i a b) =
      (fun a b => ∀ e ∈ B, R e a b) := by
    funext a b
    apply propext
    constructor
    · intro h e he
      obtain ⟨i, hiS, hiA⟩ := (Finset.mem_filter.mp he).2
      exact h i hiA e hiS
    · intro h i hiA e hiS
      exact h e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, hiA⟩)
  unfold marg
  rw [h, entropy_indep P R hr hi]
  unfold B coverage hit
  rw [Finset.sum_filter]

omit [DecidableEq E] in
theorem independent_formula (P : Law Ω) (R : E → Ω → Ω → Prop)
    (hr : ∀ e, Reflexive (R e)) (hi : Independent P R) (p : Place V) :
    G (marg P (observe S R)) p = ∑ e, L p (S e) * entropy P (R e) := by
  rw [source_profile S P R hr hi, shared_sources]


/- Sharp comparison: every cut is observable and controls the integral. -/
theorem cut_int {H : Profile V} (h0 : H ∅ = 0) (u : V → ℝ) :
    Integrable (fun t => cut H (left u t)) := by
  have rep := coverage_rep (Finset.univ : Finset V).powerset id (atom H)
  rw [reconstruct h0] at rep
  unfold Represents at rep
  simp_rw [rep]
  exact integrable_finset_sum _ fun i _ => strip_integrable _ _ _

theorem line_cont {H : Profile V} (h0 : H ∅ = 0) (p : Place V) :
    Continuous (fun θ => line H (proj p θ)) := by
  have rep := coverage_rep (Finset.univ : Finset V).powerset id (atom H)
  rw [reconstruct h0] at rep
  simp_rw [line_formula _ _ _ rep]
  exact continuous_finset_sum _ fun i _ => (width_cont _ p).mul continuous_const

theorem compare {H K : Profile V} (h0 : H ∅ = 0) (k0 : K ∅ = 0) (M : ℝ)
    (h : ∀ A, cut H A ≤ cut K A + M) (p : Place V) :
    G H p ≤ G K p + L p Finset.univ * M := by
  classical
  have hb : ∀ A, cut H A ≤ cut K A + term Finset.univ A M := by
    intro A
    by_cases hc : cross Finset.univ A
    · simpa [term, hc] using h A
    · rw [term, if_neg hc, add_zero]
      by_cases he : A = ∅
      · simp [he, cut, h0, k0]
      · have hu : A = Finset.univ := by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
          exact Finset.eq_univ_of_forall fun j => by
            by_contra hj
            exact hc ⟨⟨i, Finset.mem_univ _, hi⟩, ⟨j, Finset.mem_univ _, hj⟩⟩
        simp [hu, cut, h0, k0]
  have step : ∀ u : V → ℝ, line H u ≤ line K u + width Finset.univ u * M := by
    intro u
    have b := strip_integrable (Finset.univ : Finset V) u M
    have c := integral_mono (cut_int h0 u) ((cut_int k0 u).add b)
      (fun t => hb (left u t))
    simp only [Pi.add_apply] at c
    rw [integral_add (cut_int k0 u) b, strip_integral] at c
    exact c
  have d := (line_cont k0 p).intervalIntegrable (μ := volume) 0 π
  have e := ((width_cont Finset.univ p).mul (continuous_const (y := M))).intervalIntegrable
    (μ := volume) 0 π
  have b := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((line_cont h0 p).intervalIntegrable _ _) (d.add e) (fun θ _ => step (proj p θ))
  rw [intervalIntegral.integral_add d e, intervalIntegral.integral_mul_const] at b
  unfold G L
  linarith

theorem probe_width (A : Finset V) (h : cross Finset.univ A) :
    L (probe A) Finset.univ = 1 := by
  let U : Unit → Finset V := fun _ => Finset.univ
  let D : Profile V := coverage Finset.univ U (fun _ => 1)
  have h0 : D ∅ = 0 := by simp [D, coverage, hit]
  have v := read_cut h0 A
  unfold D at v
  rw [shared_sources, coverage_rep Finset.univ U (fun _ => 1) A] at v
  simp [U, term, h] at v
  exact v


theorem sharp_bound {H K : Profile V} (h0 : H ∅ = 0) (k0 : K ∅ = 0)
    {M : ℝ} (hm : 0 ≤ M) :
    (∀ A, |cut H A - cut K A| ≤ M) ↔
    (∀ p, |G H p - G K p| ≤ L p Finset.univ * M) := by
  constructor
  · intro h p
    have b := compare h0 k0 M (fun A => by linarith [(abs_le.mp (h A)).2]) p
    have c := compare k0 h0 M (fun A => by linarith [(abs_le.mp (h A)).1]) p
    rw [abs_le]
    constructor <;> linarith
  · intro h A
    by_cases ha : A = ∅
    · simpa [ha, cut, h0, k0] using hm
    by_cases hu : A = Finset.univ
    · simpa [hu, cut, h0, k0] using hm
    have hx : cross Finset.univ A := by
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ha
      refine ⟨⟨i,Finset.mem_univ _,hi⟩, ?_⟩
      by_contra hn
      exact hu (Finset.eq_univ_of_forall fun j => by
        by_contra hj
        exact hn ⟨j,Finset.mem_univ _,hj⟩)
    simpa only [read_cut h0, read_cut k0, probe_width A hx, one_mul] using h (probe A)

/- Euclidean calibration, via the integral of absolute sine over a period. -/
theorem abs_sine (a : ℝ) : (∫ θ in (0:ℝ)..π, |sin (θ + a)|) = 2 := by
  let f : ℝ → ℝ := fun t => |sin t|
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    Real.continuous_sin.abs.intervalIntegrable _ _
  have b : (∫ t in (0:ℝ)..π, f t) = 2 := by
    have eq : (∫ t in (0:ℝ)..π, f t) = ∫ t in (0:ℝ)..π, sin t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    rw [eq, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  have hp : (∫ t in π..π+a, f t) = ∫ t in (0:ℝ)..a, f t := by
    simpa [f, Real.sin_add_pi, add_comm a π] using
      (intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := a) f π).symm
  change (∫ θ in (0:ℝ)..π, f (θ + a)) = 2
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (π+a)),
    intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π (π+a))]

def edge (p : Place V) (i j : V) : ℝ :=
  ‖(⟨(p i).2 - (p j).2, (p i).1 - (p j).1⟩ : ℂ)‖

omit [Fintype V] [DecidableEq V] in
theorem edge_integral (p : Place V) (i j : V) :
    (∫ θ in (0:ℝ)..π, |proj p θ i - proj p θ j|) = 2 * edge p i j := by
  let z : ℂ := ⟨(p i).2 - (p j).2, (p i).1 - (p j).1⟩
  have h (θ : ℝ) : proj p θ i - proj p θ j = ‖z‖ * sin (θ + z.arg) := by
    rw [Real.sin_add, mul_add, mul_left_comm ‖z‖ (sin θ), Complex.norm_mul_cos_arg,
      mul_left_comm ‖z‖ (cos θ), Complex.norm_mul_sin_arg]
    simp only [proj, z]
    ring
  simp_rw [h, abs_mul, abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul, abs_sine, mul_comm]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem polygon (p : Place V) (B : Finset V) {I : Type} (F : Finset I)
    (a b : I → V)
    (variation : ∀ θ, 2 * width B (proj p θ) =
      ∑ i ∈ F, |proj p θ (a i) - proj p θ (b i)|) :
    L p B = (∑ i ∈ F, edge p (a i) (b i)) / 2 := by
  have hc (i : V) : Continuous (fun θ => proj p θ i) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have h := congrArg (fun f : ℝ → ℝ => ∫ θ in (0:ℝ)..π, f θ) (funext variation)
  dsimp only at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum
      (f := fun i θ => |proj p θ (a i) - proj p θ (b i)|)
      (fun i _ => ((hc (a i)).sub (hc (b i))).abs.intervalIntegrable _ _)] at h
  simp_rw [edge_integral] at h
  rw [← Finset.mul_sum] at h
  unfold L
  linarith

omit [Fintype V] in
theorem triangle (p : Place V) (i j k : V) :
    L p {i,j,k} = (edge p i j + edge p j k + edge p k i) / 2 := by
  let a : Fin 3 → V := ![i,j,k]
  let b : Fin 3 → V := ![j,k,i]
  have h (θ : ℝ) : 2 * width {i,j,k} (proj p θ) =
      ∑ t, |proj p θ (a t) - proj p θ (b t)| := by
    have hx : ({i,j,k} : Finset V).Nonempty := by simp
    rw [width, dif_pos hx]
    simp [Finset.sup'_insert, Finset.inf'_insert, Fin.sum_univ_succ, a, b,
      max_def, min_def, abs_eq_max_neg]
    split_ifs <;> linarith
  simpa [a,b,Fin.sum_univ_succ, add_assoc] using polygon p {i,j,k} Finset.univ a b h


/- A distribution-level obstruction. The two bits indexing the four
   outcomes are uniform. No numerical approximations to logarithms. -/
namespace Example
abbrev Site := Fin 3
abbrev Sample := Fin 4
abbrev Table := Site → Sample → Bool
def fair : Law Sample where
  q := fun _ => 1 / 4
  pos := fun _ => by norm_num
  total := by simp [Sample]

def copies : Table := fun _ => ![false,false,true,true]
def parity : Table :=
  ![![false,false,true,true], ![false,true,false,true], ![false,true,true,false]]

def rel (D : Table) (i : Site) (x y : Sample) := D i x = D i y
def size (D : Table) (A : Finset Site) (x : Sample) : ℕ :=
  (Finset.univ.filter fun y => ∀ i ∈ A, D i x = D i y).card

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem count_copy : ∀ A x, size copies A x = if A.card = 0 then 4 else 2 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem count_parity : ∀ A x, size parity A x =
    if A.card = 0 then 4 else if A.card = 1 then 2 else 1 := by decide

theorem from_size (D : Table) (A : Finset Site) (n : ℕ)
    (h : ∀ x, size D A x = n) :
    marg fair (rel D) A = -Real.log (n * (1 / 4 : ℝ)) / Real.log 2 := by
  have hx (x : Sample) : mass fair (fun a b => ∀ i ∈ A, rel D i a b) x =
      (n : ℝ) * (1/4) := by
    unfold mass rel
    calc
      _ = ∑ _y ∈ Finset.univ.filter (fun y => ∀ i ∈ A, D i x = D i y), (1/4 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : ∀ i ∈ A, D i x = D i y <;> simp [hy, fair]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← h x]
        rfl
  unfold marg entropy
  simp_rw [hx]
  rw [← Finset.sum_mul, fair.total, one_mul]

theorem one_bit : -Real.log (2 * (1 / 4 : ℝ)) / Real.log 2 = 1 := by
  rw [show (2:ℝ) * (1/4) = 2⁻¹ by norm_num, Real.log_inv, neg_neg,
    div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem two_bits : -Real.log (1 * (1 / 4 : ℝ)) / Real.log 2 = 2 := by
  rw [show (1:ℝ) * (1/4) = ((2:ℝ)^2)⁻¹ by norm_num, Real.log_inv,
    neg_neg, Real.log_pow, mul_div_assoc, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  norm_num

theorem copy_H (A : Finset Site) : marg fair (rel copies) A =
    if A.card = 0 then 0 else 1 := by
  rw [from_size copies A _ (count_copy A)]
  split_ifs
  · norm_num
  · simpa only [Nat.cast_ofNat] using one_bit

theorem parity_H (A : Finset Site) : marg fair (rel parity) A =
    if A.card = 0 then 0 else if A.card = 1 then 1 else 2 := by
  rw [from_size parity A _ (count_parity A)]
  split_ifs
  · norm_num
  · exact one_bit
  · simpa only [Nat.cast_one] using two_bits

theorem same_G (p : Place Site) : G (marg fair (rel copies)) p =
    G (marg fair (rel parity)) p := by
  apply (distinguish (marg_empty _ _) (marg_empty _ _)).mpr _ p
  intro A
  unfold cut
  simp only [copy_H, parity_H, Finset.card_compl, Finset.card_univ, Fintype.card_fin, Site]
  have b : A.card ≤ 3 := by simpa [Site] using Finset.card_le_univ A
  have r : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases r with r | r | r | r <;> norm_num [r]

theorem different_H : marg fair (rel copies) Finset.univ = 1 ∧
    marg fair (rel parity) Finset.univ = 2 := by
  rw [copy_H, parity_H]
  norm_num [Site]
end Example



/- Nonnegativity for actual finite observables. -/
def agree (X : V → Ω → Ω → Prop) (A : Finset V) (x y : Ω) :=
  ∀ i ∈ A, X i x y

omit [Fintype V] [DecidableEq V] [Fintype Ω] in
theorem agree_equiv {X : V → Ω → Ω → Prop} (hx : ∀ i, Equivalence (X i)) (A : Finset V) :
    Equivalence (agree X A) where
  refl x i _ := (hx i).refl x
  symm h i hi := (hx i).symm (h i hi)
  trans h k i hi := (hx i).trans (h i hi) (k i hi)

theorem ratio_bound (P : Law Ω) (R S : Ω → Ω → Prop)
    (hr : Equivalence R) (hs : Equivalence S) :
    (∑ x, P.q x * (mass P R x * mass P S x / mass P (fun a b => R a b ∧ S a b) x)) ≤ 1 := by
  classical
  let D := fun a b => R a b ∧ S a b
  let e (x y z : Ω) := if R x y ∧ S x z then P.q x / mass P D x else 0
  have cap (y z : Ω) : ∑ x, e x y z ≤ 1 := by
    by_cases h : ∃ u, R u y ∧ S u z
    · obtain ⟨u,ru,su⟩ := h
      have pos := mass_pos P D (fun a => ⟨hr.refl a, hs.refl a⟩) u
      have v (x : Ω) : e x y z = (if D u x then P.q x else 0) / mass P D u := by
        have iff : (R x y ∧ S x z) ↔ D u x :=
          ⟨fun g => ⟨hr.trans ru (hr.symm g.1),hs.trans su (hs.symm g.2)⟩,
           fun g => ⟨hr.trans (hr.symm g.1) ru,hs.trans (hs.symm g.2) su⟩⟩
        by_cases a : D u x
        · have he : D x = D u := by
            funext b
            exact propext ⟨fun f => ⟨hr.trans a.1 f.1,hs.trans a.2 f.2⟩,
              fun f => ⟨hr.trans (hr.symm a.1) f.1, hs.trans (hs.symm a.2) f.2⟩⟩
          have eq : mass P D x = mass P D u := by unfold mass; rw [he]
          simp only [e, if_pos (iff.mpr a), if_pos a, eq]
        · simp [e, iff, a]
      simp_rw [v]
      rw [← Finset.sum_div]
      have hs1 : (∑ i, if D u i then P.q i else 0) = mass P D u := by
        unfold mass
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases q : D u i <;> simp [q]
      rw [hs1, div_self pos.ne']
    · have hz : ∀ x, ¬(R x y ∧ S x z) := not_exists.mp h
      simp [e, hz]
  have expand (x : Ω) :
      P.q x * (mass P R x * mass P S x / mass P D x) =
      ∑ y, ∑ z, P.q y * P.q z * e x y z := by
    change P.q x * ((∑ y, if R x y then P.q y else 0) *
        (∑ z, if S x z then P.q z else 0) / mass P D x) = _
    rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases a : R x y <;> by_cases b : S x z <;> simp [e,a,b]
    ring
  change (∑ x, P.q x * (mass P R x * mass P S x / mass P D x)) ≤ 1
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y, ∑ z, P.q y * P.q z := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (P.pos y).le (P.pos z).le) (cap y z)
    _ = 1 := by simp_rw [← Finset.mul_sum, P.total, mul_one, P.total]

theorem entropy_subadd (P : Law Ω) (R S : Ω → Ω → Prop)
    (hr : Equivalence R) (hs : Equivalence S) :
    entropy P (fun a b => R a b ∧ S a b) ≤ entropy P R + entropy P S := by
  let D := fun a b => R a b ∧ S a b
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h : (∑ x, P.q x * Real.log (mass P R x * mass P S x / mass P D x)) ≤ 0 := by
    calc
      _ ≤ ∑ x, P.q x * (mass P R x * mass P S x / mass P D x - 1) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos ?_) (P.pos x).le
        exact div_pos (mul_pos (mass_pos P R hr.refl x) (mass_pos P S hs.refl x))
          (mass_pos P D (fun a => ⟨hr.refl a,hs.refl a⟩) x)
      _ ≤ 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, P.total]
        exact sub_nonpos.mpr (ratio_bound P R S hr hs)
  have he : entropy P D - (entropy P R + entropy P S) =
      (∑ x, P.q x * Real.log (mass P R x * mass P S x / mass P D x)) / Real.log 2 := by
    unfold entropy
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have r := (mass_pos P R hr.refl x).ne'
    have s := (mass_pos P S hs.refl x).ne'
    have d := (mass_pos P D (fun a => ⟨hr.refl a,hs.refl a⟩) x).ne'
    rw [Real.log_div (mul_ne_zero r s) d, Real.log_mul r s]
    ring
  exact sub_nonpos.mp (he.trans_le (div_nonpos_of_nonpos_of_nonneg h h2.le))

theorem cut_nonneg (P : Law Ω) (X : V → Ω → Ω → Prop)
    (hx : ∀ i, Equivalence (X i)) (A : Finset V) : 0 ≤ cut (marg P X) A := by
  have he : agree X Finset.univ =
      (fun a b => agree X A a b ∧ agree X Aᶜ a b) := by
    funext a b
    apply propext
    constructor
    · intro h
      exact ⟨fun i _ => h i (Finset.mem_univ _),fun i _ => h i (Finset.mem_univ _)⟩
    · intro h i _
      by_cases hi : i ∈ A
      · exact h.1 i hi
      · exact h.2 i (Finset.mem_compl.mpr hi)
  apply sub_nonneg.mpr
  change entropy P (agree X Finset.univ) ≤ _
  rw [he]
  exact entropy_subadd P _ _ (agree_equiv hx A) (agree_equiv hx Aᶜ)

theorem G_nonneg (P : Law Ω) (X : V → Ω → Ω → Prop)
    (hx : ∀ i, Equivalence (X i)) (p : Place V) : 0 ≤ G (marg P X) p := by
  have b := compare (H := fun _ => 0) rfl (marg_empty P X) 0
    (fun A => by simpa [cut] using cut_nonneg P X hx A) p
  have z : G (fun _ => 0) p = 0 := by simp [G, line, cut]
  simpa [z] using b

theorem G_add {H K : Profile V} (h0 : H ∅ = 0) (k0 : K ∅ = 0) (p : Place V) :
    G (H + K) p = G H p + G K p := by
  have add (u : V → ℝ) : line (H + K) u = line H u + line K u := by
    have e (A : Finset V) : cut (H + K) A = cut H A + cut K A := by
      simp only [cut, Pi.add_apply]; ring
    unfold line
    simp_rw [e]
    rw [integral_add (cut_int h0 u) (cut_int k0 u)]
  unfold G
  simp_rw [add]
  rw [intervalIntegral.integral_add ((line_cont h0 p).intervalIntegrable _ _)
    ((line_cont k0 p).intervalIntegrable _ _), add_div]

/- A projection-free combinatorial certificate for the perimeter:
   every separating affine cut crosses two boundary edges. -/
omit [Fintype V] in
theorem pair_width (u : V → ℝ) (i j : V) :
    width {i,j} u = |u i - u j| := by
  have hx : ({i,j} : Finset V).Nonempty := by simp
  rw [width, dif_pos hx]
  simp [Finset.sup'_insert, Finset.inf'_insert, max_def, min_def, abs_eq_max_neg]
  split_ifs <;> linarith

theorem boundary (p : Place V) (B : Finset V) {I : Type} (F : Finset I)
    (a b : I → V)
    (cuts : ∀ θ t, term B (left (proj p θ) t) 2 =
      ∑ i ∈ F, term {a i,b i} (left (proj p θ) t) 1) :
    L p B = (∑ i ∈ F, edge p (a i) (b i)) / 2 := by
  apply polygon p B F a b
  intro θ
  have e := congrArg (fun f : ℝ → ℝ => ∫ t : ℝ, f t) (funext (cuts θ))
  dsimp only at e
  rw [strip_integral, integral_finset_sum F
    (f := fun i t => term {a i,b i} (left (proj p θ) t) 1)
    (fun i _ => strip_integrable _ _ _)] at e
  simp_rw [strip_integral, pair_width, mul_one] at e
  rwa [mul_comm]

theorem uniform_entropy (P : Law Ω) (R : Ω → Ω → Prop) (d : ℕ)
    (uniform : ∀ x, mass P R x = (d : ℝ)⁻¹) :
    entropy P R = Real.log d / Real.log 2 := by
  unfold entropy
  simp_rw [uniform, Real.log_inv, neg_neg]
  rw [← Finset.sum_mul, P.total, one_mul]
end GeoMI


-- Main results and their logical dependencies
#print axioms GeoMI.strip_integral
#print axioms GeoMI.geometric_formula
#print axioms GeoMI.independent_formula
#print axioms GeoMI.signed_formula
#print axioms GeoMI.shannon_formula
#print axioms GeoMI.cut_nonneg
#print axioms GeoMI.G_nonneg
#print axioms GeoMI.G_add
#print axioms GeoMI.read_cut
#print axioms GeoMI.distinguish
#print axioms GeoMI.sharp_bound
#print axioms GeoMI.probe_width
#print axioms GeoMI.edge_integral
#print axioms GeoMI.polygon
#print axioms GeoMI.boundary
#print axioms GeoMI.uniform_entropy
#print axioms GeoMI.triangle
#print axioms GeoMI.Example.same_G
#print axioms GeoMI.Example.different_H
