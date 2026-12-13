import Masked

/-!
# Fixed positions, varying active sets
A subset Möbius transform diagonalizes the map from total correlations to readings.
The convention here is the ordinary lower-set transform, not the signed coverage
atoms of GeoMI.lean. In particular the order-three coefficient of tc is minus co.
-/
noncomputable section
open GeoMI.Masked Real MeasureTheory
namespace GeoMI.Fixed
variable {V : Type} [Fintype V] [DecidableEq V]

def keep (H : Profile V) (A B : Finset V) : ℝ := H (A ∩ B)
def data (H : Profile V) (p : Place V) (A : Finset V) := G (keep H A) p

def coeff (F : Profile V) : Profile V := atom (fun A => F Finset.univ - F Aᶜ)

theorem expand {F : Profile V} (z : F ∅ = 0) (A : Finset V) :
    ∑ S ∈ A.powerset, coeff F S = F A := by
  unfold coeff
  rw [cumulative]
  simp [z]

omit [Fintype V] in
theorem unique {u v : Profile V}
    (h : ∀ A : Finset V, ∑ S ∈ A.powerset, u S = ∑ S ∈ A.powerset, v S) :
    u = v := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have a : A ∈ A.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have e := h A
    rw [← Finset.sum_erase_add _ u a, ← Finset.sum_erase_add _ v a] at e
    have small : ∑ S ∈ A.powerset.erase A, u S = ∑ S ∈ A.powerset.erase A, v S :=
      Finset.sum_congr rfl fun S hS => ih S (Finset.mem_ssubsets.mp hS)
    rw [small] at e
    exact add_left_cancel e

omit [Fintype V] [DecidableEq V] in
theorem tc0 {H : Profile V} (z : H ∅ = 0) : tc H ∅ = 0 := by simp [tc,z]

theorem zero_coeff {F : Profile V} (z : F ∅ = 0) : coeff F ∅ = 0 := by
  simpa [z] using expand z ∅

omit [Fintype V] in
theorem keep_tc {H : Profile V} (z : H ∅ = 0) (A B : Finset V) :
    tc (keep H A) B = tc H (A ∩ B) := by
  have e : A ∩ B = B.filter (fun i => i ∈ A) := by ext; simp [and_comm]
  unfold tc keep
  congr 1
  rw [e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ A
  · rw [if_pos h,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h)]
  · have g : A ∩ {i} = ∅ := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        exact (h a).elim
      · simp
    rw [g,z,if_neg h]

theorem part {F : Profile V} (z : F ∅ = 0) (A B : Finset V) :
    ∑ S ∈ A.powerset, (if S ⊆ B then coeff F S else 0) = F (A ∩ B) := by
  have e : A.powerset.filter (fun S => S ⊆ B) = (A ∩ B).powerset := by
    ext S
    simp [Finset.subset_inter_iff]
  rw [← Finset.sum_filter,e,expand z]

theorem crossing (S B : Finset V) (w : ℝ) (h : S = ∅ → w = 0) :
    w - (if S ⊆ B then w else 0) - (if S ⊆ Bᶜ then w else 0) = term S B w := by
  classical
  have h1 : S ⊆ B ↔ ¬ ∃ i ∈ S, i ∉ B := by simp [Finset.subset_iff]
  have h2 : S ⊆ Bᶜ ↔ ¬ ∃ i ∈ S, i ∈ B := by simp [Finset.subset_iff]
  by_cases l : ∃ i ∈ S, i ∈ B
  · by_cases r : ∃ i ∈ S, i ∉ B <;> simp [term,cross,h1,h2,l,r]
  · by_cases r : ∃ i ∈ S, i ∉ B
    · simp [term,cross,h1,h2,l,r]
    · have s : S = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro i hi
        by_cases hb : i ∈ B
        · exact l ⟨i,hi,hb⟩
        · exact r ⟨i,hi,hb⟩
      simp [term,h s]

theorem mask_rep {H : Profile V} (z : H ∅ = 0) (A : Finset V) :
    Represents A.powerset id (coeff (tc H)) (keep H A) := by
  intro B
  have e := tc_split (keep H A) B
  simp only [keep_tc z,Finset.inter_univ] at e
  have t : cut (keep H A) B = tc H A - tc H (A ∩ B) - tc H (A ∩ Bᶜ) := by linarith
  rw [t, ← part (tc0 z) A B, ← part (tc0 z) A Bᶜ, ← expand (tc0 z) A,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => crossing S B _ ?_
  rintro rfl
  exact zero_coeff (tc0 z)

theorem sum_rule {H : Profile V} (z : H ∅ = 0) (p : Place V) (A : Finset V) :
    data H p A = ∑ S ∈ A.powerset, L p S * coeff (tc H) S :=
  geometric_formula _ _ _ (mask_rep z A) p

theorem data0 {H : Profile V} (z : H ∅ = 0) (p : Place V) : data H p ∅ = 0 := by
  rw [sum_rule z]; simp [zero_coeff (tc0 z)]

theorem diagonal {H : Profile V} (z : H ∅ = 0) (p : Place V) (S : Finset V) :
    coeff (data H p) S = L p S * coeff (tc H) S := by
  have h : coeff (data H p) = fun T => L p T * coeff (tc H) T := by
    apply unique
    intro A
    rw [expand (data0 z p),sum_rule z]
  exact congrFun h S


omit [Fintype V] [DecidableEq V] in
theorem width_bound (p : Place V) (S : Finset V) {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    edge p i j ≤ L p S := by
  have hc (k : V) : Continuous (fun θ => proj p θ k) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have hx : S.Nonempty := ⟨i,hi⟩
  have h (θ : ℝ) : |proj p θ i - proj p θ j| ≤ width S (proj p θ) := by
    rw [width,dif_pos hx,abs_le]
    constructor <;> linarith [Finset.inf'_le (proj p θ) hi, Finset.inf'_le (proj p θ) hj,
      Finset.le_sup' (proj p θ) hi, Finset.le_sup' (proj p θ) hj]
  have e := intervalIntegral.integral_mono_on Real.pi_pos.le
    (((hc i).sub (hc j)).abs.intervalIntegrable (μ := volume) _ _)
    ((width_cont S p).intervalIntegrable _ _) (fun θ _ => h θ)
  rw [edge_integral] at e
  unfold L
  linarith

omit [Fintype V] [DecidableEq V] in
theorem width_pos {p : Place V} (hp : Function.Injective p)
    {S : Finset V} (hs : 1 < S.card) : 0 < L p S := by
  obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp hs
  apply lt_of_lt_of_le _ (width_bound p S hi hj)
  unfold edge
  apply norm_pos_iff.mpr
  intro e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  apply hij
  apply hp
  exact Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp a)

theorem small {H : Profile V} (z : H ∅ = 0) {S : Finset V} (hs : S.card ≤ 1) :
    coeff (tc H) S = 0 := by
  rcases Nat.eq_zero_or_pos S.card with h|h
  · rw [Finset.card_eq_zero.mp h, zero_coeff (tc0 z)]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    have e := expand (tc0 z) {i}
    have a : ({i} : Finset V).powerset = {∅,{i}} := by
      ext T
      simp [Finset.subset_singleton_iff]
    have a0 := zero_coeff (tc0 z)
    have hn : (∅ : Finset V) ∉ ({ {i} } : Finset (Finset V)) := by
      intro hh
      have he := Finset.mem_singleton.mp hh
      have he' : i ∈ (∅ : Finset V) := he.symm ▸ Finset.mem_singleton_self i
      simp at he'
    rw [a, Finset.sum_insert hn, Finset.sum_singleton, a0] at e
    simpa [tc] using e

/-- The quotient is set to zero for empty sets and singletons. -/
def decode (p : Place V) (g : Profile V) (A : Finset V) : ℝ :=
  ∑ S ∈ A.powerset, if 1 < S.card then coeff g S / L p S else 0

theorem invert {H : Profile V} (z : H ∅ = 0) {p : Place V} (hp : Function.Injective p) :
    decode p (data H p) = tc H := by
  funext A
  unfold decode
  conv_rhs => rw [← expand (tc0 z) A]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : 1 < S.card
  · rw [if_pos h, diagonal z, mul_comm, mul_div_cancel_right₀ _ (width_pos hp h).ne']
  · rw [if_neg h,small z (not_lt.mp h)]

theorem fixed_iff {H K : Profile V} (z : H ∅ = 0) (w : K ∅ = 0)
    {p : Place V} (hp : Function.Injective p) :
    data H p = data K p ↔ tc H = tc K := by
  constructor
  · intro e
    rw [← invert z hp, ← invert w hp,e]
  · intro e
    funext A
    rw [sum_rule z, sum_rule w,e]

/-- Even when two points coincide, the exact visibility criterion is local. -/
theorem visible_iff {H K : Profile V} (z : H ∅ = 0) (w : K ∅ = 0) (p : Place V) :
    data H p = data K p ↔
      ∀ S, L p S ≠ 0 → coeff (tc H) S = coeff (tc K) S := by
  constructor
  · intro h S hs
    apply mul_left_cancel₀ hs
    rw [← diagonal z, ← diagonal w,h]
  · intro h
    funext A
    rw [sum_rule z,sum_rule w]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hs : L p S = 0
    · simp [hs]
    · rw [h S hs]

/-- Noise amplification on each nontrivial Möbius coefficient. -/
theorem error_identity {H : Profile V} (z : H ∅ = 0) {p : Place V}
    (hp : Function.Injective p) {S : Finset V} (hs : 1 < S.card) (g : Profile V) :
    |coeff g S / L p S - coeff (tc H) S| =
      |coeff g S - coeff (data H p) S| / L p S := by
  have q := width_pos hp hs
  rw [diagonal z, div_sub' q.ne', abs_div, abs_of_pos q]


/-- A single target A needs only readings on subsets of A. -/
theorem local_coeff (F K : Profile V) (A : Finset V)
    (agree : ∀ B ⊆ A, F B = K B) (f0 : F ∅ = 0) (k0 : K ∅ = 0) :
    coeff F A = coeff K A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have e := (expand f0 A).trans ((agree A (Finset.Subset.refl _)).trans (expand k0 A).symm)
    have a : A ∈ A.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    rw [← Finset.sum_erase_add _ (coeff F) a, ← Finset.sum_erase_add _ (coeff K) a] at e
    have s : ∑ S ∈ A.powerset.erase A, coeff F S =
        ∑ S ∈ A.powerset.erase A, coeff K S := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have t := Finset.mem_ssubsets.mp hS
      exact ih S t (fun B hb => agree B (Finset.Subset.trans hb t.1))
    rw [s] at e
    exact add_left_cancel e

theorem local_iff {H K : Profile V} (z : H ∅ = 0) (w : K ∅ = 0)
    {p : Place V} (hp : Function.Injective p) (A : Finset V) :
    (∀ B ⊆ A, data H p B = data K p B) ↔ (∀ B ⊆ A, tc H B = tc K B) := by
  constructor
  · intro obs B hB
    rw [← invert z hp, ← invert w hp]
    unfold decode
    refine Finset.sum_congr rfl fun S hS => ?_
    have sub := Finset.Subset.trans (Finset.mem_powerset.mp hS) hB
    rw [local_coeff _ _ S (fun T ht => obs T (Finset.Subset.trans ht sub))
          (data0 z p) (data0 w p)]
  · intro h B hB
    rw [sum_rule z,sum_rule w]
    refine Finset.sum_congr rfl fun S hS => ?_
    have sub := Finset.Subset.trans (Finset.mem_powerset.mp hS) hB
    rw [local_coeff _ _ S (fun T ht => h T (Finset.Subset.trans ht sub)) (tc0 z) (tc0 w)]

theorem order_iff {H K : Profile V} (z : H ∅ = 0) (w : K ∅ = 0)
    {p : Place V} (hp : Function.Injective p) (k : ℕ) :
    (∀ A : Finset V, A.card ≤ k → data H p A = data K p A) ↔
    (∀ A : Finset V, A.card ≤ k → tc H A = tc K A) := by
  constructor
  · intro h A a
    exact (local_iff z w hp A).mp (fun B b => h B ((Finset.card_le_card b).trans a))
      A (Finset.Subset.refl _)
  · intro h A a
    exact (local_iff z w hp A).mpr (fun B b => h B ((Finset.card_le_card b).trans a))
      A (Finset.Subset.refl _)

/- Every nontrivial subset reading matters. The obstruction already occurs
   inside the cone of nonnegative weighted coverage profiles. -/
def shared (w : Profile V) : Profile V :=
  coverage (Finset.univ : Finset V).powerset id w

theorem shared_zero (w : Profile V) : shared w ∅ = 0 := by
  simp [shared,coverage,hit]

theorem split_profile {F : Profile V} (z : F ∅ = 0) :
    ∃ u v : Profile V, (∀ S, 0 ≤ u S) ∧ (∀ S, 0 ≤ v S) ∧ shared u = F + shared v := by
  let u := fun S => max (atom F S) 0
  let v := fun S => max (-(atom F S)) 0
  refine ⟨u,v,fun S => le_max_right _ _,fun S => le_max_right _ _,?_⟩
  funext A
  change shared u A = F A + shared v A
  conv_rhs => lhs; rw [← reconstruct z]
  unfold shared coverage
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold hit u v
  simp only [max_def]
  split_ifs <;> linarith

theorem synthesize {p : Place V} (hp : Function.Injective p)
    (q : Profile V) (lo : ∀ S : Finset V, S.card ≤ 1 → q S = 0) :
    ∃ F : Profile V, F ∅ = 0 ∧ data F p = q := by
  let r : Profile V := fun S => coeff q S / L p S
  let F : Profile V := fun A => -(∑ S ∈ A.powerset, r S)
  have q0 := lo ∅ (by simp)
  have r0 : r ∅ = 0 := by simp [r, zero_coeff q0]
  have z : F ∅ = 0 := by simp [F,r0]
  have smallq (S : Finset V) (h : S.card ≤ 1) : coeff q S = 0 := by
    have c := local_coeff q (tc (fun _ => 0)) S (by
      intro B b
      rw [lo B ((Finset.card_le_card b).trans h)]
      simp [tc]) q0 (tc0 rfl)
    exact c.trans (small rfl h)
  have one (i : V) : F {i} = 0 := by
    unfold F
    rw [Finset.sum_eq_zero]
    · simp
    · intro S h
      have le : S.card ≤ 1 := by simpa using Finset.card_le_card (Finset.mem_powerset.mp h)
      simp [r,smallq S le]
  have eq : coeff (tc F) = r := by
    apply unique
    intro A
    rw [expand (tc0 z)]
    unfold tc
    simp_rw [one]
    simp [F]
  refine ⟨F,z,?_⟩
  funext A
  rw [sum_rule z,eq]
  conv_rhs => rw [← expand q0 A]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : 1 < S.card
  · exact mul_div_cancel₀ _ (width_pos hp h).ne'
  · simp [r,smallq S (not_lt.mp h)]

theorem indispensable {p : Place V} (hp : Function.Injective p)
    (B : Finset V) (hb : 1 < B.card) :
    ∃ u v : Profile V, (∀ S, 0 ≤ u S) ∧ (∀ S, 0 ≤ v S) ∧
      (∀ A, data (shared u) p A = (if A = B then 1 else 0) + data (shared v) p A) ∧
      tc (shared u) ≠ tc (shared v) := by
  let q : Profile V := fun A => if A = B then 1 else 0
  obtain ⟨F,z,eq⟩ := synthesize hp q (by
    intro S h
    have ne : S ≠ B := by
      intro e
      rw [e] at h
      omega
    exact if_neg ne)
  obtain ⟨u,v,hu,hv,he⟩ := split_profile z
  have out (A : Finset V) : data (shared u) p A = q A + data (shared v) p A := by
    rw [he, ← eq]
    unfold data
    have add : keep (F + shared v) A = keep F A + keep (shared v) A := rfl
    rw [add, G_add (by simp [keep,z]) (by simp [keep,shared_zero])]
  refine ⟨u,v,hu,hv,out,?_⟩
  intro e
  have h := (fixed_iff (shared_zero u) (shared_zero v) hp).mpr e
  have b := out B
  rw [h] at b
  simp [q] at b

end GeoMI.Fixed

#print axioms GeoMI.Fixed.diagonal
#print axioms GeoMI.Fixed.width_pos
#print axioms GeoMI.Fixed.invert
#print axioms GeoMI.Fixed.fixed_iff
#print axioms GeoMI.Fixed.visible_iff
#print axioms GeoMI.Fixed.error_identity
#print axioms GeoMI.Fixed.local_iff
#print axioms GeoMI.Fixed.order_iff
#print axioms GeoMI.Fixed.synthesize
#print axioms GeoMI.Fixed.indispensable
