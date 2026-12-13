import Entropy

/-!
# Conditional generation and a Wyner-type lower bound

Laws in this file may have zero entries. Free distributions are a parameter.
Only closure under marginals and independent products is needed for additivity.
No assumption about existence of an optimizing ensemble is needed.
-/
noncomputable section
open Real
namespace GeoEntropy.Roof

variable {T U : Type} [Fintype T] [Fintype U]

structure Dist (T : Type) [Fintype T] where
  q : T → ℝ
  nn : ∀ x, 0 ≤ q x
  total : ∑ x, q x = 1

def H (P : Dist T) := (∑ x, P.q x * -log (P.q x)) / log 2

def tensor (P : Dist T) (Q : Dist U) : Dist (T × U) where
  q z := P.q z.1 * Q.q z.2
  nn z := mul_nonneg (P.nn _) (Q.nn _)
  total := by simp [Fintype.sum_prod_type,← Finset.mul_sum,P.total,Q.total]

def fst (J : Dist (T × U)) : Dist T where
  q x := ∑ y, J.q (x,y)
  nn x := Finset.sum_nonneg fun _ _ => J.nn _
  total := by rw [← Fintype.sum_prod_type,J.total]

def snd (J : Dist (T × U)) : Dist U where
  q y := ∑ x, J.q (x,y)
  nn y := Finset.sum_nonneg fun _ _ => J.nn _
  total := by rw [Finset.sum_comm,← Fintype.sum_prod_type,J.total]

theorem gibbs (P Q : Dist T) (h : ∀ x, 0 < P.q x → 0 < Q.q x) :
    H P ≤ (∑ x, P.q x * -log (Q.q x)) / log 2 := by
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  calc
    _ ≤ ∑ x, (P.q x * -log (Q.q x) + (Q.q x - P.q x)) := by
      apply Finset.sum_le_sum
      intro x _
      rcases (P.nn x).eq_or_lt with hz|hp
      · simp [← hz,Q.nn]
      have hq := h x hp
      have b := log_le_sub_one_of_pos (div_pos hq hp)
      rw [log_div hq.ne' hp.ne'] at b
      have g := mul_le_mul_of_nonneg_left b hp.le
      rw [mul_sub (P.q x) (_ / _),mul_div_cancel₀ _ hp.ne'] at g
      linarith
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,P.total,Q.total]; ring

theorem entropy_bound (P : Dist T) : H P ≤ (Fintype.card T : ℝ) / log 2 := by
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  calc
    _ ≤ ∑ _ : T, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rcases (P.nn x).eq_or_lt with hz|hp
      · simp [← hz]
      have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at b
      have g := mul_le_mul_of_nonneg_left b hp.le
      rw [mul_sub,mul_inv_cancel₀ hp.ne'] at g
      linarith
    _ = _ := by simp

theorem entropy_product (P : Dist T) (Q : Dist U) : H (tensor P Q) = H P + H Q := by
  unfold H
  rw [← add_div,Fintype.sum_prod_type]
  congr 1
  calc
    _ = ∑ x, ∑ y, ((P.q x * -log (P.q x)) * Q.q y +
        P.q x * (Q.q y * -log (Q.q y))) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp [tensor]
      by_cases hp : P.q x = 0
      · simp [hp]
      by_cases hq : Q.q y = 0
      · simp [hq]
      rw [log_mul hp hq]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,P.total,Q.total,
        one_mul,mul_one]

theorem entropy_joint (J : Dist (T × U)) : H J ≤ H (fst J) + H (snd J) := by
  have pos (z : T × U) (h : 0 < J.q z) :
      0 < (fst J).q z.1 ∧ 0 < (snd J).q z.2 :=
    ⟨h.trans_le (Finset.single_le_sum (f := fun y => J.q (z.1,y))
      (fun _ _ => J.nn _) (Finset.mem_univ z.2)),
    h.trans_le (Finset.single_le_sum (f := fun x => J.q (x,z.2))
      (fun _ _ => J.nn _) (Finset.mem_univ z.1))⟩
  apply (gibbs J (tensor (fst J) (snd J)) (fun z h => mul_pos (pos z h).1 (pos z h).2)).trans
  have eq (z : T × U) :
      J.q z * -log ((tensor (fst J) (snd J)).q z) =
      J.q z * -log ((fst J).q z.1) + J.q z * -log ((snd J).q z.2) := by
    rcases (J.nn z).eq_or_lt with hz|hp
    · simp [← hz]
    change J.q z * -log ((fst J).q z.1 * (snd J).q z.2) = _
    rw [log_mul (pos z hp).1.ne' (pos z hp).2.ne']
    ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib,add_div]
  apply le_of_eq
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul]
    rfl
  · rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl

variable {P : Dist T} {Q : Dist U} {A : Dist T → Prop} {B : Dist U → Prop}
    {C : Dist (T × U) → Prop}

structure Mix (P : Dist T) (A : Dist T → Prop) where
  I : Type
  [fin : Fintype I]
  w : Dist I
  part : I → Dist T
  free : ∀ i, A (part i)
  avg : ∀ x, ∑ i, w.q i * (part i).q x = P.q x

attribute [instance] Mix.fin

def mean (m : Mix P A) := ∑ i, m.w.q i * H (m.part i)

def values (P : Dist T) (A : Dist T → Prop) : Set ℝ := {r | ∃ m : Mix P A, r = mean m}

def W (P : Dist T) (A : Dist T → Prop) := H P - sSup (values P A)

theorem bound (P : Dist T) (A : Dist T → Prop) : BddAbove (values P A) := by
  refine ⟨(Fintype.card T : ℝ) / log 2,?_⟩
  rintro _ ⟨m,rfl⟩
  calc
    _ ≤ ∑ i, m.w.q i * ((Fintype.card T : ℝ) / log 2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (entropy_bound _) (m.w.nn i)
    _ = _ := by rw [← Finset.sum_mul,m.w.total,one_mul]

theorem mean_le (m : Mix P A) : mean m ≤ sSup (values P A) :=
  le_csSup (bound P A) ⟨m,rfl⟩

theorem inhabited (m : Mix P A) : (values P A).Nonempty := ⟨mean m,m,rfl⟩

def productMix (closed : ∀ x y, A x → B y → C (tensor x y))
    (m : Mix P A) (n : Mix Q B) : Mix (tensor P Q) C where
  I := m.I × n.I
  w := tensor m.w n.w
  part z := tensor (m.part z.1) (n.part z.2)
  free z := closed _ _ (m.free _) (n.free _)
  avg z := by
    rw [Fintype.sum_prod_type]
    change _ = P.q z.1 * Q.q z.2
    rw [← m.avg,← n.avg,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [tensor]
    ring

theorem productMean (closed : ∀ x y, A x → B y → C (tensor x y))
    (m : Mix P A) (n : Mix Q B) :
    mean (productMix closed m n) = mean m + mean n := by
  unfold mean
  dsimp [productMix]
  rw [Fintype.sum_prod_type]
  simp_rw [entropy_product]
  dsimp [tensor]
  simp_rw [mul_add,Finset.sum_add_distrib]
  congr 1
  · simp_rw [mul_right_comm (m.w.q _) (n.w.q _) (H _)]
    simp [← Finset.mul_sum,n.w.total]
  · simp [mul_assoc,← Finset.mul_sum,← Finset.sum_mul,m.w.total]

def leftMix (left : ∀ z, C z → A (fst z))
    (m : Mix (tensor P Q) C) : Mix P A where
  I := m.I
  w := m.w
  part i := fst (m.part i)
  free i := left _ (m.free _)
  avg x := by
    dsimp [fst]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [m.avg]
    simp [tensor,← Finset.mul_sum,Q.total]

def rightMix (right : ∀ z, C z → B (snd z))
    (m : Mix (tensor P Q) C) : Mix Q B where
  I := m.I
  w := m.w
  part i := snd (m.part i)
  free i := right _ (m.free _)
  avg y := by
    dsimp [snd]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [m.avg]
    simp [tensor,← Finset.sum_mul,P.total]

theorem additive (m₀ : Mix P A) (n₀ : Mix Q B)
    (closed : ∀ x y, A x → B y → C (tensor x y))
    (left : ∀ z, C z → A (fst z)) (right : ∀ z, C z → B (snd z)) :
    W (tensor P Q) C = W P A + W Q B := by
  have eq : sSup (values (tensor P Q) C) = sSup (values P A) + sSup (values Q B) := by
    apply le_antisymm
    · apply csSup_le (inhabited (productMix closed m₀ n₀))
      rintro r ⟨m,rfl⟩
      apply le_trans _ (add_le_add (mean_le (leftMix left m)) (mean_le (rightMix right m)))
      unfold mean
      dsimp [leftMix,rightMix]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (entropy_joint _) (m.w.nn i)
    · apply le_sub_iff_add_le.mp
      apply csSup_le (inhabited m₀)
      rintro r ⟨m,rfl⟩
      apply le_sub_iff_add_le.mpr
      rw [add_comm]
      apply le_sub_iff_add_le.mp
      apply csSup_le (inhabited n₀)
      rintro s ⟨n,rfl⟩
      rw [le_sub_iff_add_le,add_comm,← productMean closed m n]
      exact mean_le _
  rw [W,W,W,entropy_product,eq]
  ring

/- Allow repeated mixture components, using the probability of the whole
   conditioning event as the bound on their likelihood ratio. -/
theorem event_upper (m : Mix P A) (a : m.I → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ i x, a i * (m.part i).q x ≤ P.q x) :
    W P A ≤ (∑ i, m.w.q i * -log (a i)) / log 2 := by
  have part (i : m.I) : m.w.q i * (∑ x, (m.part i).q x * -log (P.q x)) ≤
      m.w.q i * -log (a i) + m.w.q i * ∑ x, (m.part i).q x * -log ((m.part i).q x) := by
    rw [← mul_one (m.w.q i * -log (a i)),← (m.part i).total,
      Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (m.w.nn i).eq_or_lt with hw|hw
    · simp [← hw]
    rcases ((m.part i).nn x).eq_or_lt with hx|hx
    · simp [← hx]
    have bound := Real.log_le_log (mul_pos (ha i) hx) (h i x)
    rw [log_mul (ha i).ne' hx.ne'] at bound
    linarith [mul_le_mul_of_nonneg_left bound (mul_pos hw hx).le]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => part i)
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm,Finset.sum_add_distrib] at h
  have lhs (x : T) :
      ∑ i, m.w.q i * ((m.part i).q x * -log (P.q x)) = P.q x * -log (P.q x) := by
    simp_rw [← mul_assoc,← Finset.sum_mul,m.avg]
  simp_rw [lhs] at h
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (add_le_add le_rfl (mean_le m))
  unfold mean H
  simp_rw [← mul_div_assoc,← Finset.sum_div,← add_div,Finset.mul_sum]
  exact div_le_div_of_nonneg_right h (log_pos (by norm_num : (1:ℝ) < 2)).le

/- Dual certificate. A length assignment dominating the entropy of every
free law gives a lower bound, without optimizing over mixtures. -/
theorem certificate (m₀ : Mix P A) (g : T → ℝ)
    (h : ∀ R, A R → H R ≤ ∑ x, R.q x * g x) :
    H P - (∑ x, P.q x * g x) ≤ W P A := by
  apply sub_le_sub_left
  apply csSup_le (inhabited m₀)
  rintro r ⟨m,rfl⟩
  calc
    _ ≤ ∑ i, m.w.q i * ∑ x, (m.part i).q x * g x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (m.free i)) (m.w.nn i)
    _ = _ := by
      simp_rw [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,m.avg]

end GeoEntropy.Roof
