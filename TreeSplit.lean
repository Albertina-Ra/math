import Nested

/-! At a scale with no cheap source crossing a split, the actual
frozen-seed model factors. Its nested price obeys a Bellman formula. -/
noncomputable section
open scoped Classical
open GeoMI GeoEntropy.Roof GeoEntropy.Nested
namespace GeoEntropy.Tree

section Swap
variable {J : Type} [Fintype J] [DecidableEq J] {B : J → Type} [∀ j, Fintype (B j)]

def mixSeed (u : J → Prop) (x y : ∀ j, B j) : ∀ j, B j := fun j => if u j then x j else y j

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] in
theorem exchange (u : J → Prop) (x y : ∀ j, B j) :
    mixSeed u (mixSeed u x y) (mixSeed u y x) = x := by
  funext i
  by_cases h : u i <;> simp [mixSeed,h]

def shuffle (u : J → Prop) : ((∀ j, B j) × (∀ j, B j)) ≃ ((∀ j, B j) × (∀ j, B j)) where
  toFun z := (mixSeed u z.1 z.2,mixSeed u z.2 z.1)
  invFun z := (mixSeed u z.1 z.2,mixSeed u z.2 z.1)
  left_inv _ := Prod.ext (exchange _ _ _) (exchange _ _ _)
  right_inv _ := Prod.ext (exchange _ _ _) (exchange _ _ _)

theorem invariant (u : J → Prop) (q : ∀ j, Law (B j)) (s : Finset J)
    (w x y : ∀ j, B j) :
    let d := conditional (seeds q) (sameEquiv s) w
    d.q x * d.q y = d.q (mixSeed u x y) * d.q (mixSeed u y x) := by
  have prod : (seeds q).q x * (seeds q).q y =
      (seeds q).q (mixSeed u x y) * (seeds q).q (mixSeed u y x) := by
    dsimp [seeds]
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : u j <;> simp [mixSeed,h,mul_comm]
  have keep (a b : ∀ j, B j) (ha : same s w a) (hb : same s w b) :
      same s w (mixSeed u a b) := by
    intro i hi
    by_cases h : u i
    · simpa [mixSeed,h] using ha i hi
    simpa [mixSeed,h] using hb i hi
  have iff : (same s w x ∧ same s w y) ↔
      (same s w (mixSeed u x y) ∧ same s w (mixSeed u y x)) := by
    constructor
    · exact fun ⟨a,b⟩ => ⟨keep _ _ a b,keep _ _ b a⟩
    · rintro ⟨a,b⟩
      simpa only [exchange] using And.intro (keep _ _ a b) (keep _ _ b a)
  dsimp only [conditional]
  rw [div_mul_div_comm,div_mul_div_comm]
  simp_rw [ite_mul,zero_mul,mul_ite,mul_zero,← ite_and,iff,prod]

end Swap

variable {T Z V A B : Type} [Fintype T] [Fintype Z]
variable (p : Price V) (X : T → V → A) (Y : Z → V → B)

def Separate (t : ℝ) : Prop :=
  ∀ s, p.len s < t → ∀ i ∈ s, ∀ j ∈ s,
    (∃ a b, X a i ≠ X b i) → ∀ a b, Y a j = Y b j

theorem factors (ix : Function.Injective X) (iy : Function.Injective Y)
    {t : ℝ} (cut : Separate p X Y t) (d : Roof.Dist (T × Z))
    (hd : Free p (pair X Y) t d) : d = tensor (fst d) (snd d) := by
  cases hd with
  | @freeze J fi dj D fd q S f hl s cov w =>
    let u := fun e => ∃ i ∈ S e, ∃ a b, X a i ≠ X b i
    let μ := conditional (seeds q) (sameEquiv s) w
    have sw (x y : ∀ j, D j) (hx : same s w x) (hy : same s w y) :
        f (mixSeed u x y) = ((f x).1,(f y).2) := by
      apply Prod.ext
      · apply ix
        funext i
        by_contra h
        apply h
        apply congrArg Prod.fst (hl i _ _ ?_)
        intro e he
        exact if_pos (show u e from ⟨i,he,_,_,h⟩)
      · apply iy
        funext i
        by_contra h
        apply h
        apply congrArg Prod.snd (hl i _ _ ?_)
        intro e he
        by_cases ue : u e
        · rw [mixSeed,if_pos ue]
          have large : t ≤ p.len (S e) := by
            apply le_of_not_gt
            intro cheap
            obtain ⟨j,hj,a,b,ne⟩ := ue
            exact h (cut _ cheap j hj i he ⟨a,b,ne⟩ _ _)
          have hs := cov (Finset.mem_filter.mpr ⟨Finset.mem_univ e,large⟩)
          exact (hx e hs).symm.trans (hy e hs)
        exact if_neg ue
    rw [fst_image,snd_image]
    apply extLaw
    rintro ⟨a,b⟩
    dsimp only [tensor,imageLaw]
    let W := ∀ j, D j
    let F := fun z : W × W => if f z.1 = (a,b) then μ.q z.1 * μ.q z.2 else 0
    let G := fun z : W × W => if (f z.1).1 = a ∧ (f z.2).2 = b then μ.q z.1 * μ.q z.2 else 0
    have hsum : ∑ z, G z = ∑ z, F z := by
      refine Fintype.sum_equiv (shuffle u) G F ?_
      rintro ⟨x,y⟩
      dsimp [F,G,shuffle]
      rw [← invariant u q s w x y]
      by_cases hx : same s w x
      · by_cases hy : same s w y
        · simp only [sw x y hx hy,Prod.mk.injEq,μ]
        simp [μ,conditional,hy]
      simp [μ,conditional,hx]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hsum
    dsimp only [F,G] at hsum
    have factor (x : W) :
        (∑ y, if f x = (a,b) then μ.q x * μ.q y else 0) =
        if f x = (a,b) then μ.q x else 0 := by
      by_cases h : f x = (a,b) <;> simp [h,← Finset.mul_sum,μ.total]
    refine Eq.trans ?_ (hsum.symm.trans ?_)
    · refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans ?_ (factor x).symm
      by_cases h : f x = (a,b) <;> simp [h,μ]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a' : (f x).1 = a <;> by_cases b' : (f y).2 = b <;> simp [a',b',μ]


def bill (d : Roof.Dist (T × Z)) (t : Stage) (l : List Stage)
    (m : Mix d (Free p (pair X Y) t.threshold)) :=
  (1 + width (t::l)) * (H d - mean m) +
    ∑ i, m.w.q i * (price p X l (fst (m.part i)) + price p Y l (snd (m.part i)))

theorem bellman (ix : Function.Injective X) (iy : Function.Injective Y)
    (t : Stage) (cut : Separate p X Y t.threshold) (l : List Stage) (d : Roof.Dist (T × Z)) :
    IsGLB (Set.range (bill p X Y d t l)) (price p (pair X Y) (t::l) d) := by
  let C := (1 + width (t::l)) * H d
  let R := fun w => t.weight * H w + reward p (pair X Y) l w
  have ident (m : Mix d (Free p (pair X Y) t.threshold)) :
      bill p X Y d t l m = C - meanAt R m := by
    have eq (i : m.I) : price p X l (fst (m.part i)) + price p Y l (snd (m.part i)) =
        (1 + width (t::l)) * H (m.part i) - R (m.part i) := by
      rw [← Nested.additive,← factors p X Y ix iy cut _ (m.free i)]
      dsimp [R,price,Nested.width]
      ring
    unfold bill
    simp_rw [eq,mul_sub,Finset.sum_sub_distrib]
    unfold mean meanAt
    simp_rw [mul_left_comm (m.w.q _) (1 + width (t::l)),← Finset.mul_sum]
    dsimp [C]
    ring
  constructor
  · rintro _ ⟨m,rfl⟩
    rw [ident]
    exact sub_le_sub_left (choose p (pair X Y) t l m) _
  · intro v hv
    change v ≤ C - reward p (pair X Y) (t::l) d
    rw [le_sub_comm,reward]
    apply csSup_le (nonempty p (pair X Y) d t _)
    rintro _ ⟨m,rfl⟩
    have h := hv (Set.mem_range_self m)
    rw [ident] at h
    exact le_sub_comm.mp h

#print axioms factors
#print axioms bellman
end GeoEntropy.Tree
