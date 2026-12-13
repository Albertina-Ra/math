import Entropy

/-! Additivity of the component price and planar calibration. -/
open MeasureTheory
noncomputable section
namespace GeoEntropy

variable {V T U A B : Type}
variable (p : Price V) (X : T → V → A) (Y : U → V → B)

def pair (z : T × U) (i : V) := (X z.1 i, Y z.2 i)

def both (R : T → T → Prop) (S : U → U → Prop) (x y : T × U) :=
  R x.1 y.1 ∧ S x.2 y.2

theorem components_pair (t : ℝ) :
    Connected p (pair X Y) t = both (Connected p X t) (Connected p Y t) := by
  funext a b
  apply propext
  constructor
  · intro h
    exact ⟨Relation.ReflTransGen.lift Prod.fst (fun _ _ ⟨S,hS,hxy⟩ =>
      ⟨S,hS,fun i hi => congrArg Prod.fst (hxy i hi)⟩) h,
      Relation.ReflTransGen.lift Prod.snd (fun _ _ ⟨S,hS,hxy⟩ =>
      ⟨S,hS,fun i hi => congrArg Prod.snd (hxy i hi)⟩) h⟩
  · rintro ⟨h,k⟩
    apply Relation.ReflTransGen.trans (b := (b.1,a.2))
    · exact Relation.ReflTransGen.lift (fun x => (x,a.2)) (fun _ _ ⟨S,hS,hx⟩ =>
        ⟨S,hS,fun i hi => Prod.ext (hx i hi) rfl⟩) h
    · exact Relation.ReflTransGen.lift (fun y => (b.1,y)) (fun _ _ ⟨S,hS,hy⟩ =>
        ⟨S,hS,fun i hi => Prod.ext rfl (hy i hi)⟩) k

variable [Fintype T] [Fintype U] (P : GeoMI.Law T) (Q : GeoMI.Law U)

def independentPair : GeoMI.Law (T × U) where
  q z := P.q z.1 * Q.q z.2
  pos z := mul_pos (P.pos _) (Q.pos _)
  total := by simp [Fintype.sum_prod_type,← Finset.mul_sum,P.total,Q.total]

theorem entropy_both (R : T → T → Prop) (S : U → U → Prop)
    (hr : Reflexive R) (hs : Reflexive S) :
    GeoMI.entropy (independentPair P Q) (both R S) =
      GeoMI.entropy P R + GeoMI.entropy Q S := by
  classical
  have fac (z : T × U) : GeoMI.mass (independentPair P Q) (both R S) z =
      GeoMI.mass P R z.1 * GeoMI.mass Q S z.2 := by
    unfold GeoMI.mass
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a : R z.1 x <;> by_cases b : S z.2 y <;> simp [both,a,b,independentPair]
  let u (x : T) := P.q x * (-Real.log (GeoMI.mass P R x) / Real.log 2)
  let v (y : U) := Q.q y * (-Real.log (GeoMI.mass Q S y) / Real.log 2)
  calc
    _ = ∑ x, ∑ y, (u x * Q.q y + P.q x * v y) := by
      unfold GeoMI.entropy
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [fac,Real.log_mul (GeoMI.mass_pos P R hr _).ne' (GeoMI.mass_pos Q S hs _).ne']
      dsimp [independentPair,u,v]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        P.total,Q.total,mul_one,one_mul]
      rfl

variable [Fintype V]

theorem additive :
    score p (pair X Y) (independentPair P Q) = score p X P + score p Y Q := by
  have hl (t : ℝ) : layer p (pair X Y) (independentPair P Q) t =
      layer p X P t + layer p Y Q t := by
    unfold layer
    rw [components_pair,entropy_both P Q _ _ (fun _ => .refl) (fun _ => .refl)]
  have hj : (fun a b => pair X Y a = pair X Y b) =
      both (fun x y => X x = X y) (fun x y => Y x = Y y) := by
    funext a b
    simp [funext_iff,pair,both,forall_and]
  unfold score
  simp_rw [hl]
  rw [hj,entropy_both P Q (fun x y => X x = X y) (fun x y => Y x = Y y) (fun _ => rfl) (fun _ => rfl),
      intervalIntegral.integral_add (decreasing p X P).intervalIntegrable
        (decreasing p Y Q).intervalIntegrable]
  ring

section Plane
open GeoMI
omit [Fintype V] in
theorem planar_mono (pos : Place V) : Monotone (L pos) := by
  intro S T h
  have le (u : V → ℝ) : width S u ≤ width T u := by
    by_cases hs : S.Nonempty
    · have ht := hs.mono h
      rw [width,dif_pos hs,width,dif_pos ht]
      exact sub_le_sub (Finset.sup'_le _ _ (fun i hi => Finset.le_sup' u (h hi)))
        (Finset.le_inf' _ _ (fun i hi => Finset.inf'_le u (h hi)))
    · rw [width,dif_neg hs]
      by_cases ht : T.Nonempty
      · rw [width,dif_pos ht]
        obtain ⟨i,hi⟩ := ht
        exact sub_nonneg.mpr ((Finset.inf'_le u hi).trans (Finset.le_sup' u hi))
      · rw [width,dif_neg ht]
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on Real.pi_pos.le
      ((width_cont S pos).intervalIntegrable _ _) ((width_cont T pos).intervalIntegrable _ _)
        (fun t _ => le (proj pos t))) (by norm_num)

def planar (pos : Place V) (scale : ℝ) (h : 0 ≤ scale) : Price V where
  len S := scale * L pos S
  empty := by simp [L,width]
  mono _ _ sub := mul_le_mul_of_nonneg_left (planar_mono pos sub) h

end Plane

#print axioms GeoEntropy.additive
#print axioms GeoEntropy.planar_mono
end GeoEntropy
