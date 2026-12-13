import Bridge
import EntropyLaws

/-! Closure of actual finite independent-source networks, including
conditioning on any fixed collection covering all expensive sources. -/
noncomputable section
open scoped Classical
open GeoMI
namespace GeoEntropy.Roof

variable {T Z W V A B : Type} [Fintype T] [Fintype Z] [Fintype W]

theorem extLaw {p q : Dist T} (h : ∀ x, p.q x = q.q x) : p = q := by
  cases p; cases q; simp_all [funext_iff]

theorem fst_image (p : Dist W) (f : W → T × Z) :
    fst (imageLaw p f) = imageLaw p (fun x => (f x).1) := by
  apply extLaw
  intro t
  dsimp only [fst,imageLaw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ht : (f x).1 = t <;> simp [Prod.ext_iff,ht]

theorem snd_image (p : Dist W) (f : W → T × Z) :
    snd (imageLaw p f) = imageLaw p (fun x => (f x).2) := by
  apply extLaw
  intro t
  dsimp only [snd,imageLaw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ht : (f x).2 = t <;> simp [Prod.ext_iff,ht]

variable (p : Price V) (X : T → V → A) (Y : Z → V → B) (r : ℝ)

theorem free_fst (d : Dist (T × Z)) (h : Free p (pair X Y) r d) : Free p X r (fst d) := by
  cases h with
  | freeze q S f hl s cover x =>
    rw [fst_image]
    exact .freeze q S _ (fun i u v a => congrArg Prod.fst (hl i u v a)) s cover x

theorem free_snd (d : Dist (T × Z)) (h : Free p (pair X Y) r d) : Free p Y r (snd d) := by
  cases h with
  | freeze q S f hl s cover x =>
    rw [snd_image]
    exact .freeze q S _ (fun i u v a => congrArg Prod.snd (hl i u v a)) s cover x

section Join
variable {M N : Type} [Fintype M] [Fintype N]

theorem join_cond (e : W ≃ M × N) (d : Law W) (a : Law M) (b : Law N)
    (massprod : ∀ w, d.q w = a.q (e w).1 * b.q (e w).2)
    {R : W → W → Prop} {S : M → M → Prop} {U : N → N → Prop}
    (hr : Equivalence R) (hs : Equivalence S) (hu : Equivalence U)
    (splitR : ∀ w v, R w v ↔ S (e w).1 (e v).1 ∧ U (e w).2 (e v).2)
    (x : W) (f : M → T) (g : N → Z) :
    imageLaw (conditional d hr x) (fun w => (f (e w).1,g (e w).2)) =
      tensor (imageLaw (conditional a hs (e x).1) f)
        (imageLaw (conditional b hu (e x).2) g) := by
  have denom : mass d R x = mass a S (e x).1 * mass b U (e x).2 := by
    unfold mass
    let l := fun i => if S (e x).1 i then a.q i else 0
    let k := fun j => if U (e x).2 j then b.q j else 0
    calc
      _ = ∑ w : M × N, l w.1 * k w.2 := by
        refine Fintype.sum_equiv e _ _ fun w => ?_
        rw [massprod]
        by_cases h : S (e x).1 (e w).1 <;> by_cases h' : U (e x).2 (e w).2 <;>
          simp [l,k,splitR,h,h']
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,← Finset.sum_mul]; rfl
  have term (w : W) : (conditional d hr x).q w =
      (conditional a hs (e x).1).q (e w).1 * (conditional b hu (e x).2).q (e w).2 := by
    dsimp only [conditional]
    rw [massprod,denom,div_mul_div_comm]
    by_cases h : S (e x).1 (e w).1 <;> by_cases h' : U (e x).2 (e w).2 <;>
      simp [splitR,h,h']
  apply extLaw
  intro y
  let l := fun i => if f i = y.1 then (conditional a hs (e x).1).q i else 0
  let k := fun j => if g j = y.2 then (conditional b hu (e x).2).q j else 0
  dsimp only [imageLaw,tensor]
  calc
    _ = ∑ w : M × N, l w.1 * k w.2 := by
      refine Fintype.sum_equiv e _ _ fun w => ?_
      rw [term]
      by_cases h : f (e w).1 = y.1 <;> by_cases h' : g (e w).2 = y.2 <;>
        simp [l,k,Prod.ext_iff,h,h']
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,← Finset.sum_mul]; rfl

end Join

theorem free_tensor (d : Dist T) (e : Dist Z) (hd : Free p X r d) (he : Free p Y r e) :
    Free p (pair X Y) r (tensor d e) := by
  cases hd with
  | @freeze I fi di D fd a s f hf F cf x =>
    cases he with
    | @freeze J fj dj E fe b t g hg G cg y =>
      let K : I ⊕ J → Type := Sum.elim D E
      letI fk : ∀ k, Fintype (K k) := Sum.rec fd fe
      let q : ∀ k, Law (K k) := Sum.rec a b
      let u : I ⊕ J → Finset V := Sum.elim s t
      let φ : (∀ k, K k) ≃ (∀ i, D i) × (∀ j, E j) := Equiv.sumPiEquivProdPi K
      have hq (w : ∀ k, K k) : (seeds q).q w =
          (seeds a).q (φ w).1 * (seeds b).q (φ w).2 := by
        dsimp only [seeds]
        exact Fintype.prod_sum_type (fun k => (q k).q (w k))
      have hr (w v : ∀ k, K k) : same (F.disjSum G) w v ↔
          same F (φ w).1 (φ v).1 ∧ same G (φ w).2 (φ v).2 := by
        constructor
        · exact fun h => ⟨fun i hi => h (.inl i) (Finset.inl_mem_disjSum.mpr hi),
             fun j hj => h (.inr j) (Finset.inr_mem_disjSum.mpr hj)⟩
        · rintro ⟨h,k⟩ (i|j) hv
          · exact h i (Finset.inl_mem_disjSum.mp hv)
          · exact k j (Finset.inr_mem_disjSum.mp hv)
      have eq := join_cond φ (seeds q) (seeds a) (seeds b) hq
        (sameEquiv (F.disjSum G)) (sameEquiv F) (sameEquiv G) hr (φ.symm (x,y)) f g
      rw [Equiv.apply_symm_apply] at eq
      rw [← eq]
      refine .freeze q u _ ?_ _ ?_ _
      · intro i w v hw
        exact Prod.ext (hf i _ _ (fun j hj => hw (.inl j) hj))
          (hg i _ _ (fun j hj => hw (.inr j) hj))
      · rintro (i|j) h
        · exact Finset.inl_mem_disjSum.mpr (cf (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩))
        · exact Finset.inr_mem_disjSum.mpr (cg (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩))

def pointMix (d : Dist T) : Mix d (Free p X r) where
  I := T
  w := d
  part t := imageLaw (conditional (seeds (fun _ : Unit =>
    (show Law Unit from ⟨fun _ => 1,fun _ => one_pos,by simp⟩)))
      (sameEquiv Finset.univ) (fun _ => ())) (fun _ => t)
  free t := .freeze _ (fun _ => ∅) _ (by intro _ _ _ _; rfl) _ (Finset.subset_univ _) _
  avg t := by
    have k (q : Dist (Unit → Unit)) (u : T) :
        (imageLaw q (fun _ => u)).q t = if u = t then 1 else 0 := by
      by_cases h : u = t
      · simpa [imageLaw,h] using q.total
      · simp [imageLaw,h]
    simp_rw [k]
    simp [mul_ite]

theorem W_tensor (d : Dist T) (e : Dist Z) :
    Roof.W (tensor d e) (Free p (pair X Y) r) = Roof.W d (Free p X r) + Roof.W e (Free p Y r) :=
  additive (pointMix p X r d) (pointMix p Y r e)
    (free_tensor p X Y r) (free_fst p X Y r) (free_snd p X Y r)

#print axioms free_tensor
#print axioms free_fst
#print axioms free_snd
#print axioms W_tensor
end GeoEntropy.Roof
