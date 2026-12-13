import Entropy

/-! A minimum weight generator matrix attains the information bound.
    No linearity or fixed alphabet is assumed for competing simulators. -/
noncomputable section
namespace GeoEntropy
namespace Code

variable {I F V A : Type} [Fintype I] [DecidableEq I] [Field F] [Fintype F]
    [Fintype V] [AddCommGroup A] [Module F A] [DecidableEq A]

abbrev Encoder (I F V A : Type) [Field F] [AddCommGroup A] [Module F A] :=
  (I → F) →ₗ[F] (V → A)

variable (p : Price V) (G : Encoder I F V A)

def supp (a : V → A) := Finset.univ.filter fun i => a i ≠ 0
def columns (e : I) := supp (G (Pi.single e 1))
def weight := ∑ e, p.len (columns G e)

def minimal : Prop :=
  ∀ B : Encoder I F V A, Function.Injective B → LinearMap.range B = LinearMap.range G →
    weight p G ≤ weight p B

/- Column replacement in the coefficient space. -/
def swapIn (e : I) (v : I → F) : (I → F) →ₗ[F] (I → F) where
  toFun x := x + x e • (v - Pi.single e 1)
  map_add' x y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' a x := by simp [smul_add,smul_smul]

omit [Fintype I] [Fintype F] in
theorem swapIn_inj (e : I) (v : I → F) (hv : v e ≠ 0) :
    Function.Injective (swapIn e v) := by
  intro x y h
  have key (z : I → F) : swapIn e v z e = z e * v e := by
    simp [swapIn]
    ring
  have eq := congrFun h e
  rw [key,key] at eq
  have hxy := mul_right_cancel₀ hv eq
  change x + x e • (v - Pi.single e 1) = y + y e • (v - Pi.single e 1) at h
  rw [hxy] at h
  exact add_right_cancel h

omit [Fintype I] [Fintype F] in
theorem swapIn_unit (e j : I) (v : I → F) :
    swapIn e v (Pi.single j 1) = if j = e then v else Pi.single j 1 := by
  by_cases h : j = e
  · subst j
    simp [swapIn]
  · simp [swapIn,h, Pi.single_eq_of_ne (Ne.symm h)]

/- No cheap word can have a nonzero coefficient on a more expensive column. -/
theorem exchange (hi : Function.Injective G) (hm : minimal p G)
    (v : I → F) (e : I) (hv : v e ≠ 0) :
    p.len (columns G e) ≤ p.len (supp (G v)) := by
  let B := G.comp (swapIn e v)
  have hj := swapIn_inj e v hv
  have ran : LinearMap.range B = LinearMap.range G :=
    LinearMap.range_comp_of_range_eq_top G
      (LinearMap.range_eq_top.mpr (Finite.surjective_of_injective hj))
  have best := hm B (hi.comp hj) ran
  have old : ∑ j ∈ Finset.univ.erase e, p.len (columns B j) =
      ∑ j ∈ Finset.univ.erase e, p.len (columns G j) := by
    refine Finset.sum_congr rfl fun j hj' => ?_
    simp [columns,B,swapIn_unit,(Finset.mem_erase.mp hj').1]
  have new : columns B e = supp (G v) := by simp [B,columns,swapIn_unit]
  unfold weight at best
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
      ← Finset.sum_erase_add _ (fun j => p.len (columns B j)) (Finset.mem_univ e),
      old,new] at best
  exact le_of_add_le_add_left best

omit [Fintype F] [Fintype I] in
theorem col_zero {e : I} {i : V} (h : i ∉ columns G e) : G (Pi.single e 1) i = 0 := by
  simpa [columns,supp] using h

omit [Fintype F] in
theorem encode_local : Local G (columns G) id := by
  have decomp (x : I → F) : G x = ∑ e, x e • G (Pi.single e 1) := by
    rw [← show ∑ e, G (x e • (Pi.single e 1 : I → F)) = ∑ e, x e • G (Pi.single e 1) by
      simp only [map_smul]]
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  intro i x y h
  change G x i = G y i
  rw [decomp x,decomp y,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hi : i ∈ columns G e
  · rw [h e hi]
  · simp [col_zero G hi]

theorem frozen (hi : Function.Injective G) (hm : minimal p G)
    (t : ℝ) (x y : I → F) (h : Step p G t x y) :
    same (high p (columns G) t) x y := by
  obtain ⟨S,hS,out⟩ := h
  have sub : supp (G (x-y)) ⊆ S := by
    intro i h
    by_contra hn
    exact (Finset.mem_filter.mp h).2 (by simp [map_sub,out i hn])
  intro e he
  by_contra hne
  have hv : (x - y) e ≠ 0 := sub_ne_zero.mpr hne
  exact (not_lt.mpr (Finset.mem_filter.mp he).2)
    (lt_of_le_of_lt ((exchange p G hi hm _ e hv).trans (p.mono sub)) hS)

def uniform (F : Type) [Field F] [Fintype F] : GeoMI.Law F where
  q _ := (Fintype.card F : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have h : (Fintype.card F : ℝ) ≠ 0 := by positivity
    simp [h]

abbrev coins (I F : Type) [Field F] [Fintype F] := fun _ : I => uniform F

theorem symbol (e : I) : bits (coins I F) e = Real.log (Fintype.card F) / Real.log 2 := by
  apply GeoMI.uniform_entropy
  intro x
  have one : same {e} = (fun a b : I → F => a e = b e) := by
    funext a b
    simp [same]
  simpa [one,coins,uniform] using seed_mass (coins I F) {e} x

/- Equality with both the explicit invoice and the intrinsic integral. -/
theorem optimum (hi : Function.Injective G) (hm : minimal p G) :
    score p G (seeds (coins I F)) = invoice p (coins I F) (columns G) ∧
    invoice p (coins I F) (columns G) =
      ((Fintype.card I : ℝ) + weight p G) * (Real.log (Fintype.card F) / Real.log 2) := by
  refine ⟨tight p (coins I F) (columns G) G (encode_local G) hi (frozen p G hi hm),?_⟩
  simp_rw [invoice,symbol]
  rw [← Finset.sum_mul,Finset.sum_add_distrib]
  simp [weight]

theorem against_any {E : Type} [Fintype E] [DecidableEq E]
    {D : E → Type} [∀ e, Fintype (D e)]
    (hi : Function.Injective G) (hm : minimal p G)
    (q : ∀ e, GeoMI.Law (D e)) (S : E → Finset V) (f : (∀ e, D e) → (I → F))
    (hl : Local G S f) (hf : Pushes (seeds q) (seeds (coins I F)) f) :
    ((Fintype.card I : ℝ) + weight p G) * (Real.log (Fintype.card F) / Real.log 2)
      ≤ invoice p q S := by
  have h := optimum p G hi hm
  rw [← h.2, ← h.1]
  exact lower p G q S hl hf

theorem choose_minimum [Finite A] (hi : Function.Injective G) :
    ∃ B : Encoder I F V A, Function.Injective B ∧ LinearMap.range B = LinearMap.range G ∧
      minimal p B := by
  let candidates := {B : Encoder I F V A | Function.Injective B ∧
    LinearMap.range B = LinearMap.range G}
  haveI : Finite (Encoder I F V A) := Finite.of_injective
    (fun B : Encoder I F V A => (B : (I → F) → V → A)) (by
      intro B C h
      exact LinearMap.ext (congrFun h))
  obtain ⟨B,hB,best⟩ := Set.exists_min_image candidates (weight p)
    (Set.toFinite _) ⟨G,hi,rfl⟩
  exact ⟨B,hB.1,hB.2,fun C hC hr => best C ⟨hC,hr.trans hB.2⟩⟩

end Code
end GeoEntropy
