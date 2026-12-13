import LinearCost
import Triangle
import Bridge

/-! Operational exactness of the integrated Wyner-type price on uniform
    linear laws. An equal-marginal example with a Euclidean gap. -/

noncomputable section
namespace GeoEntropy
open Roof

variable {V : Type} [Fintype V] (p : Price V)

theorem precise {E A : Type} [Fintype E] [DecidableEq E]
    {D : E → Type} [∀ e, Fintype (D e)] (q : ∀ e, GeoMI.Law (D e))
    (S : E → Finset V) (Y : (∀ e, D e) → V → A) (hl : Local Y S id)
    (he : score p Y (seeds q) = invoice p q S) :
    geometric p Y (seeds q) = score p Y (seeds q) := by
  have h := integrated p Y q S hl (Q := seeds q) (fun _ => rfl)
  exact le_antisymm (h.2.trans_eq he.symm) h.1

section Linear
open Code
variable {I F A : Type} [Fintype I] [DecidableEq I] [Field F] [Fintype F]
    [AddCommGroup A] [Module F A] [DecidableEq A]

theorem linear_optimal (G : Encoder I F V A) (hi : Function.Injective G)
    (hm : minimal p G) :
    geometric p G (seeds (coins I F)) = invoice p (coins I F) (columns G) ∧
    geometric p G (seeds (coins I F)) =
      ((Fintype.card I : ℝ) + weight p G) * (Real.log (Fintype.card F) / Real.log 2) := by
  have h := optimum p G hi hm
  rw [precise p (coins I F) (columns G) G (encode_local G) h.1]
  exact ⟨h.1,h.1.trans h.2⟩
end Linear

namespace Triangle

theorem separation (pos : GeoMI.Place Site)
    (ha : GeoMI.edge pos 0 1 ≤ GeoMI.edge pos 2 0)
    (hb : GeoMI.edge pos 1 2 ≤ GeoMI.edge pos 2 0) (s : ℝ) (hs : 0 ≤ s) :
    marginal triangle = marginal shared ∧
    geometric (planar pos s hs) shared law - geometric (planar pos s hs) triangle law =
      s * (GeoMI.edge pos 0 1 + GeoMI.edge pos 1 2 - GeoMI.edge pos 2 0) / 2 := by
  let P := planar pos s hs
  have two (i j : Site) : P.len {i,j} = s * GeoMI.edge pos i j := by
    change s * GeoMI.L pos {i,j} = _
    unfold GeoMI.L
    simp_rw [GeoMI.pair_width]
    rw [GeoMI.edge_integral]
    ring
  have pa : P.len a ≤ P.len c := by
    rw [a,c,two,two]
    exact mul_le_mul_of_nonneg_left ha hs
  have pb : P.len b ≤ P.len c := by
    rw [b,c,two,two]
    exact mul_le_mul_of_nonneg_left hb hs
  have he : score P triangle law = invoice P source edges := by
    rw [optimum_edges,invoice]
    simp [one_bit,Site,Fin.sum_univ_succ,edges]
    ring
  have hf : score P shared law = invoice P source fan := by
    rw [optimum_fan P pa pb,invoice]
    simp [one_bit,Site,Fin.sum_univ_succ,fan]
    ring
  refine ⟨same_marginals,?_⟩
  rw [law,precise P source edges triangle local_edges he,
    precise P source fan shared local_fan hf]
  exact planar_gap pos ha hb s hs
end Triangle

#print axioms processing
#print axioms collapsed
#print axioms splice
#print axioms lower
#print axioms Code.choose_minimum
#print axioms Code.exchange
#print axioms Code.against_any
#print axioms Roof.additive
#print axioms Roof.certificate
#print axioms Roof.sandwich
#print axioms Roof.integrated
#print axioms linear_optimal
#print axioms Triangle.separation
end GeoEntropy
