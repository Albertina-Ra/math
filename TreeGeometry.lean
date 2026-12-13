import Nested

/-! The only finite obstruction to the overlapping-union law is a set
with two distinct vertices whose removals both lower its price. -/
noncomputable section
namespace GeoEntropy.Tree
variable {V : Type} [DecidableEq V] (p : Price V)

def Overlap : Prop := ∀ s t : Finset V, ∀ i ∈ s, i ∈ t →
  p.len (s ∪ t) ≤ max (p.len s) (p.len t)

def Ultra : Prop := ∀ i j k : V, p.len {i,k} ≤ max (p.len {i,j}) (p.len {j,k})

def Diameter : Prop := ∀ s : Finset V, ∀ r : ℝ, 0 ≤ r →
  (∀ i ∈ s, ∀ j ∈ s, p.len {i,j} ≤ r) → p.len s ≤ r

structure Fork (s : Finset V) (i j : V) : Prop where
  left : i ∈ s
  right : j ∈ s
  ne : i ≠ j
  anchor : ∃ k ∈ s, k ≠ i ∧ k ≠ j
  dropL : p.len (s.erase i) < p.len s
  dropR : p.len (s.erase j) < p.len s

theorem pair_subset {s : Finset V} {i j : V} (hi : i ∈ s) (hj : j ∈ s) :
    ({i,j} : Finset V) ⊆ s := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption

theorem geometry : Overlap p ↔ Ultra p ∧ Diameter p := by
  constructor
  · intro h
    constructor
    · intro i j k
      exact (p.mono (pair_subset (s := ({i,j} ∪ {j,k})) (by simp) (by simp))).trans
        (h {i,j} {j,k} j (by simp) (by simp))
    · intro s
      induction s using Finset.induction_on with
      | empty => intro r hr _; rwa [p.empty]
      | @insert i s hi ih =>
        intro r hr hu
        have hs : p.len s ≤ r := ih r hr (fun j hj k hk =>
          hu j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        rcases s.eq_empty_or_nonempty with hz|⟨j,hj⟩
        · subst s
          simpa using hu i (by simp) i (by simp)
        have hun : ({i,j} : Finset V) ∪ s = insert i s := by
          ext v
          simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | hv)
            · exact Or.inl rfl
            · exact Or.inr hj
            exact Or.inr hv
          · exact fun h => h.elim (fun e => Or.inl (Or.inl e)) Or.inr
        rw [← hun]
        exact (h {i,j} s j (by simp) hj).trans (max_le
          (hu i (by simp) j (Finset.mem_insert_of_mem hj)) hs)
  · rintro ⟨u,d⟩ s t k hk ht
    apply d _ _ ((nonneg p s).trans (le_max_left _ _))
    intro i hi j hj
    apply (u i k j).trans
    apply max_le
    · rcases Finset.mem_union.mp hi with h | h
      · exact (p.mono (pair_subset h hk)).trans (le_max_left _ _)
      · exact (p.mono (pair_subset h ht)).trans (le_max_right _ _)
    · rcases Finset.mem_union.mp hj with h | h
      · exact (p.mono (pair_subset hk h)).trans (le_max_left _ _)
      · exact (p.mono (pair_subset ht h)).trans (le_max_right _ _)

theorem obstruction : ¬ Overlap p ↔ ∃ s i j, Fork p s i j := by
  constructor
  · intro bad
    unfold Overlap at bad
    push_neg at bad
    obtain ⟨s,t,k,hs,ht,h⟩ := bad
    classical
    let r := max (p.len s) (p.len t)
    let F := (s ∪ t).powerset.filter (fun u => k ∈ u ∧ r < p.len u)
    have mem : s ∪ t ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),Finset.mem_union_left _ hs,h⟩
    obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image F Finset.card ⟨_,mem⟩
    obtain ⟨sub,hk,hl⟩ := Finset.mem_filter.mp hu
    have le := Finset.mem_powerset.mp sub
    have di : ¬ u ⊆ t := fun a => not_le.mpr hl ((p.mono a).trans (le_max_right _ _))
    have dj : ¬ u ⊆ s := fun a => not_le.mpr hl ((p.mono a).trans (le_max_left _ _))
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp di
    obtain ⟨j,hj,hnj⟩ := Finset.not_subset.mp dj
    have ki : k ≠ i := by rintro rfl; exact hni ht
    have kj : k ≠ j := by rintro rfl; exact hnj hs
    have ij : i ≠ j := by
      rintro rfl
      exact (Finset.mem_union.mp (le hi)).elim hnj hni
    have drop (v : V) (hv : v ∈ u) (ne : k ≠ v) : p.len (u.erase v) < p.len u := by
      suffices p.len (u.erase v) ≤ r from this.trans_lt hl
      apply le_of_not_gt
      intro a
      have inside : u.erase v ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans le),
          Finset.mem_erase.mpr ⟨ne,hk⟩,a⟩
      exact not_le.mpr (Finset.card_erase_lt_of_mem hv) (hmin _ inside)
    exact ⟨u,i,j,hi,hj,ij,⟨k,hk,ki,kj⟩,drop i hi ki,drop j hj kj⟩
  · rintro ⟨s,i,j,f⟩ h
    obtain ⟨k,hk,ki,kj⟩ := f.anchor
    have cover : s ⊆ s.erase i ∪ s.erase j := by
      intro v hv
      by_cases e : v = i
      · subst v
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨f.ne,hv⟩)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hv⟩)
    exact not_le.mpr (max_lt f.dropL f.dropR) ((p.mono cover).trans
      (h _ _ k (Finset.mem_erase.mpr ⟨ki,hk⟩) (Finset.mem_erase.mpr ⟨kj,hk⟩)))

#print axioms geometry
#print axioms obstruction
end GeoEntropy.Tree
