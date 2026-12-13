import GeoMI

/-!
Single-site masking for planar cut information.
All statements about recovery use all placements, not one fixed placement.
-/
noncomputable section
namespace GeoMI.Masked
variable {V : Type} [Fintype V] [DecidableEq V]

def hide (H : Profile V) (i : V) (A : Finset V) := H (A.erase i)
def tc (H : Profile V) (A : Finset V) := (∑ j ∈ A, H {j}) - H A

def SameData (D : Finset V) (H K : Profile V) : Prop :=
  (∀ p, G H p = G K p) ∧ ∀ i ∈ D, ∀ p, G (hide H i) p = G (hide K i) p

omit [Fintype V] in
theorem hide_zero {H : Profile V} (h : H ∅ = 0) (i : V) : hide H i ∅ = 0 := by
  simp [hide,h]

theorem tc_split (H : Profile V) (A : Finset V) :
    tc H Finset.univ = tc H A + tc H Aᶜ + cut H A := by
  unfold tc cut
  rw [← Finset.sum_add_sum_compl A (fun j => H {j})]
  ring

omit [Fintype V] in
theorem tc_hide {H : Profile V} (h : H ∅ = 0) (i : V) (A : Finset V) :
    tc (hide H i) A = tc H (A.erase i) := by
  unfold tc hide
  have e : ∑ j ∈ A.erase i, H {j} = ∑ j ∈ A, H (({j} : Finset V).erase i) := by
    rw [← Finset.sum_subset (Finset.erase_subset i A) (f := fun j => H (({j} : Finset V).erase i))
        (by
          intro j hj hb
          have a : j = i := by
            by_contra hne
            exact hb (Finset.mem_erase.mpr ⟨hne,hj⟩)
          simp [a,h])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_erase.mp hj).1
    rw [Finset.erase_eq_of_not_mem (by simpa using Ne.symm hj' : i ∉ ({j} : Finset V))]
  rw [e]

theorem recover_step (H : Profile V) (A : Finset V) (i : V) (hi : i ∈ A) :
    tc H A - tc H (A.erase i) = cut H {i} - cut H A + cut (hide H i) A := by
  have e : ({i} : Finset V)ᶜ = Finset.univ.erase i := by ext; simp
  have m : i ∉ Aᶜ := by simp [hi]
  unfold tc cut hide
  rw [e, Finset.erase_eq_of_not_mem m, ← Finset.sum_erase_add A (fun j => H {j}) hi]
  ring

theorem easy_direction {H K : Profile V} (h : H ∅ = 0) (k : K ∅ = 0)
    (eq : ∀ A, tc H A = tc K A) : ∀ p, G H p = G K p := by
  apply (distinguish h k).mpr
  intro A
  have b := tc_split H A
  simp_rw [eq] at b
  linarith [tc_split K A]

/-- If at most two sites are never masked, the data determine the entire
    total-correlation profile, with no assumptions other than normalization. -/
theorem complete {D : Finset V} {H K : Profile V} (h : H ∅ = 0) (k : K ∅ = 0)
    (a b : V) (tested : ∀ i : V, i ≠ a → i ≠ b → i ∈ D) :
    SameData D H K ↔ ∀ A, tc H A = tc K A := by
  constructor
  · intro he
    have c := (distinguish h k).mp he.1
    have d (i : V) (hi : i ∈ D) :=
      (distinguish (hide_zero h i) (hide_zero k i)).mp (he.2 i hi)
    have aux (A : Finset V) (hb : b ∉ A) : tc H A = tc K A := by
      induction A using Finset.strongInductionOn with
      | _ A ih =>
        by_cases ex : ∃ i ∈ A, i ≠ a
        · obtain ⟨i,hi,hn⟩ := ex
          have hiD := tested i hn (fun e => hb (e ▸ hi))
          have prev := ih (A.erase i) (Finset.erase_ssubset hi)
            (fun q => hb (Finset.mem_of_mem_erase q))
          linarith [recover_step H A i hi, recover_step K A i hi, c {i}, c A, d i hiD A]
        · by_cases em : A = ∅
          · simp [em,tc,h,k]
          · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr em
            have onlyA (j : V) (hj : j ∈ A) : j = a :=
              by by_contra hn; exact ex ⟨j,hj,hn⟩
            have e : A = {a} := by
              ext j
              rw [Finset.mem_singleton]
              exact ⟨onlyA j,fun hj => (show i = j from (onlyA i hi).trans hj.symm) ▸ hi⟩
            simp [e,tc]
    have whole : tc H Finset.univ = tc K Finset.univ := by
      rw [tc_split H {b}, tc_split K {b}, c, aux ({b} : Finset V)ᶜ (by simp)]
      simp [tc]
    intro A
    by_cases ha : b ∈ A
    · have u := aux Aᶜ (by simp [ha])
      linarith [tc_split H A, tc_split K A, c A]
    · exact aux A ha
  · intro eq
    refine ⟨easy_direction h k eq,fun i _ => easy_direction (hide_zero h i) (hide_zero k i) ?_⟩
    intro A
    rw [tc_hide h,tc_hide k,eq]


/- Necessity: embed the original two distributions at three unmasked sites. -/
open GeoMI.Example
def pull (f : Site → V) (A : Finset V) : Finset Site :=
  Finset.univ.filter (fun i => f i ∈ A)

def embedObs (f : Site → V) (D : Table) (i : V) (x y : Sample) : Prop :=
  ∀ j, f j = i → D j x = D j y

omit [DecidableEq V] [Fintype V] in
theorem is_observation (f : Site → V) (D : Table) (i : V) :
    Equivalence (embedObs f D i) where
  refl _ _ _ := rfl
  symm h j hj := (h j hj).symm
  trans h k j hj := (h j hj).trans (k j hj)

def padded (f : Site → V) (D : Table) := marg fair (embedObs f D)

omit [Fintype V] in
theorem pull_eq (f : Site → V) (D : Table) (A : Finset V) :
    padded f D A = marg fair (rel D) (pull f A) := by
  unfold padded marg
  congr 1
  funext x y
  apply propext
  constructor
  · intro h i hi
    exact h (f i) (Finset.mem_filter.mp hi).2 i rfl
  · intro h i hi j e
    exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hi⟩)

theorem pull_cut (f : Site → V) (D : Table) (A : Finset V) :
    cut (padded f D) A = cut (marg fair (rel D)) (pull f A) := by
  have u : pull f Finset.univ = Finset.univ := by ext; simp [pull]
  have c : pull f Aᶜ = (pull f A)ᶜ := by ext; simp [pull]
  unfold cut
  simp_rw [pull_eq,u,c]

omit [Fintype V] in
theorem inactive (f : Site → V) (D : Table) (i : V) (hi : ∀ j, f j ≠ i) :
    hide (padded f D) i = padded f D := by
  funext A
  have p : pull f (A.erase i) = pull f A := by ext j; simp [pull, hi j]
  unfold hide
  rw [pull_eq,p,pull_eq]

/-- Any three distinct never-masked sites can hide the copy/parity ambiguity.
    These witnesses are marginals of the same four-point probability law. -/
theorem obstruction {D : Finset V} (f : Site → V)
    (inj : Function.Injective f) (avoid : ∀ j, f j ∉ D) :
    SameData D (padded f copies) (padded f parity) ∧
      tc (padded f copies) Finset.univ = tc (padded f parity) Finset.univ + 1 := by
  have base : ∀ p, G (padded f copies) p = G (padded f parity) p := by
    apply (distinguish (marg_empty fair _) (marg_empty fair _)).mpr
    intro A
    change cut (padded f copies) A = cut (padded f parity) A
    rw [pull_cut, pull_cut]
    exact (distinguish (marg_empty fair _) (marg_empty fair _)).mp same_G (pull f A)
  constructor
  · refine ⟨base, ?_⟩
    intro i hi
    have a (j : Site) : f j ≠ i := fun e => avoid j (e.symm ▸ hi)
    rw [inactive f copies i a, inactive f parity i a]
    exact base
  · have singles (i : V) : padded f copies {i} = padded f parity {i} := by
      rw [pull_eq,pull_eq,copy_H,parity_H]
      by_cases h : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := h
        have e : pull f {f j} = {j} := by ext k; simp [pull,inj.eq_iff]
        simp [e]
      · have e : pull f {i} = ∅ := by ext k; simp [pull,not_exists.mp h k]
        simp [e]
    have u : pull f Finset.univ = Finset.univ := by ext; simp [pull]
    unfold tc
    simp_rw [singles]
    rw [pull_eq f copies Finset.univ, pull_eq f parity Finset.univ, u,
      different_H.1, different_H.2]
    ring

theorem one_mask :
    let p := probe ({0} : Finset Site)
    G (hide (marg fair (rel copies)) 2) p = 1 ∧
    G (hide (marg fair (rel parity)) 2) p = 0 := by
  dsimp only
  rw [read_cut (hide_zero (marg_empty _ _) _), read_cut (hide_zero (marg_empty _ _) _)]
  unfold cut hide
  simp only [copy_H, parity_H]
  norm_num [show (({0} : Finset Site)ᶜ.erase 2).card = 1 by decide,
    show ((Finset.univ : Finset Site).erase 2).card = 2 by decide,
    show (({0} : Finset Site).erase 2).card = 1 by decide]


/- A scalar with sign at a fixed three-site layout. -/
def co (H : Profile Site) : ℝ :=
  H {0} + H {1} + H {2} - H {0,1} - H {0,2} - H {1,2} + H Finset.univ

def contrast (H : Profile Site) (p : Place Site) : ℝ :=
  G (hide H 0) p + G (hide H 1) p + G (hide H 2) p - G H p

def joint (x : ℝ) : Profile Site :=
  coverage (Finset.univ : Finset Unit) (fun _ => Finset.univ) (fun _ => x)

theorem joint_value (x : ℝ) (A : Finset Site) :
    joint x A = if A = ∅ then 0 else x := by
  classical
  by_cases h : A = ∅
  · simp [h,joint,coverage,hit]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have e : ∃ j ∈ (Finset.univ : Finset Site), j ∈ A := ⟨i,Finset.mem_univ _,hi⟩
    simp only [joint,coverage,hit,if_pos e,if_neg h]
    simp

theorem co_cut {H : Profile Site} (h : H ∅ = 0) (A : Finset Site) :
    cut (hide H 0 + hide H 1 + hide H 2) A = cut (H + joint (co H)) A := by
  have allA : ∀ B : Finset Site, B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {2} ∨
      B = {0,1} ∨ B = {0,2} ∨ B = {1,2} ∨ B = Finset.univ := by decide
  have c0 : ({0} : Finset Site)ᶜ = {1,2} := by decide
  have c1 : ({1} : Finset Site)ᶜ = {0,2} := by decide
  have c2 : ({2} : Finset Site)ᶜ = {0,1} := by decide
  have c01 : ({0,1} : Finset Site)ᶜ = {2} := by decide
  have c02 : ({0,2} : Finset Site)ᶜ = {1} := by decide
  have c12 : ({1,2} : Finset Site)ᶜ = {0} := by decide
  have e0 : (Finset.univ : Finset Site).erase 0 = {1,2} := by decide
  have e1 : (Finset.univ : Finset Site).erase 1 = {0,2} := by decide
  have e2 : (Finset.univ : Finset Site).erase 2 = {0,1} := by decide
  have d01 : (0 : Site) ≠ 1 := by decide
  have d02 : (0 : Site) ≠ 2 := by decide
  have d12 : (1 : Site) ≠ 2 := by decide
  have ne : (Finset.univ : Finset Site) ≠ ∅ := by decide
  rcases allA A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [cut,hide,co,joint_value,c0,c1,c2,c01,c02,c12,e0,e1,e2,
      d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12,ne,h,
      Finset.erase_insert_of_ne] <;> ring

theorem signed_triangle {H : Profile Site} (h : H ∅ = 0) (p : Place Site) :
    contrast H p = L p Finset.univ * co H := by
  have j : joint (co H) ∅ = 0 := by simp [joint_value]
  have m : (hide H 0 + hide H 1) ∅ = 0 := by simp [hide,h]
  have n : (hide H 0 + hide H 1 + hide H 2) ∅ = 0 := by simp [hide,h]
  have r : (H + joint (co H)) ∅ = 0 := by simp [j,h]
  have e := (distinguish n r).mpr (co_cut h) p
  rw [G_add m (hide_zero h 2), G_add (hide_zero h 0) (hide_zero h 1), G_add h j] at e
  have b : G (joint (co H)) p = L p Finset.univ * co H := by
    unfold joint
    rw [shared_sources]
    simp
  unfold contrast
  linarith

theorem opposite (p : Place Site) :
    contrast (marg fair (rel copies)) p = L p Finset.univ ∧
    contrast (marg fair (rel parity)) p = - L p Finset.univ := by
  rw [signed_triangle (marg_empty _ _), signed_triangle (marg_empty _ _)]
  unfold co
  simp only [copy_H,parity_H]
  norm_num [Site, show ({0,2} : Finset Site).card = 2 by decide,
    show ({1,2} : Finset Site).card = 2 by decide,
    show ({0,1} : Finset Site).card = 2 by decide]


/-- Exact threshold for a fixed menu D of permitted one-site masks.
    Necessity already holds on genuine entropy profiles (see obstruction). -/
theorem threshold [Nonempty V] (D : Finset V) :
    (∀ H K : Profile V, H ∅ = 0 → K ∅ = 0 → SameData D H K →
       ∀ A, tc H A = tc K A) ↔ Fintype.card V - 2 ≤ D.card := by
  have card := Finset.card_compl D
  constructor
  · intro enough
    by_contra few
    have three : 2 < Dᶜ.card := by omega
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp three
    let f : Site → V := ![a,b,c]
    have inj : Function.Injective f := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [f,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
    have avoid (j : Site) : f j ∉ D := by
      fin_cases j
      · exact Finset.mem_compl.mp ha
      · exact Finset.mem_compl.mp hb
      · exact Finset.mem_compl.mp hc
    obtain ⟨same,delta⟩ := obstruction f inj avoid
    have eq := enough (padded f copies) (padded f parity)
      (marg_empty fair _) (marg_empty fair _) same Finset.univ
    linarith
  · intro size H K h k same
    have few : ¬ 2 < Dᶜ.card := by omega
    by_cases pair : ∃ a b, a ∈ Dᶜ ∧ b ∈ Dᶜ ∧ a ≠ b
    · obtain ⟨a,b,ha,hb,ab⟩ := pair
      apply (complete h k a b _).mp same
      intro i ia ib
      by_contra hi
      exact few (Finset.two_lt_card_iff.mpr
        ⟨a,b,i,ha,hb,Finset.mem_compl.mpr hi,ab,Ne.symm ia,Ne.symm ib⟩)
    · by_cases e : Dᶜ.Nonempty
      · obtain ⟨a,ha⟩ := e
        apply (complete h k a a _).mp same
        intro i ia _
        by_contra hi
        exact pair ⟨i,a,Finset.mem_compl.mpr hi,ha,ia⟩
      · obtain ⟨a⟩ := (inferInstance : Nonempty V)
        apply (complete h k a a _).mp same
        intro i _ _
        by_contra hi
        exact e ⟨i,Finset.mem_compl.mpr hi⟩

theorem recover_entropy {D : Finset V} [Nonempty V]
    (enough : Fintype.card V - 2 ≤ D.card) {H K : Profile V} (h : H ∅ = 0) (k : K ∅ = 0)
    (same : SameData D H K) (single : ∀ i, H {i} = K {i}) : H = K := by
  funext A
  have e := (threshold D).mpr enough H K h k same A
  unfold tc at e
  simp_rw [single] at e
  exact sub_right_inj.mp e

end GeoMI.Masked
#print axioms GeoMI.Masked.recover_step
#print axioms GeoMI.Masked.complete
#print axioms GeoMI.Masked.obstruction
#print axioms GeoMI.Masked.one_mask
#print axioms GeoMI.Masked.signed_triangle
#print axioms GeoMI.Masked.opposite
#print axioms GeoMI.Masked.threshold
#print axioms GeoMI.Masked.recover_entropy

