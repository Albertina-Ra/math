import EntropyLaws

/-! Same entropy on every marginal, different optimal spatial cost. -/
noncomputable section
namespace GeoEntropy.Triangle

abbrev Site := Fin 3
abbrev Ω := Site → Bool
abbrev Table := Ω → Site → Bool × Bool

def a : Finset Site := {0,1}
def b : Finset Site := {1,2}
def c : Finset Site := {2,0}
def edges : Site → Finset Site := ![a,b,c]
def fan : Site → Finset Site := ![Finset.univ,a,b]

def triangle : Table := fun x => ![(x 0,x 2),(x 0,x 1),(x 1,x 2)]
def shared : Table := fun x => ![(x 0,x 1),(x 0,x 1 ^^ x 2),(x 0,x 2)]

def fair : GeoMI.Law Bool where
  q _ := 1/2
  pos _ := by norm_num
  total := by simp

def source := fun _ : Site => fair
def law := seeds source
def marginal (Y : Table) := GeoMI.marg law (fun i x y => Y x i = Y y i)

def size (Y : Table) (S : Finset Site) (x : Ω) :=
  (Finset.univ.filter fun y => ∀ i ∈ S, Y x i = Y y i).card

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem counts : ∀ S x, size triangle S x = size shared S x := by decide

theorem same_marginals : marginal triangle = marginal shared := by
  have h (Y : Table) (S : Finset Site) (x : Ω) :
      GeoMI.mass law (fun z w => ∀ i ∈ S, Y z i = Y w i) x =
        size Y S x * (1 / 8 : ℝ) := by
    have hu (z : Ω) : law.q z = 1/8 := by
      norm_num [law,seeds,source,fair,Site]
    unfold GeoMI.mass
    simp_rw [hu]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  funext S
  unfold marginal GeoMI.marg GeoMI.entropy
  simp_rw [h,counts]

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
theorem local_edges : Local triangle edges id := by unfold Local; decide
theorem local_fan : Local shared fan id := by unfold Local; decide

def diff (Y : Table) (x y : Ω) := Finset.univ.filter fun i => Y x i ≠ Y y i

theorem necessary_edges : ∀ (x y : Ω) (e : Site), x e ≠ y e →
    edges e ⊆ diff triangle x y := by decide

theorem necessary_fan : ∀ (x y : Ω) (e : Site), x e ≠ y e →
    fan e ⊆ diff shared x y ∨ (e ≠ 0 ∧ c ⊆ diff shared x y) := by decide

theorem inj_edges : Function.Injective triangle := by
  intro x y he
  have h := congrFun he 0
  have k := congrFun he 1
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd k
  · exact congrArg Prod.snd h

theorem inj_fan : Function.Injective shared := by
  intro x y he
  have h := congrFun he 0
  have k := congrFun he 2
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.snd k

theorem one_bit (e : Site) : bits source e = 1 := by
  have hm (x : Ω) : GeoMI.mass law (fun u v => u e = v e) x = (↑(2:ℕ) : ℝ)⁻¹ := by
    have he : same {e} = (fun u v : Ω => u e = v e) := by
      funext u v
      simp [same]
    simpa [he,law,source,fair] using seed_mass source {e} x
  have h := GeoMI.uniform_entropy law _ _ hm
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simpa [bits,law,h2] using h

variable (p : Price Site)
theorem optimum_edges :
    score p triangle law = 3 + p.len a + p.len b + p.len c := by
  have keep (t : ℝ) (x y : Ω) (h : Step p triangle t x y) :
      same (high p edges t) x y := by
    obtain ⟨S,hs,hout⟩ := h
    have sub : diff triangle x y ⊆ S := by
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hout i hn)
    intro e he
    by_contra hne
    exact (not_lt.mpr (Finset.mem_filter.mp he).2)
      (lt_of_le_of_lt (p.mono ((necessary_edges x y e hne).trans sub)) hs)
  rw [law,tight p source edges triangle local_edges inj_edges keep,invoice]
  simp [one_bit,Site,Fin.sum_univ_succ,edges]
  ring

theorem optimum_fan (ha : p.len a ≤ p.len c) (hb : p.len b ≤ p.len c) :
    score p shared law = 3 + p.len a + p.len b + p.len Finset.univ := by
  have keep (t : ℝ) (x y : Ω) (h : Step p shared t x y) :
      same (high p fan t) x y := by
    obtain ⟨S,hs,hout⟩ := h
    have sub : diff shared x y ⊆ S := by
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hout i hn)
    intro e he
    by_contra hne
    apply (not_lt.mpr (Finset.mem_filter.mp he).2)
    apply lt_of_le_of_lt _ hs
    rcases necessary_fan x y e hne with h | ⟨ne,h⟩
    · exact p.mono (h.trans sub)
    · apply le_trans _ (p.mono (h.trans sub))
      fin_cases e
      · exact (ne rfl).elim
      · exact ha
      · exact hb
  rw [law,tight p source fan shared local_fan inj_fan keep,invoice]
  simp [one_bit,Site,Fin.sum_univ_succ,fan]
  ring

theorem planar_gap (pos : GeoMI.Place Site)
    (ha : GeoMI.edge pos 0 1 ≤ GeoMI.edge pos 2 0)
    (hb : GeoMI.edge pos 1 2 ≤ GeoMI.edge pos 2 0) (s : ℝ) (hs : 0 ≤ s) :
    score (planar pos s hs) shared law - score (planar pos s hs) triangle law =
      s * (GeoMI.edge pos 0 1 + GeoMI.edge pos 1 2 - GeoMI.edge pos 2 0) / 2 := by
  let P := planar pos s hs
  have two (i j : Site) : P.len {i,j} = s * GeoMI.edge pos i j := by
    change s * GeoMI.L pos {i,j} = _
    unfold GeoMI.L
    simp_rw [GeoMI.pair_width]
    rw [GeoMI.edge_integral]
    ring
  have ea : P.len a = s * GeoMI.edge pos 0 1 := two 0 1
  have eb : P.len b = s * GeoMI.edge pos 1 2 := two 1 2
  have ec : P.len c = s * GeoMI.edge pos 2 0 := two 2 0
  have full : P.len Finset.univ =
      s * ((GeoMI.edge pos 0 1 + GeoMI.edge pos 1 2 + GeoMI.edge pos 2 0) / 2) := by
    rw [show (Finset.univ : Finset Site) = {0,1,2} by decide]
    exact congrArg (s * ·) (GeoMI.triangle pos 0 1 2)
  rw [optimum_fan P (by rw [ea,ec]; exact mul_le_mul_of_nonneg_left ha hs)
    (by rw [eb,ec]; exact mul_le_mul_of_nonneg_left hb hs),optimum_edges P,full,ec]
  ring

#print axioms same_marginals
#print axioms planar_gap
end GeoEntropy.Triangle
