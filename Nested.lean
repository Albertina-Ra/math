import FreeClosure

/-! Dynamic program for a chain of auxiliary variables. Read the list
coarsest first. Each node of the next layer refines one current node. -/
noncomputable section
namespace GeoEntropy.Nested
open Roof

structure Stage where
  threshold : ℝ
  weight : ℝ
  nonneg : 0 ≤ weight

def width : List Stage → ℝ
  | [] => 0
  | t :: l => t.weight + width l

variable {T Z V A B : Type} [Fintype T] [Fintype Z]
    (p : Price V) (X : T → V → A) (Y : Z → V → B)

def meanAt {d : Roof.Dist T} {F : Roof.Dist T → Prop} (g : Roof.Dist T → ℝ)
    (m : Mix d F) := ∑ i, m.w.q i * g (m.part i)

def vals (d : Roof.Dist T) (t : Stage) (g : Roof.Dist T → ℝ) : Set ℝ :=
  {v | ∃ m : Mix d (Free p X t.threshold), v = meanAt g m}

theorem nonempty (d : Roof.Dist T) (t : Stage) (g : Roof.Dist T → ℝ) :
    (vals p X d t g).Nonempty := ⟨_,pointMix p X t.threshold d,rfl⟩

def reward : List Stage → Roof.Dist T → ℝ
  | [], _ => 0
  | t :: l, d => sSup (vals p X d t (fun b => t.weight * H b + reward l b))

def price (l : List Stage) (d : Roof.Dist T) := (1 + width l) * H d - reward p X l d

theorem cap (l : List Stage) (d : Roof.Dist T) :
    reward p X l d ≤ width l * ((Fintype.card T : ℝ) / Real.log 2) := by
  induction l generalizing d with
  | nil => simp [reward,width]
  | cons t l ih =>
    rw [reward]
    apply csSup_le (nonempty p X d t _)
    rintro _ ⟨m,rfl⟩
    refine le_trans (b := ∑ i, m.w.q i * (width (t::l) *
      ((Fintype.card T : ℝ) / Real.log 2))) ?_ ?_
    · unfold meanAt
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (m.w.nn _)
      rw [width,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (entropy_bound _) t.nonneg) (ih _)
    · rw [← Finset.sum_mul,m.w.total,one_mul]

theorem choose {d : Roof.Dist T} (t : Stage) (l : List Stage)
    (m : Mix d (Free p X t.threshold)) :
    meanAt (fun b => t.weight * H b + reward p X l b) m ≤ reward p X (t::l) d := by
  rw [reward]
  refine le_csSup ?_ ⟨m,rfl⟩
  refine ⟨width (t::l) * ((Fintype.card T : ℝ) / Real.log 2),?_⟩
  rintro _ ⟨k,rfl⟩
  have a := cap p X l
  calc
    _ ≤ ∑ i, k.w.q i * (width (t::l) * ((Fintype.card T : ℝ) / Real.log 2)) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (k.w.nn _)
      rw [width,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (entropy_bound _) t.nonneg) (a _)
    _ = _ := by rw [← Finset.sum_mul,k.w.total,one_mul]

def projectL {d : Roof.Dist (T × Z)} {t : ℝ} (m : Mix d (Free p (pair X Y) t)) :
    Mix (fst d) (Free p X t) where
  I := m.I
  w := m.w
  part i := fst (m.part i)
  free i := free_fst p X Y t _ (m.free i)
  avg x := by
    dsimp [fst]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [m.avg]

def projectR {d : Roof.Dist (T × Z)} {t : ℝ} (m : Mix d (Free p (pair X Y) t)) :
    Mix (snd d) (Free p Y t) where
  I := m.I
  w := m.w
  part i := snd (m.part i)
  free i := free_snd p X Y t _ (m.free i)
  avg x := by
    dsimp [snd]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [m.avg]

theorem project_bound (l : List Stage) (d : Roof.Dist (T × Z)) :
    reward p (pair X Y) l d ≤ reward p X l (fst d) + reward p Y l (snd d) := by
  induction l generalizing d with
  | nil => simp [reward]
  | cons t l ih =>
    rw [reward]
    apply csSup_le (nonempty p (pair X Y) d t _)
    rintro _ ⟨m,rfl⟩
    apply le_trans _ (add_le_add (choose p X t l (projectL p X Y m))
      (choose p Y t l (projectR p X Y m)))
    unfold meanAt
    dsimp only [projectL,projectR]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (m.w.nn i)
    have a := mul_le_mul_of_nonneg_left (entropy_joint (m.part i)) t.nonneg
    linarith [ih (m.part i)]

theorem product_lower (l : List Stage) (d : Roof.Dist T) (e : Roof.Dist Z) :
    reward p X l d + reward p Y l e ≤ reward p (pair X Y) l (tensor d e) := by
  induction l generalizing d e with
  | nil => simp [reward]
  | cons t l ih =>
    apply le_sub_iff_add_le.mp
    rw [reward]
    apply csSup_le (nonempty p X d t _)
    rintro _ ⟨m,rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    apply le_sub_iff_add_le.mp
    conv_lhs => rw [reward]
    apply csSup_le (nonempty p Y e t _)
    rintro _ ⟨n,rfl⟩
    rw [le_sub_iff_add_le,add_comm]
    apply le_trans _ (choose p (pair X Y) t l (productMix (free_tensor p X Y _) m n))
    let f := fun i => t.weight * H (m.part i) + reward p X l (m.part i)
    let g := fun j => t.weight * H (n.part j) + reward p Y l (n.part j)
    unfold meanAt
    dsimp only [productMix]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, ∑ j, (m.w.q i * n.w.q j) * (f i + g j) := by
        have eq (i : m.I) (j : n.I) : m.w.q i * n.w.q j * (f i + g j) =
            m.w.q i * f i * n.w.q j + m.w.q i * (n.w.q j * g j) := by ring
        simp_rw [eq,Finset.sum_add_distrib]
        simp only [← Finset.mul_sum,← Finset.sum_mul,n.w.total,m.w.total,mul_one,one_mul]
        rfl
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (m.w.nn i) (n.w.nn j))
        dsimp only [f,g]
        rw [entropy_product]
        linarith [ih (m.part i) (n.part j)]

theorem additive (l : List Stage) (d : Roof.Dist T) (e : Roof.Dist Z) :
    price p (pair X Y) l (tensor d e) = price p X l d + price p Y l e := by
  have fl : fst (tensor d e) = d := by
    apply extLaw
    intro x
    simp [fst,tensor,← Finset.mul_sum,e.total]
  have fr : snd (tensor d e) = e := by
    apply extLaw
    intro x
    simp [snd,tensor,← Finset.sum_mul,d.total]
  have b := project_bound p X Y l (tensor d e)
  rw [fl,fr] at b
  have eq := le_antisymm b (product_lower p X Y l d e)
  unfold price
  rw [eq,entropy_product]
  ring

#print axioms choose
#print axioms project_bound
#print axioms product_lower
#print axioms additive
end GeoEntropy.Nested
