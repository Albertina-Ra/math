import Nested

/-! A scalene triangle. The nested witness is given by the coarse labels
constant, constant, C, (C,A) in that order. The cut bounds use the
different incidences of the two outside sites. -/
noncomputable section
open Real GeoEntropy GeoEntropy.Roof GeoEntropy.Nested
open scoped Classical
namespace Visibility

abbrev Site := Fin 3
abbrev T := Bool × Bool

def units (s : Finset Site) : ℕ :=
  if s = Finset.univ then 19 else if 1 ∈ s ∧ 2 ∈ s then 18
  else if 0 ∈ s ∧ 2 ∈ s then 12 else if 0 ∈ s ∧ 1 ∈ s then 8 else 0

def triangle : Price Site where
  len s := (units s : ℝ) / 4
  empty := by change (↑(0:ℕ) : ℝ)/4 = 0; norm_num
  mono s t h := div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((show ∀ s t : Finset Site, s ⊆ t → units s ≤ units t by decide) s t h)) (by norm_num)

def a : Stage := ⟨2,2,by norm_num⟩
def b : Stage := ⟨3,1,by norm_num⟩
def c : Stage := ⟨9/2,3/2,by norm_num⟩
def d : Stage := ⟨19/4,1/4,by norm_num⟩

def X (x : T) : Site → Bool := ![x.1 && x.2,x.1,x.2]
def coin : GeoMI.Law Bool := ⟨fun _ => 1/2,fun _ => by norm_num,by simp⟩
def fair := Roof.dist coin
def P := tensor fair fair
def branch (k : Bool) := imageLaw fair (fun u => (u,k))

theorem bit : H fair = 1 := by
  change H (Roof.dist coin) = 1
  rw [H,Fintype.sum_bool]
  change (1/2 * -log (1/2) + 1/2 * -log (1/2)) / log 2 = 1
  rw [log_div (by norm_num) (by norm_num), log_one]
  field_simp [(log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem branchH (k : Bool) : H (branch k) = 1 := by
  rw [H,Fintype.sum_prod_type]
  cases k <;> simp [branch,fair,Roof.dist,coin,imageLaw,one_div,log_inv]
  all_goals field_simp [(log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem freeCoin {Z A : Type} [Fintype Z] (Y : Z → Site → A)
    (f : Bool → Z) (s : Finset Site) {r : ℝ} (hr : triangle.len s < r)
    (ho : ∀ i ∉ s, ∀ u v, Y (f u) i = Y (f v) i) :
    Free triangle Y r (imageLaw fair f) := by
  let q := fun _ : Unit => coin
  let y := fun _ : Unit => false
  have eq : imageLaw (conditional (seeds q) (sameEquiv ∅) y)
      (fun x => f (x ())) = imageLaw fair f := by
    apply extLaw
    intro z
    dsimp only [imageLaw]
    apply Fintype.sum_equiv (Equiv.funUnique Unit Bool)
    intro u
    have hm : GeoMI.mass (seeds q) (same ∅) y = 1 := by rw [seed_mass]; simp
    simp only [conditional,hm,div_one]
    simp [same,seeds,q,fair,Roof.dist,Equiv.funUnique]
  rw [← eq]
  refine .freeze q (fun _ => s) _ ?_ ∅ ?_ y
  · intro i x v hh
    by_cases h : i ∈ s
    · simp [hh () h]
    · exact ho i h _ _
  · simp [high,not_le.mpr hr]

theorem branchFree (k : Bool) : Free triangle X b.threshold (branch k) := by
  apply freeCoin X _ {0,1}
  · change (↑(8:ℕ) : ℝ)/4 < 3
    norm_num
  · cases k <;> decide

theorem fineFree : Free triangle X a.threshold (branch false) := by
  apply freeCoin X _ {1}
  · change (↑(0:ℕ) : ℝ)/4 < 2
    norm_num
  · decide

def first (u : Bool) : Site → Bool := ![u,u,false]
def second (v : Bool) : Site → Bool := ![v,false,v]

theorem allFree (r : ℝ) (hr : 3 < r) : Free triangle X r P := by
  have self : imageLaw fair id = fair := by
    apply extLaw
    intro i
    cases i <;> simp [imageLaw]
  have p : Free triangle first r fair := by
    rw [← self]
    apply freeCoin first _ {0,1}
    · change (↑(8:ℕ) : ℝ)/4 < r
      norm_num
      linarith
    · decide
  have q : Free triangle second r fair := by
    rw [← self]
    apply freeCoin second _ {0,2}
    · change (↑(12:ℕ) : ℝ)/4 < r
      norm_num
      linarith
    · decide
  have hl : ∀ i x y, pair first second x i = pair first second y i → X x i = X y i := by
    decide
  have h : Free triangle (pair first second) r P := free_tensor _ _ _ _ _ _ p q
  generalize P = w at *
  cases h with
  | freeze q S f hf s cov x =>
    exact .freeze q S f (fun i x y h => hl i _ _ (hf i x y h)) s cov x

def revealC : Mix P (Free triangle X b.threshold) where
  I := Bool
  w := fair
  part := branch
  free := branchFree
  avg x := by
    rcases x with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [P,tensor,branch,imageLaw,fair,Roof.dist,coin]

theorem keep (t : Stage) (l : List Stage) (w : Roof.Dist T)
    (h : Free triangle X t.threshold w) :
    t.weight * H w + reward triangle X l w ≤ reward triangle X (t::l) w := by
  let m : Mix w (Free triangle X t.threshold) :=
    { I := Unit, w := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩,part := fun _ => w,
      free := fun _ => h,avg := by simp }
  simpa [meanAt,m] using Nested.choose triangle X t l m

theorem final_nonneg : 0 ≤ reward triangle X [a] (branch true) := by
  apply le_trans _ (Nested.choose triangle X a [] (pointMix triangle X _ (branch true)))
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg ((pointMix triangle X a.threshold (branch true)).w.nn i)
  dsimp only
  rw [reward,add_zero]
  apply mul_nonneg a.nonneg
  apply div_nonneg _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  refine Finset.sum_nonneg fun j _ => ?_
  let t := (pointMix triangle X a.threshold (branch true)).part i
  have le : t.q j ≤ 1 := t.total ▸
    Finset.single_le_sum (f := t.q) (fun k _ => t.nn k) (Finset.mem_univ j)
  exact mul_nonneg (t.nn _) (neg_nonneg.mpr (log_nonpos (t.nn _) le))

theorem nested_upper : price triangle X [d,c,b,a] P ≤ 6 := by
  have hp : H P = 2 := by rw [P,entropy_product,bit]; norm_num
  have f := keep a [] _ fineFree
  rw [branchH,reward] at f
  change 2 * 1 + 0 ≤ _ at f
  have k := Nested.choose triangle X b [a] revealC
  change (∑ i : Bool, (1/2:ℝ) * (1 * H (branch i) + reward triangle X [a] (branch i))) ≤ _ at k
  rw [Fintype.sum_bool,branchH,branchH] at k
  have hc := keep c [b,a] P (allFree _ (by change (3:ℝ) < 9/2; norm_num))
  have hd := keep d [c,b,a] P (allFree _ (by change (3:ℝ) < 19/4; norm_num))
  rw [price,hp]
  rw [hp] at hc hd
  have hw : width [d,c,b,a] = 19/4 := by norm_num [width,d,c,b,a]
  rw [hw]
  change 3/2 * 2 + _ ≤ _ at hc
  change 1/4 * 2 + _ ≤ _ at hd
  linarith only [k,f,hc,hd,final_nonneg]

/- A fractional packing of two terminal cut inequalities. -/
theorem packing {ab ac bc abc u v : ℝ}
    (hab : 0 ≤ ab) (hh : 0 ≤ abc)
    (hu : u ≤ ab + bc + abc) (hv : v ≤ ac + bc + abc) :
    3/2 * u + 3*v ≤ 2*ab + 3*ac + 9/2*bc + 19/4*abc := by
  linarith

#print axioms nested_upper
#print axioms packing
end Visibility
