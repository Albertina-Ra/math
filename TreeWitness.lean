import TreeGate
import TreeSplit

/-! A four-outcome test on the original Nested.price, for any descending
grid calibrated at the two incident edge prices. -/
noncomputable section
open GeoEntropy.Roof GeoEntropy.Nested Real
open scoped Classical
namespace GeoEntropy.Tree.Gate

variable {V : Type} [DecidableEq V] (p : Price V) (s : Finset V) (i j : V)
  (w : GeoMI.Law Bool)

def observe (z : Bits) (v : V) : Bool :=
  if v = i then z.1 else if v = j then z.2 else if v ∈ s then z.1 && z.2 else false

def branch (k : Bool) := imageLaw (asDist w) (fun u => (u,k))
def fine (z : Bits) := imageLaw (asDist w) (fun u => if z.2 then z else (u,false))

omit [DecidableEq V] in
theorem freeCoin {Z A : Type} [Fintype Z] (Y : Z → V → A) (f : Bool → Z)
    (R : Finset V) {r : ℝ} (hr : p.len R < r)
    (ho : ∀ v ∉ R, ∀ u x, Y (f u) v = Y (f x) v) :
    Free p Y r (imageLaw (asDist w) f) := by
  let q := fun _ : Unit => w
  let y := fun _ : Unit => false
  have eq : imageLaw (conditional (seeds q) (sameEquiv ∅) y)
      (fun x => f (x ())) = imageLaw (asDist w) f := by
    apply extLaw
    intro z
    dsimp only [imageLaw]
    apply Fintype.sum_equiv (Equiv.funUnique Unit Bool)
    intro u
    have hm : GeoMI.mass (seeds q) (same ∅) y = 1 := by rw [seed_mass]; simp
    simp only [conditional,hm,div_one]
    simp [same,seeds,q,asDist,Roof.dist,Equiv.funUnique]
  rw [← eq]
  refine .freeze q (fun _ => R) _ ?_ ∅ ?_ y
  · intro v x z hh
    by_cases h : v ∈ R
    · simp [hh () h]
    · exact ho v h _ _
  · simp [high,not_le.mpr hr]

variable {p s i j}
theorem allFree (f : Fork p s i j) {r : ℝ} (a : p.len (s.erase j) < r)
    (b : p.len (s.erase i) < r) : Free p (observe s i j) r (target w) := by
  let F := fun (e : V) (x : Bool) (v : V) => if v ∈ s.erase e then x else false
  have ok (e : V) (h : p.len (s.erase e) < r) : Free p (F e) r (asDist w) := by
    have he : imageLaw (asDist w) id = asDist w := by
      apply extLaw
      intro x
      cases x <;> simp [imageLaw]
    rw [← he]
    exact freeCoin p w _ _ _ h (by intro v hv; simp only [F,if_neg hv,implies_true])
  have h : Free p (pair (F j) (F i)) r (target w) :=
    free_tensor _ _ _ _ _ _ (ok j a) (ok i b)
  have localMap (v : V) (x y : Bits) (e : pair (F j) (F i) x v = pair (F j) (F i) y v) :
      observe s i j x v = observe s i j y v := by
    by_cases vi : v = i
    · subst v
      simpa [observe,pair,F,f.ne,f.left] using e
    by_cases vj : v = j
    · subst v
      simpa [observe,pair,F,vi,f.right] using e
    by_cases vs : v ∈ s
    · simp [pair,F,vi,vj,vs] at e
      rw [e]
    simp [observe,vi,vj,vs]
  generalize target w = d at *
  cases h with
  | freeze q S g hl k cov x =>
    exact .freeze q S g (fun v x y h => localMap v _ _ (hl v x y h)) k cov x

theorem branchFree (f : Fork p s i j) {r : ℝ} (a : p.len (s.erase j) < r) (k : Bool) :
    Free p (observe s i j) r (branch w k) := by
  apply freeCoin p w _ _ _ a
  intro v hv x y
  by_cases e : v = j
  · subst v
    simp [observe,Ne.symm f.ne]
  have n : v ∉ s := fun h => hv (Finset.mem_erase.mpr ⟨e,h⟩)
  have m : v ≠ i := by rintro rfl; exact n f.left
  simp [observe,m,e,n]

theorem fineFree (s : Finset V) (j : V) {r : ℝ} (h : p.len {i} < r) (z : Bits) :
    Free p (observe s i j) r (fine w z) := by
  apply freeCoin p w _ _ _ h
  intro v hv x y
  have e : v ≠ i := by simpa using hv
  cases k : z.2 <;> simp [observe,e,k]

def reveal (f : Fork p s i j) {r : ℝ} (a : p.len (s.erase j) < r) :
    Mix (target w) (Free p (observe s i j) r) where
  I := Bool
  w := asDist w
  part := branch w
  free := branchFree w f a
  avg x := by
    rcases x with ⟨u,v⟩
    cases u <;> cases v <;> simp [target,tensor,branch,imageLaw,mul_comm]

def refineLast (s : Finset V) (j : V) {r : ℝ} (h : p.len {i} < r) :
    Mix (target w) (Free p (observe s i j) r) where
  I := Bits
  w := target w
  part := fine w
  free := fineFree w s j h
  avg x := by
    have total : (asDist w).q true + (asDist w).q false = 1 := by
      simpa only [Fintype.sum_bool] using (asDist w).total
    rcases x with ⟨u,v⟩
    cases u <;> cases v <;>
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,target,tensor,fine,imageLaw] <;>
      simp [total] <;> rw [show (asDist w).q false = 1 - (asDist w).q true by linarith] <;> ring

theorem branchH (k : Bool) : H (branch w k) = H (asDist w) := by
  cases k <;> simp [H,branch,imageLaw,Fintype.sum_prod_type]

theorem positive : 0 < H (asDist w) := by
  have e : w.q true + w.q false = 1 := by simpa only [Fintype.sum_bool] using w.total
  have h := w.pos true
  have g := w.pos false
  rw [H,Fintype.sum_bool]
  dsimp only [asDist,Roof.dist]
  apply div_pos _ (log_pos (by norm_num))
  exact add_pos (mul_pos h (neg_pos.mpr (log_neg h (by linarith))))
    (mul_pos g (neg_pos.mpr (log_neg g (by linarith))))

def bonus (x : ℝ) : List Stage → ℝ
  | [] => 0
  | t::l => (if x < t.threshold then t.weight else 0) + bonus x l

def Ordered : List Stage → Prop
  | [] => True
  | t::l => 0 < t.threshold ∧ (∀ u ∈ l, u.threshold ≤ t.threshold) ∧ Ordered l

theorem noneLeft (x : ℝ) (l : List Stage) (h : ∀ t ∈ l, t.threshold ≤ x) : bonus x l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [bonus,if_neg (not_lt.mpr (h t (by simp))),zero_add]
    exact ih (fun u hu => h u (by simp [hu]))

section
variable (p : Price V) (X : Bits → V → Bool)
omit [DecidableEq V] in
theorem keep (t : Stage) (l : List Stage) (d : Prob) (h : Free p X t.threshold d) :
    t.weight * H d + reward p X l d ≤ reward p X (t::l) d := by
  let m : Mix d (Free p X t.threshold) :=
    { I := Unit, w := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩,part := fun _ => d,
      free := fun _ => h,avg := by simp }
  simpa [meanAt,m] using Nested.choose p X t l m

omit [DecidableEq V] in
theorem nn (t : Stage) (l : List Stage) (d : Prob) : 0 ≤ t.weight * H d + reward p X l d := by
  have hh (u : Prob) : 0 ≤ H u := by
    apply div_nonneg _ (log_pos (by norm_num : (1:ℝ) < 2)).le
    refine Finset.sum_nonneg fun j _ => ?_
    have le : u.q j ≤ 1 := u.total ▸
      Finset.single_le_sum (f := u.q) (fun _ _ => u.nn _) (Finset.mem_univ j)
    exact mul_nonneg (u.nn _) (neg_nonneg.mpr (log_nonpos (u.nn _) le))
  induction l generalizing t d with
  | nil => exact add_nonneg (mul_nonneg t.nonneg (hh _)) le_rfl
  | cons u l ih =>
    refine add_nonneg (mul_nonneg t.nonneg (hh _)) ?_
    apply le_trans _ (Nested.choose p X u l (pointMix p X _ d))
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((pointMix p X _ d).w.nn i) (ih _ _)

omit [DecidableEq V] in
theorem persist (d : Prob) (x : ℝ) (h : ∀ r, x < r → Free p X r d)
    (l : List Stage) (ord : Ordered l) : bonus x l * H d ≤ reward p X l d := by
  induction l with
  | nil => simp [bonus,reward]
  | cons t l ih =>
    obtain ⟨_,le,tail⟩ := ord
    rw [bonus]
    by_cases a : x < t.threshold
    · rw [if_pos a,add_mul]
      exact (add_le_add le_rfl (ih tail)).trans (keep _ _ _ _ _ (h _ a))
    rw [if_neg a,noneLeft x l (fun u hu => (le u hu).trans (not_lt.mp a)),add_zero,zero_mul]
    apply le_trans _ (Nested.choose p X t l (pointMix p X _ d))
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((pointMix p X _ d).w.nn i) (nn _ _ _ _ _)
end

theorem length_zero (l : List Stage) (ord : Ordered l) : bonus 0 l = width l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨pos,_,tail⟩ := ord
    rw [bonus,if_pos pos,width,ih tail]

theorem cheap (s : Finset V) (j : V) (hi : p.len {i} = 0) (l : List Stage) (ord : Ordered l) :
    width l * H (asDist w) ≤ reward p (observe s i j) l (branch w false) := by
  have h : ∀ r, 0 < r → Free p (observe s i j) r (branch w false) :=
    fun _ a => fineFree w s j (hi.trans_lt a) (false,false)
  simpa only [length_zero _ ord,branchH] using persist _ _ _ _ h l ord

theorem finalLayer (s : Finset V) (j : V) (hi : p.len {i} = 0) (t : Stage) (l : List Stage)
    (pos : 0 < t.threshold) (ord : Ordered l) :
    w.q false * (width (t::l) * H (asDist w)) ≤
      reward p (observe s i j) (t::l) (target w) := by
  let F := fun d => t.weight * H d + reward p (observe s i j) l d
  let m := refineLast w s j (hi.trans_lt pos)
  refine le_trans ?_ (Nested.choose p (observe s i j) t l m)
  change _ ≤ ∑ z : Bits, (target w).q z * F (fine w z)
  have est (u : Bool) : w.q u * (w.q false * (width (t::l) * H (asDist w))) ≤
      ∑ v : Bool, (target w).q (u,v) * F (fine w (u,v)) := by
    rw [Fintype.sum_bool]
    refine le_add_of_nonneg_of_le (mul_nonneg ((target w).nn _) (nn _ _ _ _ _)) ?_
    rw [← mul_assoc]
    change _ ≤ (w.q u * w.q false) * (t.weight * H (branch w false) +
      reward p (observe s i j) l (branch w false))
    rw [width,add_mul,branchH]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (cheap w s j hi l ord))
      (mul_nonneg (w.pos _).le (w.pos _).le)
  rw [Fintype.sum_prod_type]
  exact le_trans (le_of_eq (avg_const (asDist w) _).symm) (Finset.sum_le_sum fun u _ => est u)

variable {a b : ℝ}

theorem gain (f : Fork p s i j) (hi : p.len {i} = 0)
    (ea : p.len (s.erase j) = a) (eb : p.len (s.erase i) = b) (hab : a ≤ b)
    (l : List Stage) (ord : Ordered l) :
    (bonus b l + w.q true * bonus a l + w.q false * width l) * H (asDist w) ≤
      reward p (observe s i j) l (target w) := by
  have total : w.q true + w.q false = 1 := by simpa only [Fintype.sum_bool] using w.total
  induction l with
  | nil => simp [bonus,width,reward]
  | cons t l ih =>
    obtain ⟨pos,le,tail⟩ := ord
    rw [bonus,bonus,width]
    by_cases h : b < t.threshold
    · rw [if_pos h,if_pos (hab.trans_lt h)]
      apply le_trans _ (keep _ _ _ _ _ (allFree w f (ea.trans_lt (hab.trans_lt h)) (eb.trans_lt h)))
      have ht : H (target w) = H (asDist w) + H (asDist w) := entropy_product _ _
      rw [ht]
      linarith only [ih tail,congrArg (fun v => v * t.weight * H (asDist w)) total]
    have z := noneLeft b l (fun u hu => (le u hu).trans (not_lt.mp h))
    rw [if_neg h,z]
    by_cases k : a < t.threshold
    · rw [if_pos k]
      apply le_trans _ (Nested.choose _ _ t l (reveal w f (ea.trans_lt k)))
      change _ ≤ ∑ u : Bool, w.q u * (t.weight * H (branch w u) +
        reward p (observe s i j) l (branch w u))
      rw [Fintype.sum_bool,branchH,branchH]
      have g := persist p (observe s i j) (branch w true) a
        (fun _ q => branchFree w f (ea.trans_lt q) true) l tail
      rw [branchH] at g
      linarith only [mul_le_mul_of_nonneg_left g (w.pos true).le,
        mul_le_mul_of_nonneg_left (cheap w s j hi l tail) (w.pos false).le]
    rw [if_neg k,noneLeft a l (fun u hu => (le u hu).trans (not_lt.mp k))]
    have low := finalLayer w s j hi t l pos tail
    rw [width] at low
    linarith only [low]

theorem gap (f : Fork p s i j) (hi : p.len {i} = 0)
    (ea : p.len (s.erase j) = a) (eb : p.len (s.erase i) = b) (ha : 0 < a) (hab : a ≤ b)
    (rare : 2*p.len s ≤ (p.len s-b)*surpr (asDist w) false)
    (l : List Stage) (ord : Ordered l)
    (ca : width l - bonus a l = a) (cb : width l - bonus b l = b)
    (m : Scheme) (he : m.output = target w) :
    price p (observe s i j) l (target w) + a*w.q false*H (asDist w) ≤
      m.cost a b (p.len s) := by
  have total : w.q true + w.q false = 1 := by simpa only [Fintype.sum_bool] using w.total
  apply le_trans _ (lower w ha.le hab (eb ▸ f.dropL).le rare m he)
  have g := gain w f hi ea eb hab l ord
  have ht : H (target w) = H (asDist w) + H (asDist w) := entropy_product _ _
  rw [price,ht]
  rw [show bonus a l = width l - a by linarith,
    show bonus b l = width l - b by linarith,
    show w.q true = 1-w.q false by linarith] at g
  linarith only [g]


def directBranch : Branch where
  I := Bool
  J := Bool
  K := Unit
  r := asDist w
  t := asDist w
  g := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  b i _ := i
  c j _ := j
  fixed _ _ _ _ := rfl

def direct : Scheme where
  U := Unit
  weights := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  part _ := directBranch w

theorem output_direct : (direct w).output = target w := by
  apply extLaw
  rintro ⟨i,j⟩
  cases i <;> cases j <;>
    simp [direct,Scheme.output,directBranch,Branch.law,Branch.row,Branch.cell,blend,
      imageLaw,target,tensor,mul_comm]

theorem calibrated {D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < D) :
    ∃ l, Ordered l ∧ width l = D ∧ width l - bonus a l = a ∧ width l - bonus b l = b := by
  refine ⟨[⟨D,D-b,sub_nonneg.mpr hb.le⟩,⟨b,b-a,sub_nonneg.mpr hab⟩,⟨a,a,ha.le⟩],?_⟩
  have g := ha.trans_le hab
  have h := hab.trans_lt hb
  have u := ha.trans h
  rcases hab.eq_or_lt with k | k
  · subst b
    simp [Ordered,width,bonus,g,u,h,h.le]
  simp [Ordered,width,bonus,g,u,h,h.le,k,ha,hb,hb.le,hab,not_lt.mpr hab]

def Detects (p : Price V) (s : Finset V) (i j : V) (w : GeoMI.Law Bool) : Prop :=
  let a := p.len (s.erase j)
  let b := p.len (s.erase i)
  (∃ m : Scheme, m.output = target w) ∧
  (∃ l, Ordered l ∧ width l = p.len s ∧ width l - bonus a l = a ∧ width l - bonus b l = b) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ l, Ordered l → width l - bonus a l = a → width l - bonus b l = b →
    ∀ m : Scheme, m.output = target w →
      price p (observe s i j) l (target w) + δ ≤ m.cost a b (p.len s)

theorem detector (f : Fork p s i j) (hi : p.len {i} = 0)
    (ha : 0 < p.len (s.erase j)) (hab : p.len (s.erase j) ≤ p.len (s.erase i)) :
    ∃ v, Detects p s i j v := by
  obtain ⟨v,hv⟩ := bias (ha.le.trans hab) f.dropL
  exact ⟨v,⟨direct v,output_direct v⟩,calibrated ha hab f.dropL,
    _,mul_pos (mul_pos ha (v.pos false)) (positive v),gap v f hi rfl rfl ha hab hv⟩

theorem classification (p : Price V) (single : ∀ x, p.len {x} = 0)
    (sep : ∀ x y, x ≠ y → 0 < p.len {x,y}) :
    ¬ (Ultra p ∧ Diameter p) ↔ ∃ s i j, Fork p s i j ∧ ∃ v, Detects p s i j v := by
  rw [← geometry,obstruction]
  constructor
  · rintro ⟨u,x,y,f⟩
    obtain ⟨k,hk,kx,ky⟩ := f.anchor
    rcases le_total (p.len (u.erase y)) (p.len (u.erase x)) with h|h
    · have hpos := (sep k x kx).trans_le (p.mono (pair_subset
        (Finset.mem_erase.mpr ⟨ky,hk⟩) (Finset.mem_erase.mpr ⟨f.ne,f.left⟩)))
      exact ⟨u,x,y,f,detector f (single x) hpos h⟩
    have hpos := (sep k y ky).trans_le (p.mono (pair_subset
      (Finset.mem_erase.mpr ⟨kx,hk⟩) (Finset.mem_erase.mpr ⟨f.ne.symm,f.right⟩)))
    have g : Fork p u y x :=
      ⟨f.right,f.left,f.ne.symm,⟨k,hk,ky,kx⟩,f.dropR,f.dropL⟩
    exact ⟨u,y,x,g,detector g (single y) hpos h⟩
  · rintro ⟨u,x,y,f,_⟩
    exact ⟨u,x,y,f⟩

#print axioms allFree
#print axioms gain
#print axioms gap
#print axioms output_direct
#print axioms calibrated
#print axioms detector
#print axioms classification
end GeoEntropy.Tree.Gate
