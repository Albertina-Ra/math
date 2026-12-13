import Bridge

/-! Three supported outputs at locations 0, 1, 2. The old integral is 3.
The weighted conditional optimization on compatible layers has value log₂ 9. -/
noncomputable section
open GeoMI Real MeasureTheory
open GeoEntropy GeoEntropy.Roof
namespace TwoScale

abbrev S := Fin 3
def length (s : Finset S) : ℕ :=
  if 0 ∈ s ∧ 2 ∈ s then 2 else if 1 < s.card then 1 else 0

def linePrice : Price S where
  len s := length s
  empty := by norm_num [length]
  mono s t h := Nat.cast_le.mpr
    ((show ∀ s t : Finset S, s ⊆ t → length s ≤ length t by decide) s t h)

def X : S → S → Bool := ![![false,false,false],![true,true,false],![false,false,true]]

def P : Law S where
  q := ![1/3,1/2,1/6]
  pos := by intro i; fin_cases i <;> norm_num
  total := by rw [Fin.sum_univ_three]; change (1:ℝ)/3 + 1/2 + 1/6 = 1; norm_num

def L := log 3 / log 2
def h (p : ℝ) := (p * -log p + (1-p) * -log (1-p)) / log 2
theorem lp : 0 < log 2 := log_pos (by norm_num)
theorem l3 : 0 < log 3 := log_pos (by norm_num)
theorem strict : 3 < 2 * L := by
  have t := log_lt_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 < 3^2)
  rw [log_pow,log_pow] at t
  norm_num at t
  rw [L,← mul_div_assoc,lt_div_iff₀ lp]
  exact t

theorem log6 : log 6 = log 2 + log 3 := by
  rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]

theorem totalH : H (dist P) = 2/3 + L/2 := by
  rw [H,Fin.sum_univ_three]
  change (1/3 * -log (1/3) + 1/2 * -log (1/2) + 1/6 * -log (1/6)) / log 2 = _
  simp only [one_div,log_inv,log6,L]
  field_simp [lp.ne']
  ring

theorem hThird : h (1/3) = L - 2/3 := by
  rw [h,show 1 - 1/3 = (2:ℝ)/3 by norm_num, log_div (by norm_num) (by norm_num),
     log_div (by norm_num) (by norm_num),log_one,L]
  field_simp [lp.ne']
  ring

theorem hHalf : h (1/2) = 1 := by
  rw [h,show 1 - 1/2 = (1:ℝ)/2 by norm_num, log_div (by norm_num) (by norm_num),log_one]
  field_simp [lp.ne']

theorem hThreeQuarters : h (3/4) = 2 - 3/4*L := by
  have e : log 4 = 2 * log 2 := by
    simpa using (show log 4 = (↑(2:ℕ) : ℝ) * log 2 by
      rw [← log_pow]; norm_num)
  rw [h,show 1 - 3/4 = (1:ℝ)/4 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),log_one,e,L]
  field_simp [lp.ne']
  ring

def coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Roof.Dist Bool where
  q b := if b then p else 1 - p
  nn b := by cases b <;> simp <;> linarith
  total := by simp

theorem tangent {p a : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (ha' : a < 1) :
    h p ≤ (p * -log a + (1-p) * -log (1-a)) / log 2 := by
  have g := gibbs (coin p hp hp') (coin a ha.le ha'.le)
    (by intro b _; cases b <;> simp [coin] <;> linarith)
  simpa [coin,H,h,add_comm] using g

theorem atThird {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : h p ≤ L - 1 + p := by
  apply (tangent hp hp' (by norm_num : (0:ℝ) < 1/3) (by norm_num)).trans
  rw [show 1 - 1/3 = (2:ℝ)/3 by norm_num,log_div (by norm_num) (by norm_num),
     log_div (by norm_num) (by norm_num),log_one,L]
  apply le_of_eq
  field_simp [lp.ne']
  ring

theorem atHalf {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : h p ≤ 1 := by
  apply (tangent hp hp' (by norm_num : (0:ℝ) < 1/2) (by norm_num)).trans
  rw [show 1 - 1/2 = (1:ℝ)/2 by norm_num,log_div (by norm_num) (by norm_num),log_one]
  apply le_of_eq
  field_simp [lp.ne']
  ring

theorem atThreeQuarters {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : h p ≤ 2 - p * L := by
  have e : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  apply (tangent hp hp' (by norm_num : (0:ℝ) < 3/4) (by norm_num)).trans
  rw [show 1 - 3/4 = (1:ℝ)/4 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),log_one,e,L]
  apply le_of_eq
  field_simp [lp.ne']
  ring

/-- A binary choice between two atoms is free when they agree off one cheap set. -/
def branch (i j : S) (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Roof.Dist S :=
  imageLaw (coin p hp.le hp'.le) (fun b => if b then i else j)

theorem branch_free {r : ℝ} (i j : S) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (s : Finset S) (hs : linePrice.len s < r) (out : ∀ k ∉ s, X i k = X j k) :
    Free linePrice X r (branch i j p hp hp') := by
  let q : Unit → Law Bool := fun _ => {
    q := (coin p hp.le hp'.le).q
    pos := by intro b; cases b <;> simp [coin] <;> linarith
    total := (coin p hp.le hp'.le).total }
  let f := fun z : Unit → Bool => if z () then i else j
  have hl : Local X (fun _ : Unit => s) f := by
    intro k x y he
    by_cases hk : k ∈ s
    · simp [f,he () hk]
    · simp only [f]; split <;> split <;> simp [out k hk]
  have cover : high linePrice (fun _ : Unit => s) r ⊆ ∅ := by simp [high,not_le.mpr hs]
  let y : Unit → Bool := fun _ => false
  have eq : imageLaw (conditional (seeds q) (sameEquiv ∅) y) f =
      branch i j p hp hp' := by
    suffices aux : (imageLaw (conditional (seeds q) (sameEquiv ∅) y) f).q =
        (branch i j p hp hp').q by
      cases h₁ : imageLaw (conditional (seeds q) (sameEquiv ∅) y) f
      cases h₂ : branch i j p hp hp'
      rw [h₁,h₂] at aux
      simp_all only [Roof.Dist.mk.injEq]
    funext z
    dsimp only [imageLaw,branch]
    apply Fintype.sum_equiv (Equiv.funUnique Unit Bool)
    intro u
    have hm : mass (seeds q) (same ∅) y = 1 := by rw [seed_mass]; simp
    simp only [conditional,hm,div_one]
    simp [same,seeds,f,q,Equiv.funUnique]
  rw [← eq]
  exact .freeze q _ _ hl _ cover y

/-- Endpoints whose joint pattern is impossible cannot both occur under
    cheap sources if changing them together costs at least r. -/
theorem incompatible {r : ℝ} {d : Roof.Dist S} (hd : Free linePrice X r d)
    (a b i j : S) (hex : ∀ k, X k a = X i a → X k b ≠ X j b)
    (hcost : r ≤ linePrice.len {a,b}) : d.q i = 0 ∨ d.q j = 0 := by
  classical
  cases hd with
  | @freeze J fin dec B ff q sites f hl s cover x =>
    have occurs (k : S) (hk : (imageLaw (conditional (seeds q) (sameEquiv s) x) f).q k ≠ 0) :
        ∃ z, same s x z ∧ f z = k := by
      by_contra hn
      apply hk
      dsimp [imageLaw]
      apply Finset.sum_eq_zero
      intro z _
      by_cases he : f z = k
      · have hne : ¬ same s x z := fun h => hn ⟨z,h,he⟩
        simp [he,conditional,hne]
      · simp [he]
    by_contra! h
    obtain ⟨y,hy,ey⟩ := occurs i h.1
    obtain ⟨z,hz,ez⟩ := occurs j h.2
    let w : ∀ e, B e := fun e => if a ∈ sites e then y e else z e
    have ha : X (f w) a = X i a := by
      rw [← ey]
      exact hl a w y (by intro e he; simp [w,he])
    apply hex _ ha
    rw [← ez]
    apply hl b
    intro e he
    by_cases he' : a ∈ sites e
    · have sub : ({a,b} : Finset S) ⊆ sites e := by simp [Finset.subset_iff,he,he']
      have hs : e ∈ s := cover (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hcost.trans (linePrice.mono sub)⟩)
      simpa [w,he'] using (hy e hs).symm.trans (hz e hs)
    · simp [w,he']

theorem far {r : ℝ} {d : Roof.Dist S} (hr : r ≤ 2) (hd : Free linePrice X r d) :
    d.q 1 = 0 ∨ d.q 2 = 0 :=
  incompatible hd 0 2 1 2 (by decide) (by
    change r ≤ (↑(2:ℕ) : ℝ)
    simpa)

theorem near {r : ℝ} {d : Roof.Dist S} (hr : r ≤ 1) (hd : Free linePrice X r d) :
    d.q 1 = 0 ∨ d.q 0 = 0 :=
  incompatible hd 0 1 1 0 (by decide) (by
    change r ≤ (↑(1:ℕ) : ℝ)
    simpa)

def left (p : ℝ) (hp : 0 < p) (hp' : p < 1) := branch 0 1 p hp hp'
def right (p : ℝ) (hp : 0 < p) (hp' : p < 1) := branch 0 2 p hp hp'
def atom := branch 1 1 (1/2) (by norm_num) (by norm_num)

theorem leftFree {r : ℝ} (hr : 1 < r) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    Free linePrice X r (left p hp hp') :=
  branch_free 0 1 p hp hp' {0,1} (by change (↑(1:ℕ) : ℝ) < r; simpa) (by decide)

theorem rightFree {r : ℝ} (hr : 0 < r) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    Free linePrice X r (right p hp hp') :=
  branch_free 0 2 p hp hp' {2} (by change (↑(0:ℕ) : ℝ) < r; simpa) (by decide)

def fineMix {r : ℝ} (hr : 0 < r) : Mix (Roof.dist P) (Free linePrice X r) where
  I := Bool
  w := coin (1/2) (by norm_num) (by norm_num)
  part b := if b then atom else right (2/3) (by norm_num) (by norm_num)
  free b := by
    cases b
    · exact rightFree hr _ _ _
    · exact branch_free 1 1 (1/2) (by norm_num) (by norm_num) ∅ (by rw [linePrice.empty]; exact hr) (by decide)
  avg x := by
    fin_cases x <;> norm_num [right,atom,branch,coin,imageLaw,Roof.dist,P,S,Fin.ext_iff]

def coarseMix {r : ℝ} (hr : 1 < r) : Mix (Roof.dist P) (Free linePrice X r) where
  I := Bool
  w := coin (3/4) (by norm_num) (by norm_num)
  part b := if b then left (1/3) (by norm_num) (by norm_num)
    else right (1/3) (by norm_num) (by norm_num)
  free b := by
    cases b
    · exact rightFree (zero_lt_one.trans hr) _ _ _
    · exact leftFree hr _ _ _
  avg x := by
    fin_cases x <;> norm_num [left,right,branch,coin,imageLaw,Roof.dist,P,S,Fin.ext_iff]

theorem sum3 (d : Roof.Dist S) : d.q 0 + d.q 1 + d.q 2 = 1 := by
  simpa only [S,Fin.sum_univ_three] using d.total

theorem binary (d : Roof.Dist S) (hd : d.q 1 = 0 ∨ d.q 2 = 0) : H d = h (d.q 0) := by
  have s := sum3 d
  rw [H,Fin.sum_univ_three,h]
  rcases hd with ha|ha
  · rw [ha,show d.q 2 = 1 - d.q 0 by linarith]
    simp
  · rw [ha,show d.q 1 = 1 - d.q 0 by linarith]
    simp

theorem hFlip (p : ℝ) : h (1-p) = h p := by simp [h,add_comm]
theorem hZero : h 0 = 0 := by simp [h]

theorem fineValue {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    priceAt linePrice X P r = 1 := by
  have hmean : mean (fineMix hr) = (L - 2/3) / 2 := by
    have a : H atom = 0 := by
      rw [binary atom (.inr (by norm_num [atom,branch,imageLaw,coin,S,Fin.ext_iff])),
        show atom.q 0 = 0 by norm_num [atom,branch,imageLaw,coin,S,Fin.ext_iff],hZero]
    let d := right (2/3) (by norm_num) (by norm_num)
    have b : H d = L - 2/3 := by
      rw [binary d (.inl (by norm_num [d,right,branch,imageLaw,coin,S,Fin.ext_iff])),
        show d.q 0 = 1 - 1/3 by norm_num [d,right,branch,imageLaw,coin,S,Fin.ext_iff],
        hFlip,hThird]
    change H (right (2/3) _ _) = _ at b
    simp [mean,fineMix,a,b,coin]
    ring
  apply le_antisymm
  · unfold priceAt W
    linarith [totalH,mean_le (fineMix hr)]
  let g : S → ℝ := ![L-1,0,L]
  have hbound (d : Roof.Dist S) (hd : Free linePrice X r d) : H d ≤ ∑ x, d.q x * g x := by
    rw [binary d (far (by linarith) hd),Fin.sum_univ_three]
    change h (d.q 0) ≤ d.q 0 * (L-1) + d.q 1 * 0 + d.q 2 * L
    have s := sum3 d
    by_cases hn : d.q 1 = 0
    · rw [hn,show d.q 2 = 1 - d.q 0 by linarith]
      have t := atThird (d.nn 2) (by linarith [d.nn 0])
      rw [show d.q 2 = 1 - d.q 0 by linarith,hFlip] at t
      linarith
    · rw [(near hr' hd).resolve_left hn,(far (by linarith) hd).resolve_left hn,hZero]
      simp
  apply le_trans _ (certificate (fineMix hr) g hbound)
  rw [totalH,Fin.sum_univ_three]
  change 1 ≤ 2/3 + L/2 - (1/3 * (L-1) + 1/2 * 0 + 1/6 * L)
  linarith

theorem coarseValue {r : ℝ} (hr : 1 < r) (hr' : r ≤ 2) :
    priceAt linePrice X P r = 4/3 - L/2 := by
  have hmean : mean (coarseMix hr) = L - 2/3 := by
    have a : H (left (1/3) (by norm_num) (by norm_num)) = L - 2/3 := by
      rw [binary _ (.inr (by norm_num [left,branch,imageLaw,coin,S,Fin.ext_iff])),← hThird]
      congr 1
      norm_num [left,branch,imageLaw,coin,S,Fin.ext_iff]
    have b : H (right (1/3) (by norm_num) (by norm_num)) = L - 2/3 := by
      rw [binary _ (.inl (by norm_num [right,branch,imageLaw,coin,S,Fin.ext_iff])),← hThird]
      congr 1
      norm_num [right,branch,imageLaw,coin,S,Fin.ext_iff]
    change (∑ i : Bool, (coarseMix hr).w.q i * H ((coarseMix hr).part i)) = _
    rw [Fintype.sum_bool]
    change 3/4 * H (left (1/3) (by norm_num) (by norm_num)) + (1-3/4)*H (right (1/3) (by norm_num) (by norm_num)) = _
    rw [a,b]
    ring
  apply le_antisymm
  · unfold priceAt W
    linarith [totalH,mean_le (coarseMix hr)]
  let g : S → ℝ := ![L,L-1,L-1]
  have hbound (d : Roof.Dist S) (hd : Free linePrice X r d) : H d ≤ ∑ x, d.q x * g x := by
    rw [binary d (far hr' hd),Fin.sum_univ_three]
    change h (d.q 0) ≤ d.q 0 * L + d.q 1 * (L-1) + d.q 2 * (L-1)
    have s := sum3 d
    rw [show d.q 2 = 1 - d.q 0 - d.q 1 by linarith]
    linarith [atThird (d.nn 0) (by linarith [d.nn 2,d.nn 1])]
  apply le_trans _ (certificate (coarseMix hr) g hbound)
  rw [totalH,Fin.sum_univ_three]
  change 4/3 - L/2 ≤ 2/3 + L/2 - (1/3 * L + 1/2 * (L-1) + 1/6 * (L-1))
  linarith

theorem oldValue : geometric linePrice X P = 3 := by
  let g := priceAt linePrice X P
  have anti : Antitone g := by
    let q := fun _ : Unit => P
    let f := fun u : Unit → S => u ()
    have hl : Local X (fun _ : Unit => Finset.univ) f := by
      intro i x y hh
      simp [f,hh () (Finset.mem_univ _)]
    have hf : Pushes (seeds q) P f := by
      intro u
      apply Fintype.sum_equiv (Equiv.funUnique Unit S)
      intro x
      simp [seeds,q,f,Equiv.funUnique]
    exact price_decreases linePrice X q _ hl hf
  have joint : entropy P (fun x y => X x = X y) = H (Roof.dist P) := by
    have hi : Function.Injective X := by
      unfold Function.Injective
      exact (show ∀ x y, X x = X y → x = y by decide)
    have e (x : S) : mass P (fun a b => X a = X b) x = P.q x := by
      classical
      simp [mass,hi.eq_iff]
    simp only [entropy,e,H,Roof.dist,Finset.sum_div,mul_div_assoc]
  have constInt (a b v : ℝ) (hle : a ≤ b) (he : ∀ x, a < x → x ≤ b → g x = v) :
      (∫ x in a..b, g x) = (b-a)*v := by
    rw [intervalIntegral.integral_of_le hle,
      setIntegral_congr_fun (g := fun _ => v) measurableSet_Ioc (fun x hx => he x hx.1 hx.2),
      setIntegral_const,volume_real_Ioc_of_le hle,smul_eq_mul]
  have top : linePrice.len Finset.univ = 2 := by
    change (↑(2:ℕ) : ℝ) = 2
    norm_num
  rw [geometric,top,joint,totalH]
  change 2/3 + L/2 + (∫ x in (0:ℝ)..2, g x) = 3
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (anti.intervalIntegrable (b := 1)) anti.intervalIntegrable,
    constInt 0 1 1 (by norm_num) (fun _ => fineValue),
    constInt 1 2 (4/3-L/2) (by norm_num) (fun _ => coarseValue)]
  ring

/-- One common auxiliary for both scales. For a far branch the conditional
    support is an axis, hence H(A,C|u) = H(A|u) + H(C|u). -/
def reward (d : Roof.Dist S) := h (d.q 1) + 2 * h (d.q 2)

def joint (m : Mix (Roof.dist P) (Free linePrice X 2)) :=
  3 * H (Roof.dist P) - ∑ i, m.w.q i * reward (m.part i)

theorem reward_bound (d : Roof.Dist S) (hd : Free linePrice X 2 d) :
    reward d ≤ 2 - d.q 1 * L := by
  have s := sum3 d
  unfold reward
  rcases far (le_refl 2) hd with h|h
  · rw [h,hZero]
    linarith [atHalf (d.nn 2) (by linarith [d.nn 0])]
  · rw [h,hZero]
    linarith [atThreeQuarters (d.nn 1) (by linarith [d.nn 0])]

theorem compatible_lower (m : Mix (Roof.dist P) (Free linePrice X 2)) : 2 * L ≤ joint m := by
  have b : (∑ i, m.w.q i * reward (m.part i)) ≤ 2 - (1/2) * L := by
    calc
      _ ≤ ∑ i, m.w.q i * (2 - (m.part i).q 1 * L) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (reward_bound _ (m.free i)) (m.w.nn _)
      _ = _ := by
        simp_rw [mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul,m.avg,m.w.total]
        rw [one_mul]
        rfl
  rw [joint,totalH]
  linarith

def balanced : Mix (Roof.dist P) (Free linePrice X 2) where
  I := Bool
  w := coin (2/3) (by norm_num) (by norm_num)
  part b := if b then left (1/4) (by norm_num) (by norm_num)
    else right (1/2) (by norm_num) (by norm_num)
  free b := by
    cases b
    · exact rightFree (by norm_num) _ _ _
    · exact leftFree (by norm_num) _ _ _
  avg x := by
    fin_cases x <;> norm_num [left,right,branch,coin,imageLaw,Roof.dist,P,S,Fin.ext_iff]

theorem compatible_attained : joint balanced = 2 * L := by
  have e : reward (balanced.part true) = 2 - 3/4*L := by
    change reward (left (1/4) (by norm_num) (by norm_num)) = _
    rw [reward, show (left (1/4) (by norm_num) (by norm_num)).q 1 = 3/4 by
      norm_num [balanced,left,branch,imageLaw,coin,S,Fin.ext_iff],
      show (left (1/4) (by norm_num) (by norm_num)).q 2 = 0 by
        norm_num [balanced,left,branch,imageLaw,coin,S,Fin.ext_iff],
      hZero,hThreeQuarters]
    ring
  have k : reward (balanced.part false) = 2 := by
    change reward (right (1/2) (by norm_num) (by norm_num)) = _
    rw [reward, show (right (1/2) (by norm_num) (by norm_num)).q 1 = 0 by
      norm_num [balanced,right,branch,imageLaw,coin,S,Fin.ext_iff],
      show (right (1/2) (by norm_num) (by norm_num)).q 2 = 1/2 by
        norm_num [balanced,right,branch,imageLaw,coin,S,Fin.ext_iff],
      hZero,hHalf]
    ring
  rw [joint,totalH]
  change 3*(2/3+L/2) - (∑ i : Bool, balanced.w.q i * reward (balanced.part i)) = _
  rw [Fintype.sum_bool,e,k]
  change 3 * (2/3 + L/2) - (2/3 * (2-3/4*L) + (1-2/3)*2) = 2 * L
  ring

theorem separation :
    geometric linePrice X P = 3 ∧
    IsLeast (Set.range joint) (log 9 / log 2) ∧
    geometric linePrice X P < log 9 / log 2 := by
  have e : log 9 / log 2 = 2 * L := by
    rw [show (9:ℝ) = 3^2 by norm_num,log_pow,L]
    norm_num
    ring
  rw [oldValue,e]
  refine ⟨rfl,⟨⟨balanced,compatible_attained⟩,?_⟩,strict⟩
  rintro _ ⟨m,rfl⟩
  exact compatible_lower m

#print axioms oldValue
#print axioms compatible_lower
#print axioms compatible_attained
#print axioms separation
end TwoScale
