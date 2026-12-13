import GapBlocks

/-! Total variation converse for the repaired block model, with an explicit
    iid target. We work with the L1 distance (twice total variation). -/
noncomputable section
open GeoMI GeoEntropy GeoEntropy.Roof Real Filter Topology
open scoped Classical
namespace TwoScale
open Model

variable {T : Type} [Fintype T] {m : ℕ}
def delta (p q : Roof.Dist T) := ∑ x, |p.q x - q.q x|

theorem event_close (p q : Roof.Dist T) (e : T → Prop) [DecidablePred e] :
    |event p e - event q e| ≤ delta p q := by
  unfold event delta
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun x _ => by by_cases he : e x <;> simp [he]

theorem q_le (p : Roof.Dist T) (x : T) : p.q x ≤ 1 :=
  p.total ▸ Finset.single_le_sum (f := p.q) (fun y _ => p.nn y) (Finset.mem_univ x)

theorem entropy_close (p q : Roof.Dist T) (B : ℝ) (hb : 0 ≤ B)
    (lo : ∀ x, 0 < p.q x → -log (p.q x) ≤ B) :
    H p - H q ≤ delta p q * (B+1) / log 2 := by
  unfold H delta
  rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ lp.le
  apply Finset.sum_le_sum
  intro x _
  have right : 0 ≤ |p.q x - q.q x| * (B+1) :=
    mul_nonneg (abs_nonneg _) (by linarith)
  rcases (p.nn x).eq_or_lt with h0|hp
  · rw [← h0] at right
    rw [← h0,zero_mul]
    exact le_trans (sub_nonpos.mpr (mul_nonneg (q.nn x)
      (neg_nonneg.mpr (log_nonpos (q.nn x) (q_le q x))))) right
  have low := lo x hp
  rcases le_total (p.q x) (q.q x) with h|h
  · have hq := hp.trans_le h
    have t := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne'] at t
    have a := mul_le_mul_of_nonneg_left t hp.le
    rw [mul_sub (p.q x) (_ / _),mul_div_cancel₀ _ hp.ne'] at a
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_nonneg (sub_nonneg.mpr h) hb,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (log_nonpos hq.le (q_le q x))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have t := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr h)
    rcases (q.nn x).eq_or_lt with hz|hq
    · rw [← hz] at t ⊢
      linarith
    · linarith [mul_le_mul_of_nonneg_left (log_le_log hq h) hq.le]

def readBlock (x : Fin m → S) : Block m × Block m :=
  (fun j => X (x j) 0,fun j => X (x j) 2)

def iid (m : ℕ) := seeds (fun _ : Fin m => P)
def target (m : ℕ) := imageLaw (Roof.dist (iid m)) readBlock

theorem read_injective : Function.Injective (@readBlock m) := by
  intro x y he
  funext j
  have a := congrFun (congrArg Prod.fst he) j
  have b := congrFun (congrArg Prod.snd he) j
  exact (show ∀ i k : S, X i 0 = X k 0 → X i 2 = X k 2 → i = k by decide) _ _ a b

theorem mass_read (x : Fin m → S) : (target m).q (readBlock x) = (iid m).q x := by
  simp [target,imageLaw,read_injective.eq_iff,Roof.dist]

theorem target_lower (x : Block m × Block m) (hx : 0 < (target m).q x) :
    -log ((target m).q x) ≤ m * log 6 := by
  have r : ∃ y, readBlock y = x := by
    by_contra! hn
    simp [target,imageLaw,hn] at hx
  obtain ⟨y,rfl⟩ := r
  rw [mass_read]
  change -log (∏ j, P.q (y j)) ≤ _
  rw [Real.log_prod _ _ (fun j _ => (P.pos _).ne'),← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ _ : Fin m, log 6 := by
      apply Finset.sum_le_sum
      intro j _
      have v : (6:ℝ)⁻¹ ≤ P.q (y j) := by
        generalize y j = i
        fin_cases i <;> norm_num [P]
      have l := log_le_log (by norm_num : (0:ℝ) < 6⁻¹) v
      rw [log_inv] at l
      linarith
    _ = _ := by simp

theorem marginal (j : Fin m) (g : S → ℝ) :
    ∑ x, (iid m).q x * g (x j) = ∑ i, P.q i * g i := by
  have eq : imageLaw (Roof.dist (iid m)) (fun x => x j) = Roof.dist P := by
    have ext (a b : Roof.Dist S) (e : ∀ z, a.q z = b.q z) : a = b := by
      cases a; cases b; simp_all [funext_iff]
    apply ext
    intro i
    let x : Fin m → S := fun _ => i
    have e := seed_mass (fun _ : Fin m => P) {j} x
    simp only [Finset.prod_singleton] at e
    change _ = P.q (x j)
    rw [← e]
    dsimp [imageLaw,Roof.dist,mass,iid]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [same,x,eq_comm]
  simpa only [eq] using
    (image_sum (Roof.dist (iid m)) (fun x => x j) g).symm

theorem targetH (m : ℕ) : H (target m) = m * H (Roof.dist P) := by
  rw [H]
  have im := image_sum (Roof.dist (iid m)) readBlock (fun x => -log ((target m).q x))
  change (∑ x, (target m).q x * -log ((target m).q x)) = _ at im
  rw [im]
  simp_rw [mass_read]
  have eq (x : Fin m → S) : -log ((iid m).q x) = ∑ j, -log (P.q (x j)) := by
    change -log (∏ j, P.q (x j)) = _
    rw [Real.log_prod _ _ (fun j _ => (P.pos _).ne'),Finset.sum_neg_distrib]
  simp_rw [eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  have ed (j : Fin m) :
      ∑ x, (Roof.dist (iid m)).q x * -log (P.q (x j)) = ∑ i, P.q i * -log (P.q i) :=
    marginal j (fun i => -log (P.q i))
  simp_rw [ed]
  simp [H,Roof.dist,mul_div_assoc]
  ring

theorem targetHit (j : Fin m) :
    event (target m) (fun x => x.1 j = true) = 1/2 := by
  have im := image_sum (Roof.dist (iid m)) readBlock
    (fun x => if x.1 j = true then (1:ℝ) else 0)
  have e := marginal j (fun i => if X i 0 = true then (1:ℝ) else 0)
  have right : (∑ i, P.q i * (if X i 0 = true then (1:ℝ) else 0)) = 1/2 := by
    rw [Fin.sum_univ_three]
    change (1/3:ℝ)*0 + 1/2*1 + 1/6*0 = 1/2
    ring
  rw [right] at e
  simpa only [event,target,mul_ite,mul_one,mul_zero] using im.trans e

theorem targetZero (j : Fin m) :
    event (target m) (fun x => x.1 j = true ∧ x.2 j = true) = 0 := by
  have im := image_sum (Roof.dist (iid m)) readBlock
    (fun x => if x.1 j = true ∧ x.2 j = true then (1:ℝ) else 0)
  have e (x : Fin m → S) : ¬ ((readBlock x).1 j = true ∧ (readBlock x).2 j = true) :=
    (show ∀ i : S, ¬ (X i 0 = true ∧ X i 2 = true) by decide) (x j)
  simp only [e,if_false,mul_zero,Finset.sum_const_zero] at im
  simpa only [event,target,mul_ite,mul_one,mul_zero] using im

def C := 1 + (log 6 + 1) / log 2
theorem large : 1 ≤ C := by
  unfold C
  have h : 0 < log 6 := log_pos (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg (by linarith) lp.le)

theorem normalized (hm : 0 < m) (q : Roof.Dist (Block m × Block m)) :
    H (Roof.dist P) - C * delta (target m) q ≤ H q / m := by
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h6 : 0 < log 6 := log_pos (by norm_num)
  have h := entropy_close (target m) q (m * log 6) (by positivity) target_lower
  rw [targetH] at h
  have dn : 0 ≤ delta (target m) q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have step := mul_le_mul_of_nonneg_left mp dn
  have inc := div_le_div_of_nonneg_right step lp.le
  rw [le_div_iff₀ (by positivity : (0:ℝ) < m),C]
  simp only [div_eq_mul_inv] at h inc ⊢
  linarith only [h,inc,mul_nonneg dn (show 0 ≤ (m:ℝ) by positivity)]

theorem tv_errors (hm : 0 < m) (z : Model m) :
    (z.summary hm).Errors (C * delta (target m) z.out) := by
  have dn : 0 ≤ delta (target m) z.out := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have le := le_mul_of_one_le_left dn large
  refine z.aggregate hm (dn.trans le) (normalized hm _) ?_ ?_
  · intro j
    have h := event_close (target m) z.out (fun x => x.1 j = true)
    rw [targetHit] at h
    linarith [(abs_le.mp h).2]
  · intro j
    have h := event_close (target m) z.out (fun x => x.1 j = true ∧ x.2 j = true)
    rw [targetZero] at h
    linarith [(abs_le.mp h).1]

/-- Along any sequence of positive block lengths and repaired simulators
    approaching the iid target, every strictly smaller rate is eventually
    beaten. The expression uses the output entropy as the base fee. -/
theorem tv_converse {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (z : ∀ k, Model (n k))
    (ht : Tendsto (fun k => delta (target (n k)) (z k).out) atTop (𝓝 0))
    {rate : ℝ} (hr : rate < log 9 / log 2) :
    ∀ᶠ k in atTop, rate < (z k).seedCost / n k := by
  have e : log 9 / log 2 = 2 * L := by
    rw [show (9:ℝ) = 3^2 by norm_num,log_pow,L]
    norm_num
    ring
  rw [e] at hr
  have hc : Tendsto (fun k => C * delta (target (n k)) (z k).out) atTop (𝓝 0) := by
    simpa using ht.const_mul C
  have h := asymptotic_converse (fun k => (z k).summary (hn k)) _
    (fun k => (z k).accounting (hn k)) (fun k => tv_errors (hn k) (z k)) hc hr
  simpa only [Model.cost_eq] using h

theorem tv_gap {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (z : ∀ k, Model (n k))
    (ht : Tendsto (fun k => delta (target (n k)) (z k).out) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, geometric linePrice X P + (log 9 / log 2 - 3)/2 <
      (z k).seedCost / n k := by
  apply tv_converse hn z ht
  linarith [oldValue,separation.2.2]

#print axioms entropy_close
#print axioms targetH
#print axioms tv_converse
#print axioms tv_gap
end TwoScale
