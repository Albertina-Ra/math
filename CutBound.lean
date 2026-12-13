import Repair
import Visibility

/-! A cut with B on one side and (A,C) on the other. For the AND law
the output of the cut is either supported on a rectangle of size at most
two or pays an error penalty. The modulus is uniform in the block length. -/
noncomputable section
open scoped Classical
open GeoEntropy GeoEntropy.Roof Real Filter Topology
open TwoScale TwoScale.Repair
namespace Visibility

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m : ℕ}
def av (p : Roof.Dist I) (f : I → ℝ) := ∑ i, p.q i * f i

theorem av_const (p : Roof.Dist I) (x : ℝ) : av p (fun _ => x) = x := by
  rw [av,← Finset.sum_mul,p.total,one_mul]

theorem av_tensor (p : Roof.Dist I) (q : Roof.Dist J) (f : I × J → ℝ) :
    av (tensor p q) f = av p (fun i => av q (fun j => f (i,j))) := by
  simp only [av,tensor,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

theorem av_image (p : Roof.Dist I) (f : I → J) (g : J → ℝ) :
    av (imageLaw p f) g = av p (fun i => g (f i)) := image_sum p f g

theorem av_compose (p : Roof.Dist I) (f : I → Roof.Dist J) (g : J → ℝ) :
    av (compose p f) g = av p (fun i => av (f i) g) := by
  simp only [av,compose,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem av_mono (p : Roof.Dist I) {f g : I → ℝ} (h : ∀ x, f x ≤ g x) :
    av p f ≤ av p g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem image_compose (p : Roof.Dist I) (f : I → Roof.Dist J) (g : J → K) :
    imageLaw (compose p f) g = compose p (fun i => imageLaw (f i) g) := by
  apply expectation_ext
  intro h
  change av _ h = av _ h
  rw [av_image,av_compose,av_compose]
  simp_rw [av_image]

theorem av_bit (p : Roof.Dist (Block m)) (j : Fin m) (f : Bool → ℝ) :
    av p (fun x => f (x j)) = pOne p j * f true + (1 - pOne p j) * f false := by
  have he := (TwoScale.bit p j).total
  rw [Fintype.sum_bool] at he
  unfold av pOne
  rw [← image_sum p (fun x => x j) f]
  change (∑ x, (TwoScale.bit p j).q x * f x) = _
  rw [Fintype.sum_bool,show (TwoScale.bit p j).q false = 1 - (TwoScale.bit p j).q true by linarith]

def endpoints (s : Triple m) := s.2
def fault (j : Fin m) (s : Triple m) := s.1 j ≠ (s.2.1 j && s.2.2 j)
def penalty (j : Fin m) (s : Triple m) : ℝ := if fault j s then 1 else 0

def across (p : Roof.Dist (Block m)) (q : Roof.Dist (Block m × Block m)) :=
  imageLaw (tensor p q) (fun x => (x.2.1,x.1,x.2.2))

theorem ends_across (p : Roof.Dist (Block m)) (q : Roof.Dist (Block m × Block m)) :
    imageLaw (across p q) endpoints = tensor p (snd q) := by
  apply expectation_ext
  intro g
  change av _ g = av _ g
  rw [across,av_image,av_image,av_tensor,av_tensor]
  unfold av
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [endpoints,snd]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [← Finset.sum_mul]

theorem penalty_lower (p : Roof.Dist (Block m)) (q : Roof.Dist (Block m × Block m))
    (j : Fin m) :
    min (pOne p j) (1 - pOne p j) * pOne (snd q) j ≤ av (across p q) (penalty j) := by
  rw [across,av_image,av_tensor]
  have val : pOne (snd q) j = av q (fun v => if v.2 j then 1 else 0) := by
    rw [← Model.coord]
    dsimp only [av,snd]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y j = true <;> simp [hy]
  rw [val]
  unfold av
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp_rw [mul_left_comm (p.q _) (q.q v),← Finset.mul_sum]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (q.nn v)
  let f := fun b : Bool => if v.1 j ≠ (b && v.2 j) then (1:ℝ) else 0
  have eq (i : Block m) : penalty j (v.1,i,v.2) = f (i j) := by simp [f,penalty,fault]
  simp_rw [eq]
  change _ ≤ av p (fun x => f (x j))
  rw [av_bit]
  cases h₁ : v.1 j <;> cases h₂ : v.2 j <;> simp [f,h₁,h₂]

theorem stable {η : ℝ} (hp : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} (p : Roof.Dist (Block n))
      (q : Roof.Dist (Block n × Block n)) (j : Fin n),
      TwoScale.h (pOne p j) + TwoScale.h (pOne (snd q) j) ≤
        1 + η + M * av (across p q) (penalty j) := by
  obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp
    (h_cont.continuousAt.eventually (gt_mem_nhds
      (show TwoScale.h 0 < η by simpa [hZero] using hp)))
  let M := 1/(δ*δ)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro n p q j
  let x := min (pOne p j) (1-pOne p j)
  have hb := bit_range p j
  have hc := bit_range (snd q) j
  have hx : 0 ≤ x := le_min hb.1 (sub_nonneg.mpr hb.2)
  have eq : TwoScale.h (pOne p j) = TwoScale.h x := by
    unfold x
    rcases min_choice (pOne p j) (1-pOne p j) with h|h <;> rw [h]
    exact (hFlip _).symm
  have pen : x * pOne (snd q) j ≤ av (across p q) (penalty j) := penalty_lower _ _ _
  have nn := mul_nonneg hm.le ((mul_nonneg hx hc.1).trans pen)
  have l := atHalf hb.1 hb.2
  have r := atHalf hc.1 hc.2
  by_cases h : x < δ
  · have s : TwoScale.h x < η := small (y := x) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]; exact h)
    linarith
  by_cases h' : pOne (snd q) j < δ
  · have s : TwoScale.h (pOne (snd q) j) < η := small (y := pOne (snd q) j)
      (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hc.1]; exact h')
    linarith
  have big : 1 ≤ M * av (across p q) (penalty j) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((mul_le_mul (le_of_not_gt h) (le_of_not_gt h') hδ.le hx).trans pen) hm.le)
    exact le_of_eq (div_mul_cancel₀ _ (mul_pos hδ hδ).ne').symm
  linarith

def Crosses (q : Roof.Dist (Triple m)) (rate : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U), ∃ (p : Roof.Dist U) (l : U → Roof.Dist (Block m))
    (r : U → Roof.Dist (Block m × Block m)),
    H p = rate ∧ q = compose p (fun u => across (l u) (r u))

theorem cut_estimate {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} {d : Roof.Dist (Triple n)} {R ε : ℝ},
      Crosses d R → (∀ j, av d (penalty j) ≤ ε) →
      H (imageLaw d endpoints) ≤ R + n * (1 + η + M * ε) := by
  obtain ⟨M,hM,s⟩ := stable hη
  refine ⟨M,hM,?_⟩
  rintro n d R ε ⟨U,fu,p,l,r,rfl,rfl⟩ err
  letI := fu
  rw [image_compose]
  simp_rw [ends_across]
  apply (compose_le _ _).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ u, p.q u * ∑ j, (1 + η + M * av (across (l u) (r u)) (penalty j)) := by
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (p.nn _)
      rw [entropy_product]
      apply (add_le_add (block_le _) (block_le _)).trans
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => s _ _ _
    _ ≤ ∑ _ : Fin n, (1 + η + M * ε) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := err j
      rw [av_compose,av] at h
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,p.total,one_mul]
      simp_rw [mul_left_comm (p.q _) M,← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left h hM.le]
    _ = _ := by simp; ring

def uniform (m : ℕ) : Roof.Dist (Block m × Block m) where
  q _ := ((2:ℝ)^m * 2^m)⁻¹
  nn _ := by positivity
  total := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
      Block,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)

def truth (x : Block m × Block m) : Triple m := (fun j => x.1 j && x.2 j,x.1,x.2)
def ideal (m : ℕ) := imageLaw (uniform m) truth

theorem uniform_log (x : Block m × Block m) :
    -log ((uniform m).q x) = 2 * m * log 2 := by
  dsimp only [uniform]
  rw [log_inv,neg_neg,log_mul (by positivity) (by positivity),log_pow]
  ring

theorem uniform_H (m : ℕ) : H (uniform m) = 2*m := by
  unfold H
  simp_rw [uniform_log,← Finset.sum_mul,(uniform m).total,one_mul]
  exact mul_div_cancel_right₀ _ lp.ne'

theorem ideal_ends (m : ℕ) : imageLaw (ideal m) endpoints = uniform m := by
  rw [ideal,Repair.map_map]
  apply expectation_ext
  intro g
  rw [image_sum]
  rfl

theorem cost_base (d : Roof.Dist (Triple m)) (hm : 0 < m) :
    (2 - 4 * delta (ideal m) d) * m ≤ H (imageLaw d endpoints) := by
  have close := contraction (ideal m) d endpoints
  rw [ideal_ends] at close
  have n : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a := entropy_close (uniform m) (imageLaw d endpoints)
    (2*m*log 2) (by have := lp; positivity) (fun x _ => (uniform_log x).le)
  rw [uniform_H] at a
  have ln : 1 ≤ 2 * log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have t : 1 ≤ 2 * m * log 2 := by linarith [mul_le_mul_of_nonneg_right n lp.le]
  have nn : 0 ≤ delta (uniform m) (imageLaw d endpoints) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have b := (le_div_iff₀ lp).mp a
  apply (mul_le_mul_iff_of_pos_right lp).mp
  linarith only [b,mul_le_mul_of_nonneg_left t nn,
    mul_le_mul_of_nonneg_right close (mul_pos (show 0 < (m:ℝ) by positivity) lp).le]

theorem ideal_error (d : Roof.Dist (Triple m)) (j : Fin m) :
    av d (penalty j) ≤ delta (ideal m) d := by
  have e : av (ideal m) (penalty j) = 0 := by
    rw [ideal,av_image]
    simp [av,penalty,fault,truth]
  have eq (q : Roof.Dist (Triple m)) : Model.event q (fault j) = av q (penalty j) := by
    simp [av,Model.event,penalty,mul_ite]
  have h := event_close (ideal m) d (fault j)
  rw [eq,eq,e,zero_sub,abs_neg] at h
  exact (le_abs_self _).trans h

end Visibility
