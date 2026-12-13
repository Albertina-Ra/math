import CutBound

/-! The second strict separation. All seven independent delivery classes
are allowed, all encoders are arbitrary functions on entire blocks. -/
noncomputable section
open scoped Classical
open GeoEntropy GeoEntropy.Roof Real Filter Topology
open TwoScale TwoScale.Repair
namespace Visibility
variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

theorem swap_av (p : Roof.Dist I) (q : Roof.Dist J) (f : I → J → ℝ) :
    av p (fun i => av q (fun j => f i j)) = av q (fun j => av p (fun i => f i j)) := by
  simp only [av,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (p.q _) (q.q _)]

def turn (x : Triple m) : Triple m := (x.1,x.2.2,x.2.1)

theorem ideal_turn : imageLaw (ideal m) turn = ideal m := by
  apply expectation_ext
  intro g
  change av _ g = av _ g
  rw [ideal,av_image,av_image,av_image]
  unfold av
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro x
  simp [truth,turn,uniform,Bool.and_comm]

theorem turn_distance (q : Roof.Dist (Triple m)) :
    delta (ideal m) (imageLaw q turn) ≤ delta (ideal m) q := by
  have h := contraction (ideal m) q turn
  rw [ideal_turn] at h
  exact h

variable (z : Network m)

theorem cutB : Crosses z.output (H z.r + H z.bc + H z.u) := by
  refine ⟨z.U × z.R × z.BC,inferInstance,tensor z.u (tensor z.r z.bc),
    fun i => imageLaw z.b (z.second i.1 i.2.1 i.2.2),
    fun i => imageLaw (tensor z.ac (tensor z.a z.c)) (fun w =>
      (z.first i.1 i.2.1 w.1 w.2.1,z.third i.1 w.1 i.2.2 w.2.2)),?_,?_⟩
  · rw [entropy_product,entropy_product]; ring
  apply expectation_ext
  intro g
  change av _ g = av _ g
  simp only [Network.output,Raw.generated,Raw.law,Raw.rest,Raw.readout,Network.bundle,
    av_image,av_compose,across,av_tensor]
  simp_rw [swap_av z.a z.bc,swap_av z.ac z.bc,swap_av z.a z.b,swap_av z.ac z.b]

theorem cutC : Crosses (imageLaw z.output turn) (H z.ac + H z.bc + H z.u) := by
  refine ⟨z.U × z.AC × z.BC,inferInstance,tensor z.u (tensor z.ac z.bc),
    fun i => imageLaw z.c (z.third i.1 i.2.1 i.2.2),
    fun i => imageLaw (tensor z.r (tensor z.a z.b)) (fun w =>
      (z.first i.1 w.1 i.2.1 w.2.1,z.second i.1 w.1 i.2.2 w.2.2)),?_,?_⟩
  · rw [entropy_product,entropy_product]; ring
  apply expectation_ext
  intro g
  change av _ g = av _ g
  simp only [Network.output,Raw.generated,Raw.law,Raw.rest,Raw.readout,Network.bundle,
    turn,av_image,av_compose,across,av_tensor]
  simp_rw [swap_av z.r z.ac,swap_av z.a z.bc,swap_av z.r z.bc,
    swap_av z.b z.c,swap_av z.a z.c,swap_av z.r z.c]

def invoice (s : Network m) :=
  H s.a + H s.b + H s.c + 3*H s.r + 4*H s.ac + 11/2*H s.bc + 23/4*H s.u

theorem base (hm : 0 < m) : (2 - 4 * delta (ideal m) z.output) * m ≤
    H z.u + H z.r + H z.ac + H z.bc + H z.a + H z.b + H z.c := by
  apply (cost_base z.output hm).trans
  apply (image_le _ endpoints).trans
  unfold Network.output Raw.generated
  apply (image_le _ _).trans
  dsimp only [Raw.law,Raw.rest,Network.bundle]
  simp_rw [entropy_product]
  exact le_of_eq (by ring)

theorem finite_bound {η : ℝ} (hp : 0 < η) :
    ∃ K : ℝ, ∀ {n : ℕ} (_ : 0 < n) (s : Network n),
      13/2 - 9/2 * η - K * delta (ideal n) s.output ≤ invoice s / n := by
  obtain ⟨M,hM,bound⟩ := cut_estimate hp
  refine ⟨4 + 9/2 * (4+M),?_⟩
  intro n hn s
  let ε := delta (ideal n) s.output
  have aux (q : Roof.Dist (Triple n)) (R : ℝ)
      (hc : Crosses q R) (he : delta (ideal n) q ≤ ε) :
      (1 - η - (4+M)*ε) * n ≤ R := by
    have low := cost_base q hn
    have top := bound hc (ε := ε) (fun j => (ideal_error q j).trans he)
    linarith only [low,top,mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ n by positivity)]
  have h₁ := aux _ _ (cutB s) le_rfl
  have h₂ := aux _ _ (cutC s) (turn_distance s.output)
  have pack := packing (nonnegative s.r) (nonnegative s.u) h₁ h₂
  have h := base s hn
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n),invoice]
  dsimp only [ε] at pack
  linarith only [h,pack]

theorem converse {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (g : ∀ k, Network (n k))
    (ht : Tendsto (fun k => delta (ideal (n k)) (g k).output) atTop (𝓝 0))
    {t : ℝ} (hlt : t < 13/2) :
    ∀ᶠ k in atTop, t < invoice (g k) / n k := by
  let η := (13/2-t)/6
  have hp : 0 < η := by unfold η; linarith
  obtain ⟨K,h⟩ := finite_bound hp
  have hs : Tendsto (fun k => K * delta (ideal (n k)) (g k).output) atTop (𝓝 0) := by
    simpa using ht.const_mul K
  filter_upwards [hs.eventually (gt_mem_nhds hp)] with k hk
  have b := h (hn k) (g k)
  dsimp [η] at b hk
  linarith

theorem separation {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) (g : ∀ k, Network (n k))
    (ht : Tendsto (fun k => delta (ideal (n k)) (g k).output) atTop (𝓝 0)) :
    Nested.price triangle X [d,c,b,a] P ≤ 6 ∧
    ∀ t : ℝ, t < 13/2 → ∀ᶠ k in atTop, t < invoice (g k) / n k :=
  ⟨nested_upper, fun _ h => converse hn g ht h⟩

#print axioms stable
#print axioms cut_estimate
#print axioms cutB
#print axioms cutC
#print axioms finite_bound
#print axioms converse
#print axioms separation
end Visibility
