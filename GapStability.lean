import Gap

/-! A uniform certificate for imperfect simulations.
The block length and sizes of both latent alphabets need no common bound. -/
noncomputable section
open GeoEntropy GeoEntropy.Roof Real Filter Topology
namespace TwoScale

theorem h_cont : Continuous h := by
  have e : h = fun x : ℝ =>
      (-(x * log x) - (1-x) * log (1-x)) / log 2 := by
    funext x
    unfold h
    ring
  rw [e]
  exact (continuous_mul_log.neg.sub
    (continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const _

theorem Lpos : 0 < L := div_pos l3 lp

/-- Pointwise stability. On the limiting axes the two supporting lines
    meet at 2. Away from the axes the penalty is proportional to ac. -/
theorem robust {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧
      ∀ a c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ c → c ≤ 1 →
        h a + 2 * h c ≤ 2 - a * L + η + M * (a*c) := by
  let g := fun x : ℝ => h x + x * L
  have cg : Continuous g := h_cont.add (continuous_id.mul continuous_const)
  have ch : Continuous (fun x => 2 * h x) := continuous_const.mul h_cont
  obtain ⟨δ,hδ,sm⟩ := Metric.eventually_nhds_iff.mp
    ((cg.continuousAt.eventually (gt_mem_nhds
      (show g 0 < η by simpa [g,hZero] using hη))).and
      (ch.continuousAt.eventually (gt_mem_nhds
        (show 2 * h 0 < η by simpa [hZero] using hη))))
  let M := 2/(δ*δ)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro a c ha ha' hc hc'
  have pos := mul_nonneg hm.le (mul_nonneg ha hc)
  have ka := atThreeQuarters ha ha'
  have kc := atHalf hc hc'
  by_cases sa : a < δ
  · have b := (sm (y := a) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ha]; exact sa)).1
    change h a + a * L < η at b
    linarith
  by_cases sc : c < δ
  · have b := (sm (y := c) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hc]; exact sc)).2
    linarith
  have big : 2 ≤ M * (a*c) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_of_not_gt sa) (le_of_not_gt sc) hδ.le ha) hm.le)
    exact le_of_eq (div_mul_cancel₀ _ (mul_pos hδ hδ).ne').symm
  linarith

/-- A and B are conditionally independent given the finer seed tuple.
    Conditional disagreement is a convex combination of d and 1-d. -/
theorem mismatch {d b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    min d (1-d) ≤ d * (1-b) + (1-d) * b := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left d (1-d)) (sub_nonneg.mpr hb')
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right d (1-d)) hb
  linarith

theorem copy_stability {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧
      ∀ d b : ℝ, 0 ≤ d → d ≤ 1 → 0 ≤ b → b ≤ 1 →
        h d ≤ η + M * (d * (1-b) + (1-d) * b) := by
  obtain ⟨δ,hδ,sm⟩ := Metric.eventually_nhds_iff.mp
    (h_cont.continuousAt.eventually (gt_mem_nhds
      (show h 0 < η by simpa [hZero] using hη)))
  refine ⟨δ⁻¹,by positivity,?_⟩
  intro d b hd hd' hb hb'
  let x := min d (1-d)
  have hx : 0 ≤ x := le_min hd (sub_nonneg.mpr hd')
  have he : h d = h x := by unfold x; rcases min_choice d (1-d) with he|he <;> rw [he]; exact (hFlip _).symm
  have hx' := mismatch (d := d) hb hb'
  by_cases hsmall : x < δ
  · have lo : h x < η := sm (y := x) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]; exact hsmall)
    have nn := mul_nonneg (inv_pos.mpr hδ).le (hx.trans hx')
    linarith
  have high := mul_le_mul_of_nonneg_left ((le_of_not_gt hsmall).trans hx') (inv_pos.mpr hδ).le
  rw [inv_mul_cancel₀ hδ.ne'] at high
  linarith [atHalf hd hd']

/-- Normalized entropy data. The averaging index is a uniform time coordinate
and a sample of the seed tuple. a,c condition on the long tuple, d,b on
the tuple of all shared seeds. -/
structure Summary where
  I : Type
  [fin : Fintype I]
  w : Roof.Dist I
  a : I → ℝ
  c : I → ℝ
  d : I → ℝ
  b : I → ℝ
  pa : ∀ i, a i ∈ Set.Icc (0:ℝ) 1
  pc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1
  pd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1
  pb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1
  acEntropy : ℝ
  base : ℝ
  shared : ℝ
  long : ℝ

attribute [instance] Summary.fin

namespace Summary
variable (z : Summary)
def avg (f : z.I → ℝ) := ∑ i, z.w.q i * f i
def cost := z.base + z.shared + z.long

/-- These are the three Shannon coding bounds used in the converse. -/
structure Accounting : Prop where
  base : z.acEntropy ≤ z.base
  coarse : z.acEntropy ≤ z.long + z.avg (fun i => h (z.a i) + h (z.c i))
  fine : z.acEntropy ≤ z.shared + z.avg (fun i => h (z.d i) + h (z.c i))

/-- One tolerance dominates the four discrepancies. -/
structure Errors (ε : ℝ) : Prop where
  entropy : H (Roof.dist P) - ε ≤ z.acEntropy
  a : 1/2 - ε ≤ z.avg z.a
  forbidden : z.avg (fun i => z.a i * z.c i) ≤ ε
  copies : z.avg (fun i => z.d i * (1-z.b i) + (1-z.d i) * z.b i) ≤ ε

theorem avg_mono {f g : z.I → ℝ} (h : ∀ i, f i ≤ g i) : z.avg f ≤ z.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (z.w.nn _)

theorem avg_add (f g : z.I → ℝ) :
    z.avg (fun i => f i + g i) = z.avg f + z.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (f g : z.I → ℝ) :
    z.avg (fun i => f i - g i) = z.avg f - z.avg g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_const (k : ℝ) : z.avg (fun _ => k) = k := by
  rw [avg,← Finset.sum_mul,z.w.total,one_mul]

theorem avg_scale (k : ℝ) (f : z.I → ℝ) :
    z.avg (fun i => k * f i) = k * z.avg f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Summary

/-- The constant depends on the accuracy target only, not on the block. -/
theorem uniform_converse {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Summary) (ε : ℝ), z.Accounting → z.Errors ε →
      2*L - 2*η - K*ε ≤ z.cost := by
  obtain ⟨M,hM,r⟩ := robust hη
  obtain ⟨N,hN,s⟩ := copy_stability hη
  refine ⟨3 + L + M + N,by linarith [Lpos],?_⟩
  intro z ε acc e
  have b₁ : z.avg (fun i => h (z.a i) + 2 * h (z.c i)) ≤
      z.avg (fun i => 2 - L * z.a i + η + M * (z.a i * z.c i)) := by
    apply z.avg_mono
    intro i
    rw [mul_comm L]
    exact r _ _ (z.pa i).1 (z.pa i).2 (z.pc i).1 (z.pc i).2
  have b₂ : z.avg (fun i => h (z.d i)) ≤
      z.avg (fun i => η + N * (z.d i * (1-z.b i) + (1-z.d i) * z.b i)) :=
    z.avg_mono (fun i => s _ _ (z.pd i).1 (z.pd i).2 (z.pb i).1 (z.pb i).2)
  rw [z.avg_add,z.avg_scale,z.avg_add,z.avg_add,z.avg_sub,z.avg_const 2,
    z.avg_scale L,z.avg_const η,z.avg_scale M] at b₁
  rw [z.avg_add,z.avg_const η,z.avg_scale N] at b₂
  have hc := acc.coarse
  have hf := acc.fine
  rw [z.avg_add] at hc hf
  have ent := e.entropy
  rw [totalH] at ent
  unfold Summary.cost
  linarith only [ent,acc.base,hc,hf,b₁,b₂,mul_le_mul_of_nonneg_left e.forbidden hM.le,
    mul_le_mul_of_nonneg_left e.copies hN.le,mul_le_mul_of_nonneg_left e.a Lpos.le]

/-- No convergence of the prices themselves is needed. -/
theorem asymptotic_converse (z : ℕ → Summary) (ε : ℕ → ℝ)
    (ha : ∀ m, (z m).Accounting) (he : ∀ m, (z m).Errors (ε m))
    (ht : Tendsto ε atTop (𝓝 0)) {t : ℝ} (hlt : t < 2*L) :
    ∀ᶠ m in atTop, t < (z m).cost := by
  let η := (2*L - t) / 4
  have hp : 0 < η := by unfold η; linarith
  obtain ⟨K,hK,h⟩ := uniform_converse hp
  have hs : Tendsto (fun m => K * ε m) atTop (𝓝 0) := by
    simpa using ht.const_mul K
  filter_upwards [hs.eventually (gt_mem_nhds hp)] with m hm
  have bound := h (z m) (ε m) (ha m) (he m)
  dsimp [η] at bound hm
  linarith

theorem strict_asymptotic (z : ℕ → Summary) (ε : ℕ → ℝ)
    (ha : ∀ m, (z m).Accounting) (he : ∀ m, (z m).Errors (ε m))
    (ht : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ m in atTop, geometric linePrice X P + (2*L-3)/2 < (z m).cost := by
  apply asymptotic_converse z ε ha he ht
  rw [oldValue]
  linarith [strict]

#print axioms robust
#print axioms uniform_converse
#print axioms asymptotic_converse
#print axioms strict_asymptotic
end TwoScale
