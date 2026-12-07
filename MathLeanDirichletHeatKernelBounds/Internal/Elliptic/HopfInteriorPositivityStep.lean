/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfPositiveTailTransfer
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorContinuousTrace
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! A short forward positivity step in the original coordinates and weak class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem positive_past_donor_rectangle
    {d : ℕ} {A : Set (SpaceTime d)} (hA : IsOpen A)
    (u U : SpaceTime d → ℝ) (hU : IsContinuousRepresentativeOn A u U)
    {a Ra : ℝ} {x y : Space d} (hYa : (a, y) ∈ A)
    (hSep : Ra < dist y x) (hPos : 0 < U (a, y))
    (Jp : Set ℝ) (hJp : IsOpen Jp) (hPast : a ∈ Jp) :
    ∃ (J₁ : Set ℝ) (δ c : ℝ), MeasurableSet J₁ ∧ J₁ ⊆ Jp ∧
      0 < (volume : Measure ℝ) J₁ ∧ 0 < δ ∧ 0 < c ∧
      ball y δ ⊆ (ball x Ra)ᶜ ∧
      (∀ᵐ z ∂volume.restrict (J₁ ×ˢ ball y δ), c ≤ u z) := by
  have hUc := hU.1.continuousAt (hA.mem_nhds hYa)
  let c := U (a, y) / 2
  have hc : 0 < c := half_pos hPos
  have hPosSet : U ⁻¹' Ioi c ∈ 𝓝 (a, y) :=
    hUc (Ioi_mem_nhds (half_lt_self hPos))
  have hPastSet : Jp ×ˢ (closedBall x Ra)ᶜ ∈ 𝓝 (a, y) :=
    (hJp.prod isClosed_closedBall.isOpen_compl).mem_nhds
      ⟨hPast, fun h => (not_le_of_gt hSep) (mem_closedBall.mp h)⟩
  have hNeighborhood : A ∩ (U ⁻¹' Ioi c) ∩ (Jp ×ˢ (closedBall x Ra)ᶜ) ∈ 𝓝 (a, y) :=
    inter_mem (inter_mem (hA.mem_nhds hYa) hPosSet) hPastSet
  obtain ⟨δ, hδ, hδFit⟩ := Metric.mem_nhds_iff.mp hNeighborhood
  let J₁ := Ioo (a - δ) (a + δ)
  have hRect : J₁ ×ˢ ball y δ ⊆ ball (a, y) δ := by
    intro z hz
    have ht : |z.1 - a| < δ := abs_lt.mpr (by
      have ht : a - δ < z.1 ∧ z.1 < a + δ := hz.1
      constructor <;> linarith only [ht.1, ht.2])
    exact mem_ball.mpr (by rw [Prod.dist_eq, Real.dist_eq]; exact max_lt ht (mem_ball.mp hz.2))
  have hFit : J₁ ×ˢ ball y δ ⊆ A ∩ U ⁻¹' Ioi c ∩ (Jp ×ˢ (closedBall x Ra)ᶜ) :=
    hRect.trans hδFit
  have hJ₁ : J₁ ⊆ Jp := fun t ht => (hFit (a := (t, y)) ⟨ht, mem_ball_self hδ⟩).2.1
  have hDonor : ball y δ ⊆ (ball x Ra)ᶜ := by
    intro z hz hzE
    have ha' : a ∈ J₁ := ⟨by linarith only [hδ], by linarith only [hδ]⟩
    have hzg : (a, z) ∈ J₁ ×ˢ ball y δ := ⟨ha', hz⟩
    exact (hFit hzg).2.2 (ball_subset_closedBall hzE)
  have hJ₁pos : 0 < (volume : Measure ℝ) J₁ := by
    rw [show J₁ = Ioo (a - δ) (a + δ) from rfl, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hδ])
  have hHeight : ∀ᵐ z ∂volume.restrict (J₁ ×ˢ ball y δ), c ≤ u z := by
    have hSub : J₁ ×ˢ ball y δ ⊆ A := fun _ hz => (hFit hz).1.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hU.2,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z he hz
    exact ((hFit hz).1.2 : c < U z).le.trans_eq he.symm
  exact ⟨J₁, δ, c, measurableSet_Ioo, hJ₁, hJ₁pos, hδ, hc, hDonor, hHeight⟩

-- The exact trace, tail and donor windows use distinct restriction carriers.
/-- A positive value at a separated earlier interior point yields a positive
later value in a physical interior cylinder. The original buffered weighted
tail supplies both ordinary tail norms and the true continuous L² trace. -/
theorem nonnegative_solution_positive_at_short_forward_step
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    IsWeakSolution s K J D u f →
    mixedLpNorm q r J D f < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (J ×ˢ B) u U →
    ∀ (J' : Set ℝ), J' ⊆ J →
      eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p (volume.restrict J') < ∞ →
    ∀ (a b : ℝ) (x y : Space d) (R : ℝ), 0 < R → 16 * R / 7 ≤ 1 →
      b = a + R ^ (2 * s) →
      Ioo (a - R ^ (2 * s) / 2) (b + R ^ (2 * s) / 2) ⊆ J' →
      ball x (32 * R / 7) ⊆ D → y ∈ B → 16 * R / 7 < dist y x →
      0 < U (a, y) → 0 < U (b, x) := by
  intro J B D hu hF hf₀ hu₀ hU J' hJ' hW a b x y R hR hR₁ hb hTime hBig hy hSep hPos
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨hq₂, hr₂⟩ := two_le_mixed_exponents_of_subcritical_gap hs hds hq hr hGap
  let k := R ^ (2 * s)
  have hk : 0 < k := Real.rpow_pos_of_pos hR _
  let t₀ := a + k / 2
  let I := Ioo (t₀ - k) (t₀ + k)
  let Rb := 32 * R / 7
  let Ra := 16 * R / 7
  let E := ball x Ra
  let Eb := ball x Rb
  let Jp := Ioo (t₀ + k * (-11 / 16)) (t₀ + k * (-5 / 16))
  let Q := Ioo (t₀ + k * (3 / 8)) (t₀ + k * (5 / 8)) ×ˢ ball x (R / 8)
  have hIeq : I = Ioo (a - k / 2) (b + k / 2) := by
    change Ioo (t₀ - k) (t₀ + k) = _
    rw [show t₀ - k = a - k / 2 by dsimp only [t₀]; ring,
      show t₀ + k = b + k / 2 by dsimp only [t₀]; linarith only [hb]]
  have hIJ' : I ⊆ J' := hIeq.symm ▸ hTime
  have hIJ : I ⊆ J := hIJ'.trans hJ'
  have hIpos : t₀ - k < t₀ + k := by linarith only [hk]
  have hRb : 0 < Rb := by dsimp only [Rb]; positivity
  have hRa : 0 < Ra := by dsimp only [Ra]; positivity
  have hER : E ⊆ Eb := ball_subset_ball (by dsimp only [Ra, Rb]; linarith only [hR])
  have hED : E ⊆ D := hER.trans hBig
  have hX : ‖x‖ ≤ 1 := by
    have h := (hBig (mem_ball_self hRb)).2
    exact (by simpa only [B, mem_ball, dist_zero_right] using h : ‖x‖ < 1).le
  have hMeas : AEStronglyMeasurable u (volume.restrict (J' ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono (Set.prod_mono hJ' le_rfl) le_rfl)
  have hTail (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) : tailTimeNorm p I s ρ x u < ∞ := by
    have h := Interior.tailTimeNorm_le_uniform_weightedTailTimeNorm hd hs hρ hρ₁ x hX p J' u hMeas
    exact ((eLpNorm_mono_measure _ (Measure.restrict_mono hIJ' le_rfl)).trans h).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW)
  have hTailE : tailTimeNorm p I s (8 * R / 7) x u < ∞ :=
    hTail _ (by positivity) (by linarith only [hR, hR₁])
  have hRbHalf : Rb / 2 = Ra := by dsimp only [Rb, Ra]; ring
  have hTailB : tailTimeNorm p I s (Rb / 2) x u < ∞ := by
    rw [hRbHalf]
    exact hTail Ra hRa hR₁
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hTailP : MemLp (fun t => (tail s (Rb / 2) x u t).toReal) p (volume.restrict I) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne')]
    rw [eLpNorm_toReal_of_lt_top _ p ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne' _ hTailB]
    exact hTailB
  have huBig := IsWeakSolution.restrict s K J I D Eb u f hu isOpen_Ioo hIJ isOpen_ball hBig
  have hFBig := (Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hBig
    hu.2.2.2.2.1).trans_lt hF
  obtain ⟨H, hH, hRep, _⟩ := Interior.publicWeak_interior_continuous_trace_exists_unique
    hd hs hs₁ hds q r hq hr hGap' x Rb Ra hRb hRbHalf.le
    (by dsimp only [Rb, Ra]; linarith only [hR]) (t₀ - k) (t₀ + k) hIpos
    lower upper K hK hlower hupper u f huBig (hTailP.mono_exponent hp) hFBig
  have huE := IsWeakSolution.restrict s K J I D E u f hu isOpen_Ioo hIJ isOpen_ball hED
  have hFE := (Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hED
    hu.2.2.2.2.1).trans_lt hF
  have hfE₂ := memLp_two_of_finite_mixedLpNorm q r hq₂ hr₂ I measure_Ioo_lt_top E
    measure_ball_lt_top
    f huE.2.2.2.2.1 hFE
  have hfE₀ := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ hED) hf₀
  have huI₀ := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ le_rfl) hu₀
  have hQI : Q ⊆ J ×ˢ B := by
    apply Set.prod_mono
    · exact (Ioo_subset_Ioo (by linarith only [hk]) (by linarith only [hk]) :
        Ioo (t₀ + k * (3 / 8)) (t₀ + k * (5 / 8)) ⊆ I).trans hIJ
    · have hSpace : R / 8 ≤ Ra := by dsimp only [Ra]; linarith only [hR]
      exact (ball_subset_ball hSpace).trans (hED.trans inter_subset_right)
  have hTarget : (b, x) ∈ Q := by
    refine ⟨⟨?_, ?_⟩, mem_ball_self (by positivity)⟩ <;>
      dsimp only [t₀] <;> linarith only [hb, hk]
  have hPast : a ∈ Jp := by
    change t₀ + k * (-11 / 16) < a ∧ a < t₀ + k * (-5 / 16)
    constructor <;> dsimp only [t₀] <;> linarith only [hk]
  have hPastI : Jp ⊆ I := Ioo_subset_Ioo (by linarith only [hk]) (by linarith only [hk])
  have hYa : (a, y) ∈ J ×ˢ B := ⟨hIJ (hPastI hPast), hy⟩
  have hAB : IsOpen (J ×ˢ B) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨J₁, δ, c, hJ₁m, hJ₁, hJ₁pos, hδ, hc, hDonor, hHeight⟩ :=
    positive_past_donor_rectangle hAB u U hU hYa hSep hPos Jp isOpen_Ioo hPast
  exact nonnegative_solution_positive_later_of_separated_donor hd hs hs₁ hlower hupper t₀ x hR
    K hK u f U hp huE hfE₂ hfE₀ huI₀ hTailE (continuousRepresentative_restrict hQI hU)
    H hH hRep J₁ hJ₁m hJ₁ hJ₁pos y δ c hδ hc hDonor hHeight (b, x) hTarget

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
