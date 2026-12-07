/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfInteriorPositivityStep
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfPositiveTailTransfer
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorContinuousTrace
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! A quantitative forward relay in the original coordinates, from a past
physical donor ball to a later interior rectangle. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- A positive lower bound on a separated physical donor cylinder propagates
to the full later interior rectangle. The structural constant is selected
before the kernel, solution, source, and representative. The original
buffered weighted tail supplies the local tail bounds and the true closed
L² trace. -/
theorem nonnegative_solution_quantitative_lower_on_later_rectangle_of_separated_donor
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel d) (_hK : IsEllipticKernel s lower upper K)
      (u f U : SpaceTime d → ℝ),
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    IsWeakSolution s K J D u f →
    mixedLpNorm q r J D f < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (J ×ˢ B) u U →
    ∀ (J' : Set ℝ), J' ⊆ J →
      eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
        (volume.restrict J') < ∞ →
      ∀ (a b : ℝ) (x₀ y : Space d) (R : ℝ),
        0 < R → R ≤ 7 / 16 →
        b = a + R ^ (2 * s) →
        Ioo (a - R ^ (2 * s) / 2) (b + R ^ (2 * s) / 2) ⊆ J' →
        ball x₀ (32 * R / 7) ⊆ D →
        ∀ (e w c M : ℝ),
          0 < e → 0 < w → w ≤ R ^ (2 * s) / 8 →
          0 < c → 0 < M → dist y x₀ + e ≤ M →
          ball y e ⊆ (ball x₀ (16 * R / 7))ᶜ →
          (∀ᵐ z ∂volume.restrict (Ioo (a - w) (a + w) ×ˢ ball y e),
            c ≤ u z) →
          ∀ z ∈ Ioo (b - R ^ (2 * s) / 8) (b + R ^ (2 * s) / 8) ×ˢ
              ball x₀ (R / 8),
            (ENNReal.ofReal ((R / 8) ^ (2 * s)) *
              (ENNReal.ofReal (c / M ^ ((d : ℝ) + 2 * s)) * volume (ball y e)) *
              volume (Ioo (a - w) (a + w))).toReal /
                (C * R ^ (2 * s)) ≤ U z := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  obtain ⟨C, hC, hQuantitative⟩ :=
    nonnegative_solution_quantitative_lower_later_of_separated_donor
      hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K hK u f U J B D hu hF hf₀ hu₀ hU J' hJ' hW a b x₀ y R hR hR₁ hb hTime hBig e w c M he hw
    hwScale hc hM hDistance hDonor hHeight
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨hq₂, hr₂⟩ :=
    two_le_mixed_exponents_of_subcritical_gap hs hds hq hr hGap
  let k := R ^ (2 * s)
  have hk : 0 < k := Real.rpow_pos_of_pos hR _
  have hbK : b = a + k := by simpa only [k] using hb
  let t₀ := a + k / 2
  let I := Ioo (t₀ - k) (t₀ + k)
  let Rb := 32 * R / 7
  let Ra := 16 * R / 7
  let E := ball x₀ Ra
  let Eb := ball x₀ Rb
  let Jd := Ioo (a - w) (a + w)
  let Jq := Ioo (t₀ + k * (-11 / 16)) (t₀ + k * (-5 / 16))
  let Q := Ioo (t₀ + k * (3 / 8)) (t₀ + k * (5 / 8)) ×ˢ ball x₀ (R / 8)
  have hIeq : I = Ioo (a - k / 2) (b + k / 2) := by
    change Ioo (t₀ - k) (t₀ + k) = _
    rw [show t₀ - k = a - k / 2 by dsimp only [t₀]; ring,
      show t₀ + k = b + k / 2 by dsimp only [t₀]; linarith only [hbK]]
  have hIJ' : I ⊆ J' := hIeq.symm ▸ hTime
  have hIJ : I ⊆ J := hIJ'.trans hJ'
  have hIpos : t₀ - k < t₀ + k := by linarith only [hk]
  have hRb : 0 < Rb := by dsimp only [Rb]; positivity
  have hRa : 0 < Ra := by dsimp only [Ra]; positivity
  have hRa₁ : Ra ≤ 1 := by dsimp only [Ra]; linarith only [hR₁]
  have hER : E ⊆ Eb := ball_subset_ball (by dsimp only [Ra, Rb]; linarith only [hR])
  have hED : E ⊆ D := hER.trans hBig
  have hX : ‖x₀‖ ≤ 1 := by
    have h := (hBig (mem_ball_self hRb)).2
    exact (by simpa only [B, mem_ball, dist_zero_right] using h : ‖x₀‖ < 1).le
  have hMeas : AEStronglyMeasurable u
      (volume.restrict (J' ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono (Set.prod_mono hJ' le_rfl) le_rfl)
  have hTail (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
      tailTimeNorm p I s ρ x₀ u < ∞ := by
    have h := Interior.tailTimeNorm_le_uniform_weightedTailTimeNorm
      hd hs hρ hρ₁ x₀ hX p J' u hMeas
    exact ((eLpNorm_mono_measure _ (Measure.restrict_mono hIJ' le_rfl)).trans h).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW)
  have hTailE : tailTimeNorm p I s (8 * R / 7) x₀ u < ∞ :=
    hTail _ (by positivity) (by linarith only [hR, hR₁])
  have hRbHalf : Rb / 2 = Ra := by dsimp only [Rb, Ra]; ring
  have hTailB : tailTimeNorm p I s (Rb / 2) x₀ u < ∞ := by
    rw [hRbHalf]
    exact hTail Ra hRa hRa₁
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hTailP : MemLp (fun t => (tail s (Rb / 2) x₀ u t).toReal) p
      (volume.restrict I) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne')]
    rw [eLpNorm_toReal_of_lt_top _ p ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne' _ hTailB]
    exact hTailB
  have huBig := IsWeakSolution.restrict s K J I D Eb u f hu isOpen_Ioo hIJ isOpen_ball hBig
  have hFBig := (Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hBig
    hu.2.2.2.2.1).trans_lt hF
  obtain ⟨H, hH, hRep, _⟩ := Interior.publicWeak_interior_continuous_trace_exists_unique
    hd hs hs₁ hds q r hq hr hGap' x₀ Rb Ra hRb hRbHalf.le
    (by dsimp only [Rb, Ra]; linarith only [hR]) (t₀ - k) (t₀ + k) hIpos
    lower upper K hK hlower hupper u f huBig (hTailP.mono_exponent hp) hFBig
  have huE := IsWeakSolution.restrict s K J I D E u f hu isOpen_Ioo hIJ isOpen_ball hED
  have hFE := (Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hED
    hu.2.2.2.2.1).trans_lt hF
  have hfE₂ := memLp_two_of_finite_mixedLpNorm q r hq₂ hr₂ I measure_Ioo_lt_top
    E measure_ball_lt_top f huE.2.2.2.2.1 hFE
  have hfE₀ := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ hED) hf₀
  have huI₀ := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ le_rfl) hu₀
  have hQI : Q ⊆ J ×ˢ B := by
    apply Set.prod_mono
    · exact (Ioo_subset_Ioo (by linarith only [hk]) (by linarith only [hk]) :
        Ioo (t₀ + k * (3 / 8)) (t₀ + k * (5 / 8)) ⊆ I).trans hIJ
    · have hSpace : R / 8 ≤ Ra := by dsimp only [Ra]; linarith only [hR]
      exact (ball_subset_ball hSpace).trans (hED.trans inter_subset_right)
  have hQtime : Ioo (t₀ + k * (3 / 8)) (t₀ + k * (5 / 8)) =
      Ioo (b - k / 8) (b + k / 8) := by
    ext t
    simp only [mem_Ioo]
    dsimp only [t₀]
    constructor <;> intro ht <;> constructor <;>
      linarith only [ht.1, ht.2, hbK]
  have hQeq : Q = Ioo (b - k / 8) (b + k / 8) ×ˢ ball x₀ (R / 8) := by
    change Ioo (t₀ + k * (3 / 8)) (t₀ + k * (5 / 8)) ×ˢ ball x₀ (R / 8) = _
    rw [hQtime]
  have hJdmeas : MeasurableSet Jd := measurableSet_Ioo
  have hJdpos : 0 < (volume : Measure ℝ) Jd := by
    change 0 < volume (Ioo (a - w) (a + w))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hw])
  have hDonorTime : Jd ⊆ Jq := by
    apply Ioo_subset_Ioo
    · dsimp only [Jq, t₀]
      linarith only [hwScale, hk]
    · dsimp only [Jq, t₀]
      linarith only [hwScale, hk]
  have hQrep : IsContinuousRepresentativeOn Q u U :=
    continuousRepresentative_restrict hQI hU
  have hQuantified := hQuantitative t₀ x₀ R hR K hK u f U hp
    huE hfE₂ hfE₀ huI₀ hTailE hQrep H hH hRep
    Jd hJdmeas hDonorTime hJdpos y e c M he hc hM hDistance hDonor hHeight
  have hQeq' : Q = Ioo (b - R ^ (2 * s) / 8) (b + R ^ (2 * s) / 8) ×ˢ
      ball x₀ (R / 8) := by
    simpa only [k] using hQeq
  intro z hz
  have hzQ : z ∈ Q := by rw [hQeq']; exact hz
  have h := hQuantified z hzQ
  simpa only [Jd, k] using h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
