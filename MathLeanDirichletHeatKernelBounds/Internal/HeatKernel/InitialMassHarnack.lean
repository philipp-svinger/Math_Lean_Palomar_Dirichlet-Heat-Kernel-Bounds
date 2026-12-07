/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1WeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! An initial mass window supplies one fitted weak Harnack step without using
a solution at any time before its actual start. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Interior
open scoped ENNReal

/-- A short-time mass bound on the quarter ball propagates to the closed top
at elapsed time (3 R^{2s}/2). The parent begins at the actual initial time,
and its continuation is used only to fit the future Harnack window. -/
theorem publicWeak_physical_small_time_mass_to_closed_pointwise_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a R : ℝ), 0 < R →
      let p := R ^ (2 * s)
      let b := a + (3 / 2) * p
      let I := Ioo a (a + 2 * p)
      ∀ (Ω : Set (Space d)) (x : Space d), ball x (16 * R / 7) ⊆ Ω →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (v w : SpaceTime d → ℝ),
        IsWeakSolution s K I (ball x (16 * R / 7)) v 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d))),
          0 ≤ v z) →
        tailTimeNorm ∞ I s (8 * R / 7) x v < ∞ →
        ContinuousOn w (Ioc a b ×ˢ Ω) →
        w =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] v →
        ∀ m : ℝ, 0 < m →
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a (a + δ * p)),
            m * R ^ d ≤ ∫ z in ball x (R / 4), v (t, z)) →
          ∀ y ∈ ball x (3 * R / 8), c * m ≤ w (b, y) := by
  let θ := 1 - δ / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith only [hδ1]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith only [hδ0]
  obtain ⟨C, hC, hWH⟩ := publicWeak_physical_l1_weak_harnack_at_radii_exists
    hd hs hs₁ hlower hupper θ (3 / 4) (7 / 8) hθ0 hθ1
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨δ / (4 * C), div_pos hδ0 (mul_pos (by norm_num) hC), ?_⟩
  intro a R hR p b I Ω x hBall K hK v w hv hPos hTail hw hEq m hm hMass
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hδp : 0 < δ * p := mul_pos hδ0 hp
  have hδlt : δ * p < p := by simpa only [one_mul] using mul_lt_mul_of_pos_right hδ1 hp
  let t₀ := a + p
  have hParent : Ioo (t₀ - p) (t₀ + p) = I := by
    dsimp only [t₀, I]
    rw [add_sub_cancel_right, show a + p + p = a + 2 * p by ring]
  have hv' : IsWeakSolution s K (Ioo (t₀ - p) (t₀ + p)) (ball x (16 * R / 7)) v 0 := by
    rwa [hParent]
  have hWH' := hWH t₀ x R hR K hK v hv' ∞ (by simp)
    (by rwa [hParent]) (by rwa [hParent])
  let J := Ioo (a + δ * p / 4) (a + δ * p / 2)
  let B0 := ball x (R / 4)
  let Q₀ := J ×ˢ B0
  let Qp := Ioo (t₀ + p * (-1 / 2 - θ / 2)) (t₀ + p * (-1 / 2 + θ / 2)) ×ˢ
    ball x (R * θ / 2)
  let Qf := Ioo (t₀ + p * (1 / 2 - (3 / 4) / 2))
      (t₀ + p * (1 / 2 + (3 / 4) / 2)) ×ˢ ball x (R * (3 / 4) / 2)
  have hJ : J ⊆ Ioo a (a + δ * p) := Ioo_subset_Ioo
    (by linarith only [hδp])
    (by linarith only [hδp])
  have hPastLeft : t₀ + p * (-1 / 2 - θ / 2) = a + δ * p / 4 := by
    dsimp only [t₀, θ]; ring
  have hPastRight : t₀ + p * (-1 / 2 + θ / 2) = a + p - δ * p / 4 := by
    dsimp only [t₀, θ]; ring
  have hQ0p : Q₀ ⊆ Qp := Set.prod_mono
    (by rw [hPastLeft, hPastRight]; exact Ioo_subset_Ioo le_rfl (by linarith only [hδlt, hp]))
    (ball_subset_ball (by
      have h := mul_lt_mul_of_pos_right hδ1 hR
      dsimp only [θ]
      nlinarith only [h]))
  have hQ0parent : Q₀ ⊆ I ×ˢ (univ : Set (Space d)) :=
    Set.prod_mono (hJ.trans (Ioo_subset_Ioo le_rfl (by linarith only [hδlt, hp])))
      (subset_univ _)
  have hQ0meas : AEStronglyMeasurable v (volume.restrict Q₀) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hQ0parent)
  have hQnorm : eLpNorm v 1 (volume.restrict Q₀) ≤ eLpNorm v 1 (volume.restrict Qp) :=
    eLpNorm_mono_measure v (Measure.restrict_mono_set _ hQ0p)
  have hQ0mem : MemLp v 1 (volume.restrict Q₀) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)).2 (hQnorm.trans_lt hWH'.1)
  have hQint := memLp_one_iff_integrable.mp hQ0mem
  have hQpos : ∀ᵐ z ∂volume.restrict Q₀, 0 ≤ v z :=
    ae_restrict_of_ae_restrict_of_subset hQ0parent hPos
  have hNormEq : eLpNorm v 1 (volume.restrict Q₀) = ENNReal.ofReal (∫ z in Q₀, v z) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hQ0meas, ofReal_integral_eq_lintegral_ofReal hQint hQpos]
    exact lintegral_congr_ae (hQpos.mono fun _ hz => Real.eNorm_eq_ofReal hz)
  have hQint' : Integrable v ((volume.restrict J).prod (volume.restrict B0)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hQint
  have hJvol : (volume : Measure ℝ) J = ENNReal.ofReal (δ * p / 4) := by
    dsimp only [J]
    rw [Real.volume_Ioo]
    congr 1
    ring
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    isFiniteMeasure_restrict.mpr (hJvol.trans_ne ENNReal.ofReal_ne_top)
  have hMassInt := integral_mono_ae (integrable_const (m * R ^ d))
    hQint'.integral_prod_left (ae_restrict_of_ae_restrict_of_subset hJ hMass)
  have hLower : (δ / 4 * m) * R ^ ((d : ℝ) + 2 * s) ≤ ∫ z in Q₀, v z := by
    have hpScale : R ^ ((d : ℝ) + 2 * s) = R ^ d * p := by
      rw [Real.rpow_add hR, Real.rpow_natCast]
    change _ ≤ ∫ z in J ×ˢ B0, v z
    rw [spacetime_restrict_eq_prod, integral_prod _ hQint']
    calc
      _ = (∫ _t in J, m * R ^ d) := by
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
          hJvol, ENNReal.toReal_ofReal (by positivity), hpScale]
        ring
      _ ≤ _ := hMassInt
  have hLowerEN : ENNReal.ofReal ((δ / 4 * m) * R ^ ((d : ℝ) + 2 * s)) ≤
      eLpNorm v 1 (volume.restrict Qp) := by
    rw [hNormEq] at hQnorm
    exact (ENNReal.ofReal_le_ofReal hLower).trans hQnorm
  let L := Ioo (b - p / 8) b ×ˢ ball x (3 * R / 8)
  have hFutureLeft : t₀ + p * (1 / 2 - (3 / 4) / 2) = b - 3 * p / 8 := by
    dsimp only [t₀, b]; ring
  have hFutureRight : t₀ + p * (1 / 2 + (3 / 4) / 2) = b + 3 * p / 8 := by
    dsimp only [t₀, b]; ring
  have hLf : L ⊆ Qf := by
    dsimp only [L, Qf]
    rw [hFutureLeft, hFutureRight]
    exact Set.prod_mono
      (Ioo_subset_Ioo (by linarith only [hp]) (by linarith only [hp]))
      (ball_subset_ball (by ring_nf; exact le_rfl))
  have hLΩ : L ⊆ Ioo a b ×ˢ Ω :=
    Set.prod_mono (Ioo_subset_Ioo (by change a ≤ a + 3 / 2 * p - p / 8; linarith only [hp]) le_rfl)
      ((ball_subset_ball (by linarith only [hR])).trans hBall)
  have hLparent : L ⊆ I ×ˢ (univ : Set (Space d)) :=
    hLΩ.trans (Set.prod_mono (Ioo_subset_Ioo le_rfl (by
      change a + 3 / 2 * p ≤ a + 2 * p
      linarith only [hp]))
      (subset_univ _))
  have hLeAE : ∀ᵐ z ∂volume.restrict L, δ / (4 * C) * m ≤ w z := by
    have hF : ∀ᵐ z ∂volume.restrict Qf,
        eLpNorm v 1 (volume.restrict Qp) ≤ ENNReal.ofReal (C * R ^ ((d : ℝ) + 2 * s) * v z) :=
      hWH'.2
    have hLEq := ae_restrict_of_ae_restrict_of_subset
      (hLΩ.trans (Set.prod_mono Subset.rfl (subset_univ Ω))) hEq
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hLf hF,
      ae_restrict_of_ae_restrict_of_subset hLparent hPos, hLEq] with z hz hPosz hEqz
    let A := R ^ ((d : ℝ) + 2 * s)
    have hA : 0 < A := Real.rpow_pos_of_pos hR _
    have hReal : (δ / 4 * m) * A ≤ C * A * v z :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le hA.le) hPosz)).mp
        (hLowerEN.trans hz)
    have hNum : δ / 4 * m ≤ v z * C :=
      (le_of_mul_le_mul_right (hReal.trans_eq (by ring)) hA)
    rw [hEqz, show δ / (4 * C) * m = (δ / 4 * m) / C by field_simp]
    exact (div_le_iff₀ hC).mpr hNum
  have hLw : L ⊆ Ioc a b ×ˢ Ω :=
    hLΩ.trans (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hLe : ∀ z ∈ L, δ / (4 * C) * m ≤ w z :=
    leOn_of_ae_le_continuousOn volume (isOpen_Ioo.prod isOpen_ball) continuousOn_const
      (hw.mono hLw) hLeAE
  intro y hy
  have hClosure : (b, y) ∈ closure L := by
    change (b, y) ∈ closure (Ioo (b - p / 8) b ×ˢ ball x (3 * R / 8))
    rw [closure_prod_eq, closure_Ioo (sub_lt_self _ (by positivity : 0 < p / 8)).ne]
    exact ⟨⟨sub_le_self _ (by positivity), le_rfl⟩, subset_closure hy⟩
  have hEnd : (b, y) ∈ Ioc a b ×ˢ Ω :=
    ⟨⟨by dsimp only [b]; linarith only [hp], le_rfl⟩,
      hBall ((ball_subset_ball (by linarith only [hR])) hy)⟩
  exact ContinuousWithinAt.closure_le hClosure continuousWithinAt_const
    ((hw (b, y) hEnd).mono hLw) hLe

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
