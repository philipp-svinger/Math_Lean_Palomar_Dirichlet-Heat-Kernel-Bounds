/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling

/-! Transport of the exact interaction and exterior regions under spatial rescaling. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- The local-energy region keeps both the active set and its original ambient witness. -/
theorem spatialPairAffine_preimage_energyInteraction
    (D U : Set (Space d)) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spatialPairAffine x₀ R hR O ⁻¹' energyInteraction D U =
      energyInteraction (spatialAffine x₀ R hR O ⁻¹' D)
        (spatialAffine x₀ R hR O ⁻¹' U) := by
  ext z
  simp only [energyInteraction, mem_preimage, mem_sdiff, mem_prod,
    mem_compl_iff]
  change ((spatialAffine x₀ R hR O z.1 ∈ U ∧
      spatialAffine x₀ R hR O z.2 ∈ U) ∧
      ¬ (spatialAffine x₀ R hR O z.1 ∉ D ∧
        spatialAffine x₀ R hR O z.2 ∉ D)) ↔ _
  tauto

private theorem spatialAffine_preimage_ball_general (x₀ x : Space d)
    (R r : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spatialAffine x₀ R hR O ⁻¹' ball x r =
      ball ((spatialAffine x₀ R hR O).symm x) (r / R) := by
  ext y
  simp only [mem_preimage, mem_ball]
  conv_lhs => rw [← (spatialAffine x₀ R hR O).apply_symm_apply x]
  rw [spatialAffine_dist, lt_div_iff₀ hR, mul_comm R]

/-- The exterior of a physical ball is precisely the exterior of its affine preimage. -/
theorem spatialAffine_preimage_ball_compl (x₀ x : Space d)
    (R r : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spatialAffine x₀ R hR O ⁻¹' (ball x r)ᶜ =
      (ball ((spatialAffine x₀ R hR O).symm x) (r / R))ᶜ := by
  rw [preimage_compl, spatialAffine_preimage_ball_general]

/-- A cutoff region for a modified tail must also be transported. -/
theorem spatialAffine_preimage_modifiedTailRegion
    (B : Set (Space d)) (x₀ x : Space d) (R r : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spatialAffine x₀ R hR O ⁻¹' (B \ ball x r) =
      (spatialAffine x₀ R hR O ⁻¹' B) \
        ball ((spatialAffine x₀ R hR O).symm x) (r / R) := by
  rw [preimage_sdiff, spatialAffine_preimage_ball_general]

/-- The quotient gains the spatial homogeneity factor before applying the pair Jacobian. -/
theorem fractionalEnergyIntegrand_spatialAffine (s : ℝ)
    (v : Space d → ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d × Space d) :
    fractionalEnergyIntegrand s (fun x => v (spatialAffine x₀ R hR O x)) z =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergyIntegrand s v (spatialPairAffine x₀ R hR O z) := by
  let S := spatialAffine x₀ R hR O
  have hp : 0 < R ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hR _
  by_cases hz : z.1 = z.2
  · simp [fractionalEnergyIntegrand, hz, spatialPairAffine]
  have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hq : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hn _
  have hd : ‖S z.1 - S z.2‖ = R * ‖z.1 - z.2‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O z.1 z.2
  change ENNReal.ofReal (((v (S z.1) - v (S z.2)) ^ 2) /
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) = _
  change _ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
    ENNReal.ofReal (((v (S z.1) - v (S z.2)) ^ 2) /
      ‖S z.1 - S z.2‖ ^ ((d : ℝ) + 2 * s))
  rw [← ENNReal.ofReal_mul hp.le, hd, Real.mul_rpow hR.le hn.le]
  congr 1
  field_simp

/-- Exact local fractional-energy scaling, retaining the ambient set `U` as its preimage. -/
theorem fractionalEnergy_spatialAffine_jacobian (s : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
      (spatialAffine x₀ R hR O ⁻¹' U)
      (fun x => v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal ((R ^ (2 * d))⁻¹) * fractionalEnergy s D U v := by
  let A := energyInteraction D U
  have hA : MeasurableSet A :=
    (hU.prod hU).diff (hD.compl.prod hD.compl)
  have hf : Measurable (fractionalEnergyIntegrand s v) :=
    measurable_fractionalEnergyIntegrand s hv
  change (∫⁻ z in energyInteraction (spatialAffine x₀ R hR O ⁻¹' D)
      (spatialAffine x₀ R hR O ⁻¹' U),
      fractionalEnergyIntegrand s
        (fun x => v (spatialAffine x₀ R hR O x)) z) = _
  rw [← spatialPairAffine_preimage_energyInteraction]
  simp_rw [fractionalEnergyIntegrand_spatialAffine s v x₀ R hR O]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [spatialPairAffine_lintegral_restrict x₀ R hR O A hA
    (fractionalEnergyIntegrand s v) hf]
  change _ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
    ENNReal.ofReal ((R ^ (2 * d))⁻¹) *
      (∫⁻ z in A, fractionalEnergyIntegrand s v z)
  ac_rfl

/-- The spatial pair Jacobian reduces the homogeneity to `R ^ (2s-d)`. -/
theorem fractionalEnergy_spatialAffine (s : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
      (spatialAffine x₀ R hR O ⁻¹' U)
      (fun x => v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ (2 * s - d)) * fractionalEnergy s D U v := by
  rw [fractionalEnergy_spatialAffine_jacobian s D U hD hU v hv x₀ R hR O]
  have hp : 0 ≤ R ^ ((d : ℝ) + 2 * s) :=
    (Real.rpow_pos_of_pos hR _).le
  rw [← ENNReal.ofReal_mul hp]
  have he : R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹ =
      R ^ (2 * s - d) := by
    rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  rw [he]

/-- Whole-space energy is the `D = U = univ` specialization. -/
theorem fractionalEnergy_full_spatialAffine (s : ℝ)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s Set.univ Set.univ
      (fun x => v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s Set.univ Set.univ v := by
  simpa only [Set.preimage_univ] using
    fractionalEnergy_spatialAffine s Set.univ Set.univ
      MeasurableSet.univ MeasurableSet.univ v hv x₀ R hR O

/-- The tail kernel scales pointwise away from the center, and both sides vanish at it. -/
theorem tailIntegrand_spatialAffine (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x y : Space d) :
    ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| /
      ‖y - x‖ ^ ((d : ℝ) + 2 * s)) =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| /
          ‖spatialAffine x₀ R hR O y - spatialAffine x₀ R hR O x‖ ^
            ((d : ℝ) + 2 * s)) := by
  let S := spatialAffine x₀ R hR O
  have hp : 0 < R ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hR _
  by_cases h : y = x
  · have hm : 0 < (d : ℝ) + 2 * s := by positivity
    simp [h, Real.zero_rpow hm.ne']
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hq : 0 < ‖y - x‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hn _
  have hd : ‖S y - S x‖ = R * ‖y - x‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O y x
  change ENNReal.ofReal (|v (S y)| / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) = _
  change _ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
    ENNReal.ofReal (|v (S y)| / ‖S y - S x‖ ^ ((d : ℝ) + 2 * s))
  rw [← ENNReal.ofReal_mul hp.le, hd, Real.mul_rpow hR.le hn.le]
  congr 1
  field_simp

/-- The exterior integral has the kernel factor and inverse spatial Jacobian. -/
theorem tailIntegral_spatialAffine_jacobian (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) (x : Space d) (r : ℝ) :
    (∫⁻ y in (ball x r)ᶜ,
      ENNReal.ofReal (|u (t, spatialAffine x₀ R hR O y)| /
        ‖y - x‖ ^ ((d : ℝ) + 2 * s))) =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal ((R ^ d)⁻¹) *
        (∫⁻ y in (ball (spatialAffine x₀ R hR O x) (R * r))ᶜ,
          ENNReal.ofReal (|u (t, y)| /
            ‖y - spatialAffine x₀ R hR O x‖ ^ ((d : ℝ) + 2 * s))) := by
  let S := spatialAffine x₀ R hR O
  let A := (ball (S x) (R * r))ᶜ
  have hA : MeasurableSet A := measurableSet_ball.compl
  have hpre : S ⁻¹' A = (ball x r)ᶜ := by
    rw [spatialAffine_preimage_ball_compl]
    simp [S, smul_smul, hR.ne']
  have hf : Measurable (fun y : Space d =>
      ENNReal.ofReal (|u (t, y)| / ‖y - S x‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  rw [← hpre]
  simp_rw [tailIntegrand_spatialAffine hd s hs (fun y => u (t, y)) x₀ R hR O x]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [spatialAffine_lintegral_restrict x₀ R hR O A hA _ hf]
  ac_rfl

/-- The radius power cancels the tail kernel homogeneity and spatial Jacobian. -/
theorem tail_spatialAffine (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) (x : Space d) (r : ℝ) (hr : 0 < r) :
    tail s r x
      (fun z => u (timeAffine t₀ R s hR z.1,
        spatialAffine x₀ R hR O z.2)) t =
      tail s (R * r) (spatialAffine x₀ R hR O x) u
        (timeAffine t₀ R s hR t) := by
  have hkernel : R ^ ((d : ℝ) + 2 * s) * (R ^ d)⁻¹ = R ^ (2 * s) := by
    rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    ring
  have hscale : ENNReal.ofReal (r ^ (2 * s)) *
      (ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal ((R ^ d)⁻¹)) =
      ENNReal.ofReal ((R * r) ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le,
      hkernel, Real.mul_rpow hR.le hr.le, mul_comm (r ^ (2 * s)) (R ^ (2 * s))]
  unfold tail
  rw [tailIntegral_spatialAffine_jacobian hd s hs u hu x₀ R hR O
    (timeAffine t₀ R s hR t) x r]
  rw [← mul_assoc, hscale]

/-- Amplitude-normalized tails have the additional factor `a⁻¹`. -/
theorem tail_spatialAffine_amplitude (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) (x : Space d) (r : ℝ) (hr : 0 < r) :
    tail s r x
      (fun z => a⁻¹ * u (timeAffine t₀ R s hR z.1,
        spatialAffine x₀ R hR O z.2)) t =
      ENNReal.ofReal a⁻¹ *
        tail s (R * r) (spatialAffine x₀ R hR O x) u
          (timeAffine t₀ R s hR t) := by
  rw [tail_smul, tail_spatialAffine hd s hs u hu t₀ x₀ R hR O t x r hr,
    abs_of_pos (inv_pos.mpr ha)]

/-- The time Lᵖ tail norm has the parabolic factor `R ^ (-2s/p)`. -/
theorem tail_time_eLpNorm_spatialAffine (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (I : Set ℝ) (hI : MeasurableSet I)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (x : Space d) (r : ℝ) (hr : 0 < r) :
    eLpNorm (fun t => tail s r x
      (fun z => u (timeAffine t₀ R s hR z.1,
        spatialAffine x₀ R hR O z.2)) t) p
      ((volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I)) =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
        eLpNorm (fun t => tail s (R * r)
          (spatialAffine x₀ R hR O x) u t) p
          ((volume : Measure ℝ).restrict I) := by
  have hF := measurable_tail_time s (R * r)
    (spatialAffine x₀ R hR O x) hu
  simp_rw [tail_spatialAffine hd s hs u hu t₀ x₀ R hR O _ x r hr]
  rw [time_eLpNorm_affine p I hI _ hF t₀ R s hR,
    timeNormFactor_eq_rpow p R s hR]

/-- Measurability of the public fractional energy of each time section. -/
theorem measurable_fractionalEnergy_time (s : ℝ)
    (D U : Set (Space d)) {u : SpaceTime d → ℝ} (hu : Measurable u) :
    Measurable (fun t => fractionalEnergy s D U (fun x => u (t, x))) := by
  let A := energyInteraction D U
  have hu₁ : Measurable (fun z : ℝ × (Space d × Space d) => u (z.1, z.2.1)) :=
    hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hu₂ : Measurable (fun z : ℝ × (Space d × Space d) => u (z.1, z.2.2)) :=
    hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hinner : Measurable (fun z : ℝ × (Space d × Space d) =>
      ENNReal.ofReal (((u (z.1, z.2.1) - u (z.1, z.2.2)) ^ 2) /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  have h := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d × Space d)).restrict A) hinner
  change Measurable (fun t => ∫⁻ z in A,
    ENNReal.ofReal (((u (t, z.1) - u (t, z.2)) ^ 2) /
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) at h
  exact h

/-- Parabolic time integration cancels `2s`, leaving the spatial factor `R ^ (-d)`. -/
theorem fractionalEnergy_time_spatialAffine (s : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
        (spatialAffine x₀ R hR O ⁻¹' U)
        (fun x => u (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) =
      ENNReal.ofReal (R ^ (-(d : ℝ))) *
        (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) := by
  have hpoint (t : ℝ) :
      fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
        (spatialAffine x₀ R hR O ⁻¹' U)
        (fun x => u (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s D U
          (fun x => u (timeAffine t₀ R s hR t, x)) := by
    exact fractionalEnergy_spatialAffine s D U hD hU _
      (hu.comp (measurable_const.prodMk measurable_id))
      x₀ R hR O
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [timeAffine_lintegral_restrict t₀ R s hR I hI _
    (measurable_fractionalEnergy_time s D U hu)]
  have hp : 0 ≤ R ^ (2 * s - d) := (Real.rpow_pos_of_pos hR _).le
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp]
  have he : R ^ (2 * s - d) * (R ^ (2 * s))⁻¹ = R ^ (-(d : ℝ)) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hR]
    congr 1
    ring
  rw [he]

/-- A scalar amplitude contributes its square to the integrated fractional energy. -/
theorem fractionalEnergy_time_spatialAffine_amplitude (s c : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
        (spatialAffine x₀ R hR O ⁻¹' U)
        (fun x => c * u (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) =
      ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (R ^ (-(d : ℝ))) *
        (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) := by
  simp_rw [fractionalEnergy_smul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [fractionalEnergy_time_spatialAffine s I hI D U hD hU u hu t₀ x₀ R hR O]
  ac_rfl

/-- The modified-tail kernel scales with its shifted exponent. -/
theorem modifiedTailIntegrand_spatialAffine (e : ℝ) (v : Space d → ℝ)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x y : Space d) :
    ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| * ‖y - x‖ ^ e) =
      ENNReal.ofReal (R ^ (-e)) *
        ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| *
          ‖spatialAffine x₀ R hR O y - spatialAffine x₀ R hR O x‖ ^ e) := by
  let S := spatialAffine x₀ R hR O
  have hp : 0 < R ^ (-e) := Real.rpow_pos_of_pos hR _
  have hd : ‖S y - S x‖ = R * ‖y - x‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O y x
  change ENNReal.ofReal (|v (S y)| * ‖y - x‖ ^ e) = _
  change _ = ENNReal.ofReal (R ^ (-e)) *
    ENNReal.ofReal (|v (S y)| * ‖S y - S x‖ ^ e)
  rw [← ENNReal.ofReal_mul hp.le, hd,
    Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_neg hR.le]
  congr 1
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hR e)]

/-- Modified tails rescale exactly when their cutoff region is transported as well. -/
theorem modifiedTail_spatialAffine (s σ : ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) (x : Space d) (r : ℝ) (hr : 0 < r) :
    modifiedTail s σ (spatialAffine x₀ R hR O ⁻¹' B) r x
      (fun z => u (timeAffine t₀ R s hR z.1,
        spatialAffine x₀ R hR O z.2)) t =
      modifiedTail s σ B (R * r) (spatialAffine x₀ R hR O x) u
        (timeAffine t₀ R s hR t) := by
  let S := spatialAffine x₀ R hR O
  let e : ℝ := -(d : ℝ) - 2 * s + σ
  let A := B \ ball (S x) (R * r)
  have hA : MeasurableSet A := hB.diff measurableSet_ball
  have hpre : S ⁻¹' A = (S ⁻¹' B) \ ball x r := by
    rw [spatialAffine_preimage_modifiedTailRegion]
    simp [S, smul_smul, hR.ne']
  have hf : Measurable (fun y : Space d =>
      ENNReal.ofReal (|u (timeAffine t₀ R s hR t, y)| *
        ‖y - S x‖ ^ e)) := by
    fun_prop
  have hkernel : R ^ (-e) * (R ^ d)⁻¹ = R ^ (2 * s - σ) := by
    rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    simp only [e]
    congr 1
    ring
  have hscale : ENNReal.ofReal (r ^ (2 * s - σ)) *
      (ENNReal.ofReal (R ^ (-e)) * ENNReal.ofReal ((R ^ d)⁻¹)) =
      ENNReal.ofReal ((R * r) ^ (2 * s - σ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le,
      hkernel, Real.mul_rpow hR.le hr.le, mul_comm (r ^ (2 * s - σ)) (R ^ (2 * s - σ))]
  unfold modifiedTail
  rw [← hpre]
  change ENNReal.ofReal (r ^ (2 * s - σ)) *
    (∫⁻ y in S ⁻¹' A,
      ENNReal.ofReal (|u (timeAffine t₀ R s hR t, S y)| * ‖y - x‖ ^ e)) = _
  have hpoint (y : Space d) :
      ENNReal.ofReal (|u (timeAffine t₀ R s hR t, S y)| * ‖y - x‖ ^ e) =
      ENNReal.ofReal (R ^ (-e)) *
        ENNReal.ofReal (|u (timeAffine t₀ R s hR t, S y)| *
          ‖S y - S x‖ ^ e) :=
    modifiedTailIntegrand_spatialAffine e
      (fun y => u (timeAffine t₀ R s hR t, y)) x₀ R hR O x y
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [spatialAffine_lintegral_restrict x₀ R hR O A hA _ hf]
  calc
    _ = (ENNReal.ofReal (r ^ (2 * s - σ)) *
          (ENNReal.ofReal (R ^ (-e)) * ENNReal.ofReal ((R ^ d)⁻¹))) *
          (∫⁻ y in A, ENNReal.ofReal
            (|u (timeAffine t₀ R s hR t, y)| * ‖y - S x‖ ^ e)) := by ac_rfl
    _ = _ := by rw [hscale]

/-- A fixed weighted-tail denominator grows at most linearly under an affine map. -/
theorem spatialAffine_weight_upper (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (y : Space d) :
    1 + ‖spatialAffine x₀ R hR O y‖ ≤
      (1 + ‖x₀‖ + R) * (1 + ‖y‖) := by
  have hnorm : ‖spatialAffine x₀ R hR O y‖ ≤ ‖x₀‖ + R * ‖y‖ := by
    calc
      _ = ‖x₀ + R • O y‖ := rfl
      _ ≤ ‖x₀‖ + ‖R • O y‖ := norm_add_le _ _
      _ = _ := by simp [norm_smul, abs_of_pos hR]
  nlinarith [mul_nonneg (show 0 ≤ 1 + ‖x₀‖ by positivity) (norm_nonneg y)]

/-- The inverse comparison supplies the other side of weighted-tail equivalence. -/
theorem spatialAffine_weight_lower (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (y : Space d) :
    1 + ‖y‖ ≤
      (1 + R⁻¹ * (1 + ‖x₀‖)) *
        (1 + ‖spatialAffine x₀ R hR O y‖) := by
  let z := spatialAffine x₀ R hR O y
  have hdist : R * ‖y‖ = ‖z - x₀‖ := by
    simp [z, spatialAffine_apply, add_sub_cancel_left, norm_smul, abs_of_pos hR]
  have hnorm : R * ‖y‖ ≤ ‖z‖ + ‖x₀‖ := by
    rw [hdist]
    exact norm_sub_le z x₀
  have hy : ‖y‖ ≤ R⁻¹ * (‖z‖ + ‖x₀‖) := by
    calc
      ‖y‖ = R⁻¹ * (R * ‖y‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hR.le)
  change 1 + ‖y‖ ≤ (1 + R⁻¹ * (1 + ‖x₀‖)) * (1 + ‖z‖)
  calc
    1 + ‖y‖ ≤ 1 + R⁻¹ * (‖z‖ + ‖x₀‖) := by linarith
    _ ≤ _ := by
      calc
        _ ≤ 1 + R⁻¹ * (‖z‖ + ‖x₀‖) +
            (R⁻¹ + (1 + R⁻¹ * ‖x₀‖) * ‖z‖) :=
          le_add_of_nonneg_right (by positivity)
        _ = _ := by ring

/-- Pointwise comparison of the fixed weighted-tail kernel after rescaling. -/
theorem weightedTailIntegrand_spatialAffine_le (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (y : Space d) :
    ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| /
      (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal ((1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| /
          (1 + ‖spatialAffine x₀ R hR O y‖) ^ ((d : ℝ) + 2 * s)) := by
  let S := spatialAffine x₀ R hR O
  let m : ℝ := (d : ℝ) + 2 * s
  let C : ℝ := 1 + ‖x₀‖ + R
  have hm : 0 < m := by dsimp [m]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hden : (1 + ‖S y‖) ^ m ≤ C ^ m * (1 + ‖y‖) ^ m := by
    calc
      _ ≤ (C * (1 + ‖y‖)) ^ m :=
        Real.rpow_le_rpow (by positivity)
          (spatialAffine_weight_upper x₀ R hR O y) hm.le
      _ = _ := Real.mul_rpow hC.le (by positivity)
  have hleft : 0 < (1 + ‖y‖) ^ m :=
    Real.rpow_pos_of_pos (by positivity) _
  have hright : 0 < (1 + ‖S y‖) ^ m :=
    Real.rpow_pos_of_pos (by positivity) _
  have hreal : |v (S y)| / (1 + ‖y‖) ^ m ≤
      C ^ m * (|v (S y)| / (1 + ‖S y‖) ^ m) := by
    calc
      _ ≤ (C ^ m * |v (S y)|) / (1 + ‖S y‖) ^ m := by
        apply (div_le_div_iff₀ hleft hright).2
        have hmul := mul_le_mul_of_nonneg_left hden (abs_nonneg (v (S y)))
        nlinarith [hmul]
      _ = _ := by ring
  calc
    _ ≤ ENNReal.ofReal (C ^ m *
        (|v (S y)| / (1 + ‖S y‖) ^ m)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC _).le]

/-- The fixed weighted-tail norm is bounded under affine pullback. -/
theorem weightedTailNorm_spatialAffine_le (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    weightedTailNorm s (fun y => v (spatialAffine x₀ R hR O y)) ≤
      ENNReal.ofReal ((R ^ d)⁻¹) *
        ENNReal.ofReal ((1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s)) *
          weightedTailNorm s v := by
  let S := spatialAffine x₀ R hR O
  let C := ENNReal.ofReal ((1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s))
  let f : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (|v z| / (1 + ‖z‖) ^ ((d : ℝ) + 2 * s))
  have hf : Measurable f := by fun_prop
  change (∫⁻ y, ENNReal.ofReal
    (|v (S y)| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) ≤ _
  calc
    _ ≤ ∫⁻ y, C * f (S y) := by
      apply lintegral_mono
      intro y
      exact weightedTailIntegrand_spatialAffine_le hd s hs v x₀ R hR O y
    _ = C * ∫⁻ y, f (S y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = C * (ENNReal.ofReal ((R ^ d)⁻¹) * ∫⁻ z, f z) := by
      have hchange := spatialAffine_lintegral_restrict x₀ R hR O Set.univ
        MeasurableSet.univ f hf
      simpa only [Measure.restrict_univ, Set.preimage_univ] using
        congrArg (fun z : ℝ≥0∞ => C * z) hchange
    _ = _ := by
      simp only [C, f, weightedTailNorm]
      ring

/-- Finite weighted tails remain finite after an affine spatial change. -/
theorem weightedTailNorm_spatialAffine_lt_top (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (v : Space d → ℝ) (hv : Measurable v)
    (hfinite : weightedTailNorm s v < ∞)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    weightedTailNorm s (fun y => v (spatialAffine x₀ R hR O y)) < ∞ := by
  apply lt_of_le_of_lt (weightedTailNorm_spatialAffine_le hd s hs v hv x₀ R hR O)
  rw [mul_assoc]
  exact ENNReal.mul_lt_top
    (ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)

/-- Reverse pointwise comparison for the fixed weighted-tail kernel. -/
theorem weightedTailIntegrand_spatialAffine_reverse_le
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (y : Space d) :
    ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| /
      (1 + ‖spatialAffine x₀ R hR O y‖) ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal ((1 + R⁻¹ * (1 + ‖x₀‖)) ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal (|v (spatialAffine x₀ R hR O y)| /
          (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
  let S := spatialAffine x₀ R hR O
  let m : ℝ := (d : ℝ) + 2 * s
  let C : ℝ := 1 + R⁻¹ * (1 + ‖x₀‖)
  have hm : 0 < m := by dsimp [m]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hden : (1 + ‖y‖) ^ m ≤ C ^ m * (1 + ‖S y‖) ^ m := by
    calc
      _ ≤ (C * (1 + ‖S y‖)) ^ m :=
        Real.rpow_le_rpow (by positivity)
          (spatialAffine_weight_lower x₀ R hR O y) hm.le
      _ = _ := Real.mul_rpow hC.le (by positivity)
  have hleft : 0 < (1 + ‖S y‖) ^ m :=
    Real.rpow_pos_of_pos (by positivity) _
  have hright : 0 < (1 + ‖y‖) ^ m :=
    Real.rpow_pos_of_pos (by positivity) _
  have hreal : |v (S y)| / (1 + ‖S y‖) ^ m ≤
      C ^ m * (|v (S y)| / (1 + ‖y‖) ^ m) := by
    calc
      _ ≤ (C ^ m * |v (S y)|) / (1 + ‖y‖) ^ m := by
        apply (div_le_div_iff₀ hleft hright).2
        have hmul := mul_le_mul_of_nonneg_left hden (abs_nonneg (v (S y)))
        nlinarith [hmul]
      _ = _ := by ring
  calc
    _ ≤ ENNReal.ofReal (C ^ m *
        (|v (S y)| / (1 + ‖y‖) ^ m)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC _).le]

/-- Two-sided weighted-tail comparison, expressed without cancelling an extended-real factor. -/
theorem weightedTailNorm_spatialAffine_reverse_le
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ENNReal.ofReal ((R ^ d)⁻¹) * weightedTailNorm s v ≤
      ENNReal.ofReal ((1 + R⁻¹ * (1 + ‖x₀‖)) ^ ((d : ℝ) + 2 * s)) *
        weightedTailNorm s
          (fun y => v (spatialAffine x₀ R hR O y)) := by
  let S := spatialAffine x₀ R hR O
  let C := ENNReal.ofReal
    ((1 + R⁻¹ * (1 + ‖x₀‖)) ^ ((d : ℝ) + 2 * s))
  let f : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (|v z| / (1 + ‖z‖) ^ ((d : ℝ) + 2 * s))
  have hf : Measurable f := by fun_prop
  have hchange := spatialAffine_lintegral_restrict x₀ R hR O Set.univ
    MeasurableSet.univ f hf
  have hchange' : (∫⁻ y, f (S y)) =
      ENNReal.ofReal ((R ^ d)⁻¹) * weightedTailNorm s v := by
    simpa only [Measure.restrict_univ, Set.preimage_univ, weightedTailNorm]
      using hchange
  rw [← hchange']
  calc
    (∫⁻ y, f (S y)) ≤ ∫⁻ y, C *
        ENNReal.ofReal (|v (S y)| /
          (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
      apply lintegral_mono
      intro y
      exact weightedTailIntegrand_spatialAffine_reverse_le hd s hs v x₀ R hR O y
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [weightedTailNorm]
      rfl

/-- Affine pullback preserves and reflects finiteness of the fixed weighted tail. -/
theorem weightedTailNorm_spatialAffine_finite_iff
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    weightedTailNorm s (fun y => v (spatialAffine x₀ R hR O y)) < ∞ ↔
      weightedTailNorm s v < ∞ := by
  constructor
  · intro hscaled
    have hbound := weightedTailNorm_spatialAffine_reverse_le hd s hs v hv x₀ R hR O
    have hfactor : ENNReal.ofReal ((R ^ d)⁻¹) ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _)))
    have hprod : ENNReal.ofReal ((R ^ d)⁻¹) * weightedTailNorm s v < ∞ :=
      lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hscaled)
    exact ENNReal.lt_top_of_mul_ne_top_right hprod.ne hfactor
  · intro hfinite
    exact weightedTailNorm_spatialAffine_lt_top hd s hs v hv hfinite x₀ R hR O

/-- The kernel appearing in the spatially rescaled bilinear form. -/
def energyFormScaledKernel (K : Kernel d) (s : ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) : Kernel d :=
  fun t x y => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
    K (timeAffine t₀ R s hR t)
      (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y)

/-- Pointwise form integrands carry both amplitudes and the kernel homogeneity. -/
theorem energyIntegrand_spatialAffine (K : Kernel d) (s cᵥ c𝓌 : ℝ)
    (v w : Space d → ℝ) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) (z : Space d × Space d) :
    energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) z =
      (cᵥ * c𝓌 * R ^ ((d : ℝ) + 2 * s)) *
        energyIntegrand K (timeAffine t₀ R s hR t) v w
          (spatialPairAffine x₀ R hR O z) := by
  simp only [energyIntegrand, energyFormScaledKernel, spatialPairAffine,
    ]
  change (cᵥ * v (spatialAffine x₀ R hR O z.1) -
      cᵥ * v (spatialAffine x₀ R hR O z.2)) *
      (c𝓌 * w (spatialAffine x₀ R hR O z.1) -
        c𝓌 * w (spatialAffine x₀ R hR O z.2)) *
      (ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        K (timeAffine t₀ R s hR t)
          (spatialAffine x₀ R hR O z.1)
          (spatialAffine x₀ R hR O z.2)).toReal =
      (cᵥ * c𝓌 * R ^ ((d : ℝ) + 2 * s)) *
        ((v (spatialAffine x₀ R hR O z.1) -
          v (spatialAffine x₀ R hR O z.2)) *
          (w (spatialAffine x₀ R hR O z.1) -
            w (spatialAffine x₀ R hR O z.2)) *
          (K (timeAffine t₀ R s hR t)
            (spatialAffine x₀ R hR O z.1)
            (spatialAffine x₀ R hR O z.2)).toReal)
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hR _).le]
  ring

/-- Form scaling only needs integrability of the physical product integrand.
This applies in particular to a finite local-energy input paired with a supported test. -/
theorem energyForm_rescale_of_integrable (K : Kernel d) (s cᵥ c𝓌 : ℝ)
    (v w : Space d → ℝ) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ)
    (hFi : Integrable (energyIntegrand K (timeAffine t₀ R s hR t) v w)
      (volume : Measure (Space d × Space d))) :
    energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) =
      cᵥ * c𝓌 * R ^ (2 * s - d) *
        energyForm K (timeAffine t₀ R s hR t) v w := by
  let P := spatialPairAffine x₀ R hR O
  let F := energyIntegrand K (timeAffine t₀ R s hR t) v w
  have hmap : Integrable F
      (Measure.map P (volume : Measure (Space d × Space d))) := by
    rw [spatialPairAffine_map_volume]
    exact hFi.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun z => F (P z))
      (volume : Measure (Space d × Space d)) :=
    (integrable_map_measure hmap.aestronglyMeasurable
      P.continuous.measurable.aemeasurable).1 hmap
  have hscaled : Integrable
      (energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)))
      (volume : Measure (Space d × Space d)) := by
    have hi := hcomp.const_mul (cᵥ * c𝓌 * R ^ ((d : ℝ) + 2 * s))
    convert hi using 1
    funext z
    exact energyIntegrand_spatialAffine K s cᵥ c𝓌 v w t₀ x₀ R hR O t z
  have hchange : (∫ z : Space d × Space d, F (P z)) =
      (R ^ (2 * d))⁻¹ * ∫ z : Space d × Space d, F z := by
    calc
      _ = ∫ z : Space d × Space d, F z
          ∂Measure.map P (volume : Measure (Space d × Space d)) :=
        (integral_map P.continuous.measurable.aemeasurable
          hmap.aestronglyMeasurable).symm
      _ = ∫ z : Space d × Space d, F z ∂
          (ENNReal.ofReal ((R ^ (2 * d))⁻¹) •
            (volume : Measure (Space d × Space d))) := by
        rw [spatialPairAffine_map_volume]
      _ = _ := by
        rw [integral_smul_measure]
        simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (pow_nonneg hR.le _)]
  have hbridgeScaled : energyForm
      (energyFormScaledKernel K s t₀ x₀ R hR O) t
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
          (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hscaled]
    rfl
  have hbridgeSource : energyForm K (timeAffine t₀ R s hR t) v w =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, F z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hFi]
    rfl
  rw [hbridgeScaled, hbridgeSource]
  simp_rw [energyIntegrand_spatialAffine K s cᵥ c𝓌 v w t₀ x₀ R hR O t]
  rw [integral_const_mul, hchange]
  have he : R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹ =
      R ^ (2 * s - d) := by
    rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  calc
    _ = (cᵥ * c𝓌) *
        (R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹) *
        ((1 / 2 : ℝ) * ∫ z : Space d × Space d, F z) := by ring
    _ = _ := by rw [he]

/-- The public bilinear form has the interaction exponent after pair transport. -/
theorem energyForm_rescale_measurable (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w)
    (hvm : Measurable v) (hwm : Measurable w)
    (cᵥ c𝓌 : ℝ) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) :
    energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) =
      cᵥ * c𝓌 * R ^ (2 * s - d) *
        energyForm K (timeAffine t₀ R s hR t) v w := by
  let P := spatialPairAffine x₀ R hR O
  let F := energyIntegrand K (timeAffine t₀ R s hR t) v w
  have hFm : Measurable F := by
    have hKm := kernel_toReal_measurable_fixedTime hK
      (timeAffine t₀ R s hR t)
    dsimp [F, energyIntegrand]
    have hv₁ : Measurable (fun z : Space d × Space d => v z.1) :=
      hvm.comp measurable_fst
    have hv₂ : Measurable (fun z : Space d × Space d => v z.2) :=
      hvm.comp measurable_snd
    have hw₁ : Measurable (fun z : Space d × Space d => w z.1) :=
      hwm.comp measurable_fst
    have hw₂ : Measurable (fun z : Space d × Space d => w z.2) :=
      hwm.comp measurable_snd
    exact ((hv₁.sub hv₂).mul (hw₁.sub hw₂)).mul hKm
  have hFi : Integrable F (volume : Measure (Space d × Space d)) :=
    energyIntegrand_integrable hd hK hlambda hLambda
      (timeAffine t₀ R s hR t) v w hv hw
  have hmap : Integrable F
      (Measure.map P (volume : Measure (Space d × Space d))) := by
    rw [spatialPairAffine_map_volume]
    exact hFi.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun z => F (P z))
      (volume : Measure (Space d × Space d)) :=
    (integrable_map_measure hFm.aestronglyMeasurable
      P.continuous.measurable.aemeasurable).1 hmap
  have hscaled : Integrable
      (energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)))
      (volume : Measure (Space d × Space d)) := by
    have hi := hcomp.const_mul (cᵥ * c𝓌 * R ^ ((d : ℝ) + 2 * s))
    convert hi using 1
    funext z
    exact energyIntegrand_spatialAffine K s cᵥ c𝓌 v w t₀ x₀ R hR O t z
  have hbridge : energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
          (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hscaled]
    rfl
  rw [hbridge, energyForm_eq_productIntegral hd hK hlambda hLambda
    (timeAffine t₀ R s hR t) v w hv hw]
  simp_rw [energyIntegrand_spatialAffine K s cᵥ c𝓌 v w t₀ x₀ R hR O t]
  rw [integral_const_mul]
  have hchange := spatialPairAffine_integral_restrict x₀ R hR O Set.univ
    MeasurableSet.univ F hFm
  have hchange' : (∫ z : Space d × Space d, F (P z)) =
      (R ^ (2 * d))⁻¹ * ∫ z : Space d × Space d, F z := by
    simpa only [Measure.restrict_univ, Set.preimage_univ] using hchange
  rw [hchange']
  have he : R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹ =
      R ^ (2 * s - d) := by
    rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  calc
    _ = (cᵥ * c𝓌) *
        (R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹) *
        ((1 / 2 : ℝ) * ∫ z : Space d × Space d, F z) := by ring
    _ = _ := by rw [he]

/-- The form identity also holds for the concrete `Hˢ` classes with only a.e. representatives. -/
theorem energyForm_rescale (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w)
    (cᵥ c𝓌 : ℝ) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) :
    energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) =
      cᵥ * c𝓌 * R ^ (2 * s - d) *
        energyForm K (timeAffine t₀ R s hR t) v w := by
  let vm := (hv.1.aestronglyMeasurable.aemeasurable).mk v
  let wm := (hw.1.aestronglyMeasurable.aemeasurable).mk w
  have hvm : Measurable vm := (hv.1.aestronglyMeasurable.aemeasurable).measurable_mk
  have hwm : Measurable wm := (hw.1.aestronglyMeasurable.aemeasurable).measurable_mk
  have hveq : v =ᵐ[(volume : Measure (Space d))] vm :=
    (hv.1.aestronglyMeasurable.aemeasurable).ae_eq_mk
  have hweq : w =ᵐ[(volume : Measure (Space d))] wm :=
    (hw.1.aestronglyMeasurable.aemeasurable).ae_eq_mk
  have hv' : MemHs s vm := by
    refine ⟨hv.1.congr_norm hvm.aestronglyMeasurable ?_, ?_⟩
    · filter_upwards [hveq] with x hx
      rw [hx]
    · rw [← fractionalEnergy_congr_ae s Set.univ Set.univ hveq]
      exact hv.2
  have hw' : MemHs s wm := by
    refine ⟨hw.1.congr_norm hwm.aestronglyMeasurable ?_, ?_⟩
    · filter_upwards [hweq] with x hx
      rw [hx]
    · rw [← fractionalEnergy_congr_ae s Set.univ Set.univ hweq]
      exact hw.2
  have hveq' :
      (fun x => cᵥ * v (spatialAffine x₀ R hR O x)) =ᵐ[volume]
        (fun x => cᵥ * vm (spatialAffine x₀ R hR O x)) := by
    have hp := spatialAffine_ae_pull x₀ R hR O Set.univ
      (ae_restrict_of_ae hveq)
    simp only [Set.preimage_univ, Measure.restrict_univ] at hp
    filter_upwards [hp] with x hx
    rw [hx]
  have hweq' :
      (fun x => c𝓌 * w (spatialAffine x₀ R hR O x)) =ᵐ[volume]
        (fun x => c𝓌 * wm (spatialAffine x₀ R hR O x)) := by
    have hp := spatialAffine_ae_pull x₀ R hR O Set.univ
      (ae_restrict_of_ae hweq)
    simp only [Set.preimage_univ, Measure.restrict_univ] at hp
    filter_upwards [hp] with x hx
    rw [hx]
  calc
    _ = energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * vm (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * wm (spatialAffine x₀ R hR O x)) :=
      energyForm_congr_ae _ t hveq' hweq'
    _ = cᵥ * c𝓌 * R ^ (2 * s - d) *
          energyForm K (timeAffine t₀ R s hR t) vm wm :=
      energyForm_rescale_measurable hd hK hlambda hLambda vm wm
        hv' hw' hvm hwm cᵥ c𝓌 t₀ x₀ R hR O t
    _ = _ := by rw [← energyForm_congr_ae K
      (timeAffine t₀ R s hR t) hveq hweq]

/-- The public form is measurable in time for measurable concrete `Hˢ` representatives. -/
theorem measurable_energyForm_time_of_measurable (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w)
    (hvm : Measurable v) (hwm : Measurable w) :
    Measurable (fun t => energyForm K t v w) := by
  have hKm : Measurable (fun z : ℝ × (Space d × Space d) =>
      (K z.1 z.2.1 z.2.2).toReal) :=
    ENNReal.measurable_toReal.comp hK.1
  have hv₁ : Measurable (fun z : ℝ × (Space d × Space d) => v z.2.1) :=
    hvm.comp (measurable_fst.comp measurable_snd)
  have hv₂ : Measurable (fun z : ℝ × (Space d × Space d) => v z.2.2) :=
    hvm.comp (measurable_snd.comp measurable_snd)
  have hw₁ : Measurable (fun z : ℝ × (Space d × Space d) => w z.2.1) :=
    hwm.comp (measurable_fst.comp measurable_snd)
  have hw₂ : Measurable (fun z : ℝ × (Space d × Space d) => w z.2.2) :=
    hwm.comp (measurable_snd.comp measurable_snd)
  have hjoint : Measurable (fun z : ℝ × (Space d × Space d) =>
      energyIntegrand K z.1 v w z.2) := by
    change Measurable (fun z : ℝ × (Space d × Space d) =>
      (v z.2.1 - v z.2.2) * (w z.2.1 - w z.2.2) *
        (K z.1 z.2.1 z.2.2).toReal)
    exact ((hv₁.sub hv₂).mul (hw₁.sub hw₂)).mul hKm
  have hproduct : Measurable (fun t =>
      ∫ z : Space d × Space d, energyIntegrand K t v w z) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hform : (fun t => energyForm K t v w) =
      (fun t => (1 / 2 : ℝ) *
        ∫ z : Space d × Space d, energyIntegrand K t v w z) := by
    funext t
    exact energyForm_eq_productIntegral hd hK hlambda hLambda t v w hv hw
  rw [hform]
  exact measurable_const.mul hproduct

/-- Time measurability is independent of the chosen `Hˢ` representatives. -/
theorem measurable_energyForm_time_ofMemHs (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w) :
    Measurable (fun t => energyForm K t v w) := by
  let vm := (hv.1.aestronglyMeasurable.aemeasurable).mk v
  let wm := (hw.1.aestronglyMeasurable.aemeasurable).mk w
  have hvm : Measurable vm := (hv.1.aestronglyMeasurable.aemeasurable).measurable_mk
  have hwm : Measurable wm := (hw.1.aestronglyMeasurable.aemeasurable).measurable_mk
  have hveq : v =ᵐ[(volume : Measure (Space d))] vm :=
    (hv.1.aestronglyMeasurable.aemeasurable).ae_eq_mk
  have hweq : w =ᵐ[(volume : Measure (Space d))] wm :=
    (hw.1.aestronglyMeasurable.aemeasurable).ae_eq_mk
  have hv' : MemHs s vm := by
    refine ⟨hv.1.congr_norm hvm.aestronglyMeasurable ?_, ?_⟩
    · filter_upwards [hveq] with x hx
      rw [hx]
    · rw [← fractionalEnergy_congr_ae s Set.univ Set.univ hveq]
      exact hv.2
  have hw' : MemHs s wm := by
    refine ⟨hw.1.congr_norm hwm.aestronglyMeasurable ?_, ?_⟩
    · filter_upwards [hweq] with x hx
      rw [hx]
    · rw [← fractionalEnergy_congr_ae s Set.univ Set.univ hweq]
      exact hw.2
  have heq : (fun t => energyForm K t v w) =
      (fun t => energyForm K t vm wm) := by
    funext t
    exact energyForm_congr_ae K t hveq hweq
  rw [heq]
  exact measurable_energyForm_time_of_measurable hd hK hlambda hLambda vm wm
    hv' hw' hvm hwm

/-- Time integration cancels the parabolic part of the form factor. -/
theorem energyForm_time_rescale (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w)
    (cᵥ c𝓌 : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫ t in timeAffine t₀ R s hR ⁻¹' I,
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (spatialAffine x₀ R hR O x))) =
      cᵥ * c𝓌 * R ^ (-(d : ℝ)) *
        (∫ t in I, energyForm K t v w) := by
  simp_rw [energyForm_rescale hd hK hlambda hLambda v w hv hw
    cᵥ c𝓌 t₀ x₀ R hR O]
  rw [integral_const_mul]
  rw [timeAffine_integral_restrict t₀ R s hR I hI _
    (measurable_energyForm_time_ofMemHs hd hK hlambda hLambda v w hv hw)]
  have he : R ^ (2 * s - d) * (R ^ (2 * s))⁻¹ = R ^ (-(d : ℝ)) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hR]
    congr 1
    ring
  calc
    _ = cᵥ * c𝓌 * (R ^ (2 * s - d) * (R ^ (2 * s))⁻¹) *
        (∫ t in I, energyForm K t v w) := by ring
    _ = _ := by rw [he]

/-- Time-dependent measurable `Hˢ` sections give a measurable public form. -/
theorem measurable_energyForm_time_sections (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : SpaceTime d → ℝ) (hvm : Measurable v) (hwm : Measurable w)
    (hv : ∀ t, MemHs s (fun x => v (t, x)))
    (hw : ∀ t, MemHs s (fun x => w (t, x))) :
    Measurable (fun t => energyForm K t
      (fun x => v (t, x)) (fun x => w (t, x))) := by
  have hKm : Measurable (fun z : ℝ × (Space d × Space d) =>
      (K z.1 z.2.1 z.2.2).toReal) :=
    ENNReal.measurable_toReal.comp hK.1
  have hv₁ : Measurable (fun z : ℝ × (Space d × Space d) =>
      v (z.1, z.2.1)) :=
    hvm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hv₂ : Measurable (fun z : ℝ × (Space d × Space d) =>
      v (z.1, z.2.2)) :=
    hvm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hw₁ : Measurable (fun z : ℝ × (Space d × Space d) =>
      w (z.1, z.2.1)) :=
    hwm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hw₂ : Measurable (fun z : ℝ × (Space d × Space d) =>
      w (z.1, z.2.2)) :=
    hwm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hjoint : Measurable (fun z : ℝ × (Space d × Space d) =>
      energyIntegrand K z.1 (fun x => v (z.1, x))
        (fun x => w (z.1, x)) z.2) := by
    change Measurable (fun z : ℝ × (Space d × Space d) =>
      (v (z.1, z.2.1) - v (z.1, z.2.2)) *
        (w (z.1, z.2.1) - w (z.1, z.2.2)) *
        (K z.1 z.2.1 z.2.2).toReal)
    exact ((hv₁.sub hv₂).mul (hw₁.sub hw₂)).mul hKm
  have hproduct : Measurable (fun t =>
      ∫ z : Space d × Space d,
        energyIntegrand K t (fun x => v (t, x))
          (fun x => w (t, x)) z) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hform : (fun t => energyForm K t
      (fun x => v (t, x)) (fun x => w (t, x))) =
      (fun t => (1 / 2 : ℝ) *
        ∫ z : Space d × Space d,
          energyIntegrand K t (fun x => v (t, x))
            (fun x => w (t, x)) z) := by
    funext t
    exact energyForm_eq_productIntegral hd hK hlambda hLambda t
      _ _ (hv t) (hw t)
  rw [hform]
  exact measurable_const.mul hproduct

/-- The integrated form factor remains `cᵥc𝓌 R⁻ᵈ` for varying spatial sections. -/
theorem energyForm_time_rescale_sections (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (v w : SpaceTime d → ℝ) (hvm : Measurable v) (hwm : Measurable w)
    (hv : ∀ t, MemHs s (fun x => v (t, x)))
    (hw : ∀ t, MemHs s (fun x => w (t, x)))
    (cᵥ c𝓌 : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫ t in timeAffine t₀ R s hR ⁻¹' I,
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) =
      cᵥ * c𝓌 * R ^ (-(d : ℝ)) *
        (∫ t in I, energyForm K t
          (fun x => v (t, x)) (fun x => w (t, x))) := by
  have hpoint (t : ℝ) :
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x)) =
      cᵥ * c𝓌 * R ^ (2 * s - d) *
        energyForm K (timeAffine t₀ R s hR t)
          (fun x => v (timeAffine t₀ R s hR t, x))
          (fun x => w (timeAffine t₀ R s hR t, x)) :=
    energyForm_rescale hd hK hlambda hLambda _ _
      (hv _) (hw _) cᵥ c𝓌 t₀ x₀ R hR O t
  simp_rw [hpoint]
  rw [integral_const_mul]
  rw [timeAffine_integral_restrict t₀ R s hR I hI _
    (measurable_energyForm_time_sections hd hK hlambda hLambda
      v w hvm hwm hv hw)]
  have he : R ^ (2 * s - d) * (R ^ (2 * s))⁻¹ = R ^ (-(d : ℝ)) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hR]
    congr 1
    ring
  calc
    _ = cᵥ * c𝓌 * (R ^ (2 * s - d) * (R ^ (2 * s))⁻¹) *
        (∫ t in I, energyForm K t
          (fun x => v (t, x)) (fun x => w (t, x))) := by ring
    _ = _ := by rw [he]

/-- Transport an integrable time pairing, including its integrability certificate.
The spatial assumption permits local-energy data paired with a supported test;
neither global `Hˢ` membership nor pointwise measurable representatives are needed. -/
theorem energyForm_time_rescale_of_integrable (K : Kernel d) (s cᵥ c𝓌 : ℝ)
    (v w : ℝ → Space d → ℝ)
    (hspace : ∀ t, Integrable (energyIntegrand K t (v t) (w t))
      (volume : Measure (Space d × Space d)))
    (I : Set ℝ) (hI : MeasurableSet I)
    (htime : IntegrableOn (fun t => energyForm K t (v t) (w t)) I volume)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let F := fun t =>
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (timeAffine t₀ R s hR t) (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (timeAffine t₀ R s hR t) (spatialAffine x₀ R hR O x))
    IntegrableOn F (timeAffine t₀ R s hR ⁻¹' I) volume ∧
      (∫ t in timeAffine t₀ R s hR ⁻¹' I, F t) =
        cᵥ * c𝓌 * R ^ (-(d : ℝ)) *
          (∫ t in I, energyForm K t (v t) (w t)) := by
  let T := timeAffine t₀ R s hR
  let G := fun t => energyForm K t (v t) (w t)
  have hmap : Integrable G
      (Measure.map T ((volume : Measure ℝ).restrict (T ⁻¹' I))) := by
    rw [timeAffine_map_restrict t₀ R s hR I hI]
    exact htime.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun t => G (T t))
      ((volume : Measure ℝ).restrict (T ⁻¹' I)) :=
    (integrable_map_measure hmap.aestronglyMeasurable
      T.continuous.measurable.aemeasurable).1 hmap
  have hpoint (t : ℝ) := energyForm_rescale_of_integrable K s cᵥ c𝓌
    (v (T t)) (w (T t)) t₀ x₀ R hR O t (hspace (T t))
  dsimp only [T] at hpoint
  simp_rw [hpoint]
  refine ⟨hcomp.const_mul _, ?_⟩
  have hchange : (∫ t in T ⁻¹' I, G (T t)) =
      (R ^ (2 * s))⁻¹ * ∫ t in I, G t := by
    rw [← integral_map T.continuous.measurable.aemeasurable
      hmap.aestronglyMeasurable, timeAffine_map_restrict t₀ R s hR I hI,
      integral_smul_measure]
    simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (Real.rpow_pos_of_pos hR _).le]
  change (∫ t in T ⁻¹' I, (cᵥ * c𝓌 * R ^ (2 * s - d)) * G (T t)) = _
  rw [integral_const_mul, hchange]
  have he : R ^ (2 * s - d) * (R ^ (2 * s))⁻¹ = R ^ (-(d : ℝ)) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hR]
    congr 1
    ring
  calc
    _ = cᵥ * c𝓌 * (R ^ (2 * s - d) * (R ^ (2 * s))⁻¹) *
        (∫ t in I, G t) := by ring
    _ = _ := by rw [he]

end MathLeanDirichletHeatKernelBounds.Internal
