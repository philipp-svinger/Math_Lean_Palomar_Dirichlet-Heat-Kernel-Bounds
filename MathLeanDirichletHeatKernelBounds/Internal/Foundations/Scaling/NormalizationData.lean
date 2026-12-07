/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.TimeMargins

/-! Normalized data for parabolic changes of variables. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.NormalizationData

open MeasureTheory Set Metric
open scoped ENNReal

/-- One scale supplies the enlarged-cylinder and additional Hardy time margins
at every smaller positive radius, for all centers in the public half cylinder. -/
theorem admissible_normalization_radius {d : ℕ} (s : ℝ) (hs : 0 < s) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
      R ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) ∧
      ∀ z ∈ cylinder s (univ : Set (Space d)) (1 / 2 : ℝ),
        centeredCylinder s univ z.1 z.2 (8 * R) ⊆ cylinder s univ 1 := by
  obtain ⟨Ru, hRu, hxu, htu⟩ := unit_cylinder_radius_exists s hs
  obtain ⟨Rh, hRh, hth⟩ := hardy_time_radius_exists s hs
  refine ⟨min 1 (min Ru Rh), lt_min zero_lt_one (lt_min hRu hRh),
    min_le_left _ _, ?_⟩
  intro R hR hsmall
  have hRu' : R ≤ Ru := (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hRh' : R ≤ Rh := (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨(Real.rpow_le_rpow hR.le hRh' (by positivity)).trans_lt hth, ?_⟩
  intro z hz
  apply eight_radius_cylinder_subset_unit s z.1 z.2 R hz
  · linarith
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : 8 * R ≤ 8 * Ru)
      (by positivity)).trans_lt htu

/-- Normalization transports the public tested equation and preserves ellipticity,
while its actual simultaneous-shift modulus decreases by R^σ. -/
theorem normalized_solution_and_coefficients {d : ℕ} {s σ «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hσ : 0 < σ)
    (K : Kernel d) (I : Set ℝ) (D : Set (Space d)) (A : Set (SpaceTime d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (hK : IsEllipticKernel s «λ» Λ K) (hH : IsHolderKernelOn s σ Λ A K)
    (hΛ : 0 ≤ Λ) (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (timeAffine t₀ R s hR ⁻¹' I) (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z))
      (fun z => (R ^ (2 * s) / a) * f (spacetimeAffine t₀ x₀ R s hR O z)) ∧
    IsEllipticKernel s «λ» Λ (rescaleKernel K s t₀ x₀ R hR O) ∧
    IsHolderKernelOn s σ (Λ * R ^ σ)
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A) (rescaleKernel K s t₀ x₀ R hR O) ∧
    Λ * R ^ σ ≤ Λ := by
  refine ⟨IsWeakSolution.rescale hd s hs K I D u f h t₀ x₀ R a hR ha O,
    IsEllipticKernel.rescale hK t₀ x₀ R hR O, ?_,
    mul_le_of_le_one_right hΛ (Real.rpow_le_one hR.le hR1 hσ.le)⟩
  intro t x y hx hy hxy τ hτ b hb
  exact rescaleKernel_holder_shift hH hs hR hR1 t₀ x₀ O t x y hx hy hxy τ hτ b hb

/-- The same normalized public solution has exact mixed data and forcing norms
and exact corresponding tails. Exponents may be infinite, and finite forcing
remains finite. Measurability here is the concrete norm ledger's hypothesis. -/
theorem normalized_solution_norms_and_tails {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (hu : Measurable u) (hf : Measurable f) (q r : ℝ≥0∞)
    (hfn : mixedLpNorm q r I D f < ∞)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let Ir := timeAffine t₀ R s hR ⁻¹' I
    let Dr := spatialAffine x₀ R hR O ⁻¹' D
    let ur := fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)
    let fr := fun z => (R ^ (2 * s) / a) * f (spacetimeAffine t₀ x₀ R s hR O z)
    IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O) Ir Dr ur fr ∧
    mixedLpNorm q r Ir Dr ur = ENNReal.ofReal a⁻¹ *
      (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
        ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) * mixedLpNorm q r I D u ∧
    mixedLpNorm q r Ir Dr fr = ENNReal.ofReal (R ^ (2 * s) / a) *
      (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
        ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) * mixedLpNorm q r I D f ∧
    mixedLpNorm q r Ir Dr fr < ∞ ∧
    (∀ (t : ℝ) (x : Space d) (ρ : ℝ), 0 < ρ →
      tail s ρ x ur t = ENNReal.ofReal a⁻¹ *
        tail s (R * ρ) (spatialAffine x₀ R hR O x) u (timeAffine t₀ R s hR t)) ∧
    (∀ (p : ℝ≥0∞) (x : Space d) (ρ : ℝ), 0 < ρ →
      eLpNorm (tail s ρ x ur) p ((volume : Measure ℝ).restrict Ir) =
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
          eLpNorm (tail s (R * ρ) (spatialAffine x₀ R hR O x) u) p
            ((volume : Measure ℝ).restrict I)) := by
  dsimp only
  have hI := h.1.measurableSet
  have hD := h.2.1.measurableSet
  have hforce := mixedLpNorm_rescaled_forcing_rpow q r I D hI hD f hf
    t₀ x₀ R s a hR ha O
  refine ⟨IsWeakSolution.rescale hd s hs K I D u f h t₀ x₀ R a hR ha O,
    mixedLpNorm_rescaled_data_rpow q r I D hI hD u hu t₀ x₀ R s a hR ha O,
    hforce, ?_, ?_, ?_⟩
  · change mixedLpNorm q r _ _ (fun z => (R ^ (2 * s) / a) *
      f (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) < ∞
    rw [hforce]
    exact ENNReal.mul_lt_top (by finiteness) hfn
  · intro t x ρ hρ
    exact tail_spatialAffine_amplitude hd s hs u hu t₀ x₀ R a hR ha O t x ρ hρ
  · intro p x ρ hρ
    change eLpNorm (fun t => tail s ρ x
      (fun z => a⁻¹ * u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) t)
      p _ = _
    simp_rw [tail_smul, abs_of_pos (inv_pos.mpr ha)]
    rw [eLpNorm_ennreal_const_mul _ p _ ENNReal.ofReal_ne_top _
      ((measurable_tail_time s ρ x (by fun_prop)).aestronglyMeasurable)]
    rw [tail_time_eLpNorm_spatialAffine hd s hs p I hI u hu t₀ x₀ R hR O x ρ hρ]
    exact (mul_assoc _ _ _).symm

/-- Normalization at each admissible center preserves the weak equation and leaves both time and
spatial margins. -/
theorem admissible_public_normalization {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ ∀ (R : ℝ) (hR : 0 < R), R ≤ R₀ →
      ∀ z ∈ cylinder s (univ : Set (Space d)) (1 / 2 : ℝ),
      ∀ (a : ℝ), 0 < a → ∀ O : Space d ≃ₗᵢ[ℝ] Space d,
      centeredCylinder s univ z.1 z.2 (8 * R) ⊆ cylinder s univ 1 ∧
      R ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) ∧
      IsWeakSolution s (rescaleKernel K s z.1 z.2 R hR O)
        (timeAffine z.1 R s hR ⁻¹' I) (spatialAffine z.2 R hR O ⁻¹' D)
        (fun p => a⁻¹ * u (spacetimeAffine z.1 z.2 R s hR O p))
        (fun p => (R ^ (2 * s) / a) * f (spacetimeAffine z.1 z.2 R s hR O p)) := by
  obtain ⟨R₀, hR₀, hR₁, hmargin⟩ := admissible_normalization_radius (d := d) s hs
  refine ⟨R₀, hR₀, hR₁, ?_⟩
  intro R hR hsmall z hz a ha O
  obtain ⟨hHardy, hcyl⟩ := hmargin R hR hsmall
  exact ⟨hcyl z hz, hHardy,
    IsWeakSolution.rescale hd s hs K I D u f h z.1 z.2 R a hR ha O⟩

/-- The local energy witness is transported as its actual preimage, with the
slice exponent 2s-d and integrated exponent -d. No global energy is required. -/
theorem local_energy_ledger {d : ℕ} (s : ℝ)
    (I : Set ℝ) (D U : Set (Space d)) (hI : MeasurableSet I)
    (hD : MeasurableSet D) (hU : MeasurableSet U)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R) (_ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let Dr := spatialAffine x₀ R hR O ⁻¹' D
    let Ur := spatialAffine x₀ R hR O ⁻¹' U
    let ur := fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)
    (∀ t, fractionalEnergy s Dr Ur (fun x => ur (t, x)) =
      ENNReal.ofReal (a⁻¹ ^ 2) * ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s D U (fun x => u (timeAffine t₀ R s hR t, x))) ∧
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I, fractionalEnergy s Dr Ur (fun x => ur (t, x))) =
      ENNReal.ofReal (a⁻¹ ^ 2) * ENNReal.ofReal (R ^ (-(d : ℝ))) *
        (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) ∧
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s Dr Ur (fun x => ur (t, x))) < ∞ := by
  dsimp only
  have heq := fractionalEnergy_time_spatialAffine_amplitude s a⁻¹ I hI D U hD hU
    u hu t₀ x₀ R hR O
  refine ⟨?_, heq, ?_⟩
  · intro t
    change fractionalEnergy s _ _ (fun x => a⁻¹ *
      u (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O x)) = _
    rw [fractionalEnergy_smul,
      fractionalEnergy_spatialAffine s D U hD hU
        (fun x => u (timeAffine t₀ R s hR t, x)) (by fun_prop) x₀ R hR O]
    ac_rfl
  · change (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I, fractionalEnergy s _ _
      (fun x => a⁻¹ * u (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O x))) < ∞
    rw [heq]
    exact ENNReal.mul_lt_top (by finiteness) hE

end MathLeanDirichletHeatKernelBounds.Internal.NormalizationData
