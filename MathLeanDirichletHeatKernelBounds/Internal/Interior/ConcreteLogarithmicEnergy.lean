/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LogarithmicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling

/-! Fixed-time spatial reciprocal Caccioppoli estimate, symmetric globally
nonnegative branch of KW2022I, MSgen2. The original signed-test integrability
is an input; logarithmic energy integrability is a conclusion. -/

public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Filter

variable {d : ℕ}

/-- Exact real cutoff-energy scaling. Both extended energies are finite before
real conversion; no positivity of the unit energy is needed. -/
theorem ballCutoff_fractionalEnergy_toReal_scale
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    (fractionalEnergy s Set.univ Set.univ (ballCutoff x₀ R hR)).toReal =
      R ^ ((d : ℝ) - 2 * s) *
        (fractionalEnergy s Set.univ Set.univ
          (ballCutoff (0 : Space d) 1 zero_lt_one)).toReal := by
  have hphys := ballCutoff_memHs hd s hs0 hs1 x₀ R hR
  have hunit := ballCutoff_memHs hd s hs0 hs1 (0 : Space d) 1 zero_lt_one
  have hfinitePhys := hphys.2.ne
  have hfiniteUnit := hunit.2.ne
  have heq : (fun x => ballCutoff x₀ R hR
      (spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d)) x)) =
      ballCutoff (0 : Space d) 1 zero_lt_one := by
    funext x
    rw [ballCutoff_scale]
    change ballCutoff (0 : Space d) 1 zero_lt_one
      (R⁻¹ • ((x₀ + R • x) - x₀)) = _
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hscale := fractionalEnergy_full_spatialAffine s
    (ballCutoff x₀ R hR) (ballCutoff_contDiff x₀ R hR).continuous.measurable
    x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d))
  rw [heq] at hscale
  have hr := congrArg ENNReal.toReal hscale
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Real.rpow_pos_of_pos hR _).le] at hr
  have hcancel : R ^ ((d : ℝ) - 2 * s) * R ^ (2 * s - d) = 1 := by
    rw [← Real.rpow_add hR]
    rw [show (d : ℝ) - 2 * s + (2 * s - d) = 0 by ring, Real.rpow_zero]
  calc
    _ = (R ^ ((d : ℝ) - 2 * s) * R ^ (2 * s - d)) *
        (fractionalEnergy s Set.univ Set.univ (ballCutoff x₀ R hR)).toReal := by
      rw [hcancel, one_mul]
    _ = _ := by rw [mul_assoc, ← hr]

/-- A data-only cutoff self-energy bound with the public factor `1/2`. -/
theorem ballCutoff_energyForm_le
    (hd : 0 < d) {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    energyForm K t (ballCutoff x₀ R hR) (ballCutoff x₀ R hR) ≤
      (Λ / 2) * (R ^ ((d : ℝ) - 2 * s) *
        (fractionalEnergy s Set.univ Set.univ
          (ballCutoff (0 : Space d) 1 zero_lt_one)).toReal) := by
  have hτ := ballCutoff_memHs hd s hs0 hs1 x₀ R hR
  have hb := energyForm_abs_le hd hK hlambda hLambda t _ _ hτ hτ
  have hp : ∀ a : ℝ, 0 ≤ a → a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
    intro a ha
    rw [← Real.rpow_add' ha (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  rw [mul_assoc, hp _ ENNReal.toReal_nonneg,
    ballCutoff_fractionalEnergy_toReal_scale hd s hs0 hs1 x₀ R hR] at hb
  exact (le_abs_self _).trans hb

/-- The constant precedes the kernel, time, geometry, raw AE function and
regularization parameter. Only original reciprocal signed-pair integrability
is required from the later PDE producer. -/
theorem concrete_logarithmic_energy_exists
    (hd : 0 < d) {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Kernel d), IsEllipticKernel s «λ» Λ K →
      ∀ (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        (u : Space d → ℝ), AEMeasurable u volume →
        (∀ᵐ x ∂volume, 0 ≤ u x) → ∀ (ε : ℝ), 0 < ε →
        let τ := ballCutoff x₀ R hR
        Integrable (energyIntegrand K t u (fun x => -(τ x)^2 / (u x + ε))) volume →
        Integrable (fun z : Space d × Space d =>
          min ((τ z.1)^2) ((τ z.2)^2) *
            (Real.log ((u z.1 + ε) / τ z.1) -
              Real.log ((u z.2 + ε) / τ z.2))^2 * (K t z.1 z.2).toReal) volume ∧
        (∫ z : Space d × Space d,
          min ((τ z.1)^2) ((τ z.2)^2) *
            (Real.log ((u z.1 + ε) / τ z.1) -
              Real.log ((u z.2 + ε) / τ z.2))^2 * (K t z.1 z.2).toReal) ≤
          8 * energyForm K t u (fun x => -(τ x)^2 / (u x + ε)) +
            C * R ^ ((d : ℝ) - 2 * s) := by
  let A := (fractionalEnergy s Set.univ Set.univ
    (ballCutoff (0 : Space d) 1 zero_lt_one)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hΛ : 0 ≤ Λ := hlambda.le.trans hLambda
  refine ⟨1 + 12 * Λ * A, by positivity, ?_⟩
  intro K hK t x₀ R hR u hu hu0 ε hε
  dsimp only
  let τ := ballCutoff x₀ R hR
  let v := fun x => max (hu.mk u x) 0
  let U := fun x => v x + ε
  let w := fun x => -(τ x)^2 / (u x + ε)
  let k := fun x y => (K t x y).toReal
  let L := fun z : Space d × Space d => min ((τ z.1)^2) ((τ z.2)^2) *
    (Real.log ((u z.1 + ε) / τ z.1) -
      Real.log ((u z.2 + ε) / τ z.2))^2 * k z.1 z.2
  let LM := fun z : Space d × Space d => min ((τ z.1)^2) ((τ z.2)^2) *
    (Real.log (U z.1 / τ z.1) - Real.log (U z.2 / τ z.2))^2 * k z.1 z.2
  let E := fun z : Space d × Space d => (U z.1 - U z.2) *
    ((τ z.2)^2 / U z.2 - (τ z.1)^2 / U z.1) * k z.1 z.2
  intro hraw
  have hτm : Measurable τ := (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hUm : Measurable U := (hu.measurable_mk.max measurable_const).add measurable_const
  have hUpos (x) : 0 < U x := add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have huv : u =ᵐ[volume] v := by
    filter_upwards [hu.ae_eq_mk, hu0] with x hx hx0
    dsimp only [v]
    rw [← hx, max_eq_left hx0]
  have hp : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      u z.1 = v z.1 ∧ u z.2 = v z.2 := by
    rw [space_pair_volume_eq_prod]
    exact ae_pair_of_ae huv huv
  have hE : E =ᵐ[volume] energyIntegrand K t u w := by
    filter_upwards [hp] with z hz
    dsimp only [E, U, k, energyIntegrand, w]
    rw [hz.1, hz.2]
    ring
  have hL : LM =ᵐ[volume] L := by
    filter_upwards [hp] with z hz
    dsimp only [LM, L, U]
    rw [hz.1, hz.2]
  have hτHs := ballCutoff_memHs hd s hs0 hs1 x₀ R hR
  have hcut : Integrable (fun z : Space d × Space d =>
      (τ z.1 - τ z.2)^2 * k z.1 z.2) volume := by
    convert energyIntegrand_integrable hd hK hlambda hLambda t τ τ hτHs hτHs using 1
    funext z
    dsimp only [energyIntegrand, k]
    ring
  obtain ⟨hLi, hbound⟩ := logarithmic_pair_energy_integrable_and_le volume U τ
    hUm hτm hUpos (fun x => (ballCutoff_mem_Icc x₀ R hR x).1)
    k (kernel_toReal_measurable_fixedTime hK t) (fun _ _ => ENNReal.toReal_nonneg)
    (hraw.congr hE.symm) hcut
  have hEi : (∫ z, E z) = 2 * energyForm K t u w := by
    rw [integral_congr_ae hE, integral_space_pair_eq_iterated _ hraw]
    unfold energyForm
    dsimp only [energyIntegrand]
    ring
  have hCi : (∫ z : Space d × Space d, (τ z.1 - τ z.2)^2 * k z.1 z.2) =
      2 * energyForm K t τ τ := by
    rw [energyForm_eq_productIntegral hd hK hlambda hLambda t τ τ hτHs hτHs]
    simp only [energyIntegrand, k, pow_two]
    ring
  have hLL : (∫ z, LM z) = ∫ z, L z := integral_congr_ae hL
  change Integrable L volume ∧ (∫ z, L z) ≤ _
  refine ⟨hLi.congr hL, ?_⟩
  change (1 / 4 : ℝ) * (∫ z, LM z) ≤ (∫ z, E z) + 3 * _ at hbound
  rw [hLL, hEi, hCi] at hbound
  have hb := ballCutoff_energyForm_le hd hs0 hs1 hK hlambda hLambda t x₀ R hR
  change energyForm K t τ τ ≤ (Λ / 2) * (R ^ ((d : ℝ) - 2 * s) * A) at hb
  have hRpow : 0 ≤ R ^ ((d : ℝ) - 2 * s) := (Real.rpow_pos_of_pos hR _).le
  change (∫ z, L z) ≤ 8 * energyForm K t u w +
    (1 + 12 * Λ * A) * R ^ ((d : ℝ) - 2 * s)
  nlinarith only [hbound, hb, hRpow]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
