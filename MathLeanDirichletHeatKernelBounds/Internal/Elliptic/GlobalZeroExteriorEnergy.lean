/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.GlobalHarmonicSelfTest

/-! Variational zero-energy rigidity on the actual global fractional Sobolev carrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set

/-- Zero elliptic energy forces an `Hˢ` function to be constant almost everywhere. Fubini
identifies its value from the zero set of positive measure. -/
theorem global_energy_zero_ae_zero_of_positive_zero_set
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (v : Space d → ℝ) (hv : MemHs s v)
    (E : Set (Space d))
    (hEpos : 0 < (volume : Measure (Space d)) E)
    (hzeroE : v =ᵐ[(volume : Measure (Space d)).restrict E] 0)
    (henergy : energyForm K t v v = 0) :
    v =ᵐ[(volume : Measure (Space d))] 0 := by
  have hLower := energyForm_lower_bound hd hK hlower hupper t v hv
  rw [henergy] at hLower
  have hFracNonneg :
      0 ≤ (fractionalEnergy s Set.univ Set.univ v).toReal := ENNReal.toReal_nonneg
  have hCoeffPos : 0 < lower / 2 := div_pos hlower (by norm_num)
  have hProductNonneg :
      0 ≤ (lower / 2) * (fractionalEnergy s Set.univ Set.univ v).toReal :=
    mul_nonneg hCoeffPos.le hFracNonneg
  have hProductZero :
      (lower / 2) * (fractionalEnergy s Set.univ Set.univ v).toReal = 0 :=
    le_antisymm hLower hProductNonneg
  have hFractionalEnergyToRealZero :
      (fractionalEnergy s Set.univ Set.univ v).toReal = 0 :=
    (mul_eq_zero.mp hProductZero).resolve_left hCoeffPos.ne'
  have hIntegralZero :
      (∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2) = 0 := by
    rw [integral_gagliardoDifference_sq s v hv, hFractionalEnergyToRealZero]
  have hGagliardoSq :
      (fun z : Space d × Space d => (gagliardoDifference s v z) ^ 2) =ᵐ[
        (volume : Measure (Space d × Space d))] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun z => sq_nonneg (gagliardoDifference s v z))
      (((memHs_iff_memLp_gagliardo s v).1 hv).2.integrable_sq)).mp hIntegralZero
  have hGagliardoZero :
      gagliardoDifference s v =ᵐ[(volume : Measure (Space d × Space d))] 0 := by
    filter_upwards [hGagliardoSq] with z hz
    exact sq_eq_zero_iff.mp hz
  rw [space_pair_volume_eq_prod] at hGagliardoZero
  have hRows := Measure.ae_ae_of_ae_prod hGagliardoZero
  obtain ⟨x₀, _, hx₀Zero, hx₀Row⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hEpos.ne' (hzeroE.and (ae_restrict_of_ae hRows))
  have hConstant : ∀ᵐ y ∂(volume : Measure (Space d)), v x₀ = v y := by
    filter_upwards [hx₀Row] with y hyRow
    by_cases heq : x₀ = y
    · exact congrArg v heq
    change (v x₀ - v y) / ‖x₀ - y‖ ^ (((d : ℝ) / 2) + s) = 0 at hyRow
    have hDenom : 0 < ‖x₀ - y‖ ^ (((d : ℝ) / 2) + s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) _
    exact sub_eq_zero.mp (by simpa using (div_eq_iff hDenom.ne').mp hyRow)
  filter_upwards [hConstant] with y hy
  calc
    v y = v x₀ := hy.symm
    _ = 0 := hx₀Zero

/-- A global Sobolev solution with zero exterior data on a set of positive measure
vanishes almost everywhere if it solves the homogeneous equation on every bounded piece. -/
theorem global_zero_exterior_harmonic_vanishes {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t : ℝ) (D : Set (Space d)) (hD : MeasurableSet D) (hExt : 0 < volume Dᶜ)
    (v : Space d → ℝ) (hv : MemHs s v) (hz : v =ᵐ[volume.restrict Dᶜ] 0)
    (hform : ∀ R : ℝ, 0 < R → ∀ p : HsZero d s (D ∩ Metric.ball 0 R),
      energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) : v =ᵐ[volume] 0 :=
  global_energy_zero_ae_zero_of_positive_zero_set hd hK hlower hupper t v hv Dᶜ hExt hz
    (energyForm_self_eq_zero_of_bounded_tests hd hs hs₁ hlower hupper K hK t D hD v hv hz hform)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
