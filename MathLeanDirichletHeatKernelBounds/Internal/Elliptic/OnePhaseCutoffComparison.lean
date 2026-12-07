/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CutoffPhaseVolumeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual one-phase minimum comparison with a supported multiplicative cutoff. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Variational
open scoped ENNReal

/-- The phase removed by a multiplicative cutoff is paid for by its actual
fractional energy. The harmonic test is derived from the minimum and positivity
of the test, and the comparison lift is constructed inside the proof. -/
theorem onePhase_cutoff_phase_energy_comparison
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (M : ℝ) (hM : 0 ≤ M)
    (u : InteractionLift d s D)
    (hminimum : ∀ v : InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal)
    (hnonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x)
    (eta : Space d → ℝ) (heta : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hmem : MemHs s (fun x => eta x * u x))
    (hsupport : Function.support (fun x => eta x * u x) ⊆ D)
    (S : Set (Space d)) (hS : MeasurableSet S) (hSD : S ⊆ D)
    (hone : ∀ x ∈ S, eta x = 1)
    (hpositive : ∀ᵐ x ∂(volume : Measure (Space d)).restrict S, 0 < u x) :
    M * (volume S).toReal ≤
      upper * (fractionalEnergy s univ univ (fun x => eta x * u x)).toReal := by
  let raw : Space d → ℝ := fun x => eta x * u x
  let q : HsZero d s D := HsZero.ofMemHs_support s D hD.measurableSet raw hmem hsupport
  have hqrep : (Hs.toL2 s (q : Hs d s) : Space d → ℝ) =ᵐ[volume] raw :=
    Hs.ofMemHs_ae s raw hmem
  have hqnonneg : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (Hs.toL2 s (q : Hs d s) : Space d → ℝ) x := by
    filter_upwards [hqrep, hnonneg] with x hx hux
    rw [hx]
    exact mul_nonneg (heta x).1 hux
  have hqpositive : ∀ᵐ x ∂(volume : Measure (Space d)),
      (Hs.toL2 s (q : Hs d s) : Space d → ℝ) x ≠ 0 → 0 < u x := by
    filter_upwards [hqrep, hnonneg] with x hx hux
    intro hne
    apply lt_of_le_of_ne hux
    intro hzero
    apply hne
    rw [hx]
    change eta x * u x = 0
    rw [← hzero, mul_zero]
  have hform := onePhase_interactionLift_minimizer_harmonic_test_of_nonnegative_and_supported
    hd hs hs1 hK hlower hupper t D hD hb M hM u hminimum q hqnonneg hqpositive
  let w : HsZero d s D := (-1 : ℝ) • q
  let v : InteractionLift d s D :=
    ⟨(fun x => u x + Hs.toL2 s (w : Hs d s) x),
      (interactionLift_add_HsZero_admissible hd hs D hD hb u w).2.1,
      (interactionLift_add_HsZero_admissible hd hs D hD hb u w).2.2⟩
  have hwrep : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => -raw x) := by
    change (Hs.toL2 s ((-1 : ℝ) • (q : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
    rw [Hs.toL2_smul]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) (Hs.toL2 s (q : Hs d s)), hqrep]
      with x hx hqx
    simpa only [Pi.smul_apply, smul_eq_mul, hqx, neg_one_mul] using hx
  have hvrep : (v : Space d → ℝ) =ᵐ[volume] (fun x => (1 - eta x) * u x) := by
    filter_upwards [hwrep] with x hx
    change u x + Hs.toL2 s (w : Hs d s) x = _
    rw [hx]
    dsimp [raw]
    ring
  have humeas : AEMeasurable (u : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using u.localEnergy.1
  have hvmeas : AEMeasurable (v : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using v.localEnergy.1
  have hphase := cutoff_phase_volume_drop (volume : Measure (Space d))
    hD.measurableSet hS hSD hb.measure_lt_top humeas hvmeas
    (fun x => (heta x).2) hone hvrep hpositive
  have hext : (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) :=
    (interactionLift_add_HsZero_admissible hd hs D hD hb u w).1
  have hmin := hminimum v hext
  have haff := interactionLift_activeEnergy_affine hd hK hlower hupper t D
    hD.measurableSet u w
  change (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) = _ at haff
  have hwself : hsEnergyForm K t (w : Hs d s) (w : Hs d s) =
      hsEnergyForm K t (q : Hs d s) (q : Hs d s) := by
    change hsEnergyForm K t ((-1 : ℝ) • (q : Hs d s))
      ((-1 : ℝ) • (q : Hs d s)) = _
    rw [hsEnergyForm_smul_left hd hK hlower hupper t (-1),
      hsEnergyForm_smul_right hd hK hlower hupper t (-1)]
    ring
  have hwcross : energyForm K t u (Hs.toL2 s (w : Hs d s)) = 0 := by
    have h := interactionLift_smul_right hd hK hlower hupper t (-1) u q
    simpa only [hform, mul_zero] using h
  rw [hwself, hwcross, mul_zero, add_zero] at haff
  have hpaid : M * (volume S).toReal ≤
      2 * hsEnergyForm K t (q : Hs d s) (q : Hs d s) := by
    have hm := mul_le_mul_of_nonneg_left hphase hM
    linarith only [hmin, haff, hm]
  have hself := hsEnergyForm_abs_le hd hK hlower hupper t (q : Hs d s) (q : Hs d s)
  have hErep := fractionalEnergy_congr_ae s univ univ hqrep
  rw [hErep] at hself
  have hroot : ((fractionalEnergy s univ univ raw).toReal ^ (1 / 2 : ℝ)) ^ 2 =
      (fractionalEnergy s univ univ raw).toReal := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hproduct : (upper / 2) *
      (fractionalEnergy s univ univ raw).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s univ univ raw).toReal ^ (1 / 2 : ℝ) =
      (upper / 2) * (fractionalEnergy s univ univ raw).toReal := by
    rw [mul_assoc, ← pow_two, hroot]
  rw [hproduct] at hself
  have hle := le_abs_self (hsEnergyForm K t (q : Hs d s) (q : Hs d s))
  change M * (volume S).toReal ≤ upper * (fractionalEnergy s univ univ raw).toReal
  linarith only [hpaid, hself, hle]

end MathLeanDirichletHeatKernelBounds.Internal
