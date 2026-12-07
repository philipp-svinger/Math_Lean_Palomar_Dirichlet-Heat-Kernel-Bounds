/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedFreeBoundaryNondegeneracy
public import Mathlib.Analysis.Real.Sqrt
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A high phase coefficient is normalized by an actual amplitude transport
of the original bounded interaction minimum. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A coefficient `M ≥ 1` yields the correctly normalized `sqrt M` lower
height for the original bounded interaction minimum. -/
theorem one_phase_bounded_large_penalty_nondegeneracy_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    :
    ∃ C : ℝ, 0 < C ∧
      ∀ M : ℝ, 1 ≤ M →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b, K0 (x + b) (z + b) = K0 x z) →
        ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (u : Space d → ℝ) (u : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
            (∀ q, 0 ≤ u q ∧ u q ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D → u 0 = 0 →
            (0 : Space d) ∈ closure {q | 0 < u q} →
            ∀ r : ℝ, 0 < r → r ≤ 1 →
              ∃ q ∈ ball (0 : Space d) r, C * Real.sqrt M * r ^ s ≤ u q := by
  obtain ⟨C, hC, hphaseOne⟩ :=
    onePhase_bounded_freeBoundary_nondegeneracy_exists
      hd hs hs1 hlower hupper 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro M hM K0 hK htrans D hDopen hDbounded hDunit u hminimum
    hrange hcontinuous hzero hclosure r hr hr1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let a : ℝ := 1 / Real.sqrt M
  have ha : 0 < a := div_pos zero_lt_one (Real.sqrt_pos.2 hMpos)
  have hroot : 1 ≤ Real.sqrt M := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM
  have ha_le_one : a ≤ 1 := by
    dsimp only [a]
    rw [div_le_iff₀ (Real.sqrt_pos.2 hMpos)]
    simpa only [one_mul] using hroot
  have hcoef : M * a ^ 2 = 1 := by
    dsimp only [a]
    rw [div_pow, one_pow, Real.sq_sqrt hMpos.le]
    field_simp [ne_of_gt hMpos]
  have hcoefScale : M * a ^ 2 * (1 : ℝ) ^ (2 * s) = 1 := by
    rw [Real.one_rpow, mul_one]
    exact hcoef
  have haRoot : a * Real.sqrt M = 1 := by
    dsimp only [a]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hMpos)]
  have hR : 0 < (1 : ℝ) := zero_lt_one
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Dhat : Set (Space d) :=
    spatialAffine (0 : Space d) 1 hR O ⁻¹' D
  have hDhatEq : Dhat = D := by
    ext x
    simp only [Dhat, Set.mem_preimage, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq, zero_add, one_smul]
  have hDhatOpen : IsOpen Dhat := by
    simpa only [hDhatEq] using hDopen
  have hDhatBounded : Bornology.IsBounded Dhat := by
    simpa only [hDhatEq] using hDbounded
  have hDhatUnit : closedBall (0 : Space d) 1 ⊆ Dhat := by
    simpa only [hDhatEq] using hDunit
  have hkernelId :
      rescaleKernel (fun _ : ℝ => K0) s 0 (0 : Space d) 1 hR O =
        (fun _ : ℝ => K0) := by
    funext t x z
    simp only [rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq, zero_add, one_smul,
      Real.one_rpow, ENNReal.ofReal_one, one_mul]
  have hminimumAtZero :
      ∀ w : InteractionLift d s D,
        (w : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
          (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 1 s hR 0)
            (u : Space d → ℝ) (u : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 1 s hR 0)
            (w : Space d → ℝ) (w : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (w : Space d → ℝ) x})).toReal := by
    intro w hext
    simpa only [timeAffine_apply, Real.one_rpow, mul_zero, zero_add] using
      hminimum w hext
  obtain ⟨v, hvraw, hvminimum⟩ :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs (fun _ : ℝ => K0) hK hlower hupper
      D D hDopen hDbounded hDopen.measurableSet Subset.rfl
      M u 0 (0 : Space d) 1 hR O 0 hminimumAtZero a ha
  have hvrawFormula : ∀ x : Space d, (v : Space d → ℝ) x = a * u x := by
    intro x
    simpa only [spatialAffine_apply, O, LinearIsometryEquiv.coe_refl,
      id_eq, zero_add, one_smul] using hvraw x
  have hvminimumUnit :
      ∀ z : InteractionLift d s Dhat,
        (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dhatᶜ]
          (v : Space d → ℝ) →
        (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0) 0
            (v : Space d → ℝ) (v : Space d → ℝ) q) +
            1 * (volume (Dhat ∩ {x | 0 < (v : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0) 0
            (z : Space d → ℝ) (z : Space d → ℝ) q) +
            1 * (volume (Dhat ∩ {x | 0 < (z : Space d → ℝ) x})).toReal := by
    intro z hext
    simpa only [hkernelId, hcoefScale] using hvminimum z hext
  have hvrange : ∀ x : Space d, 0 ≤ v x ∧ v x ≤ 1 := by
    intro x
    rw [hvrawFormula x]
    constructor
    · exact mul_nonneg ha.le (hrange x).1
    · calc
        a * u x ≤ a * 1 := mul_le_mul_of_nonneg_left (hrange x).2 ha.le
        _ = a := mul_one a
        _ ≤ 1 := ha_le_one
  have hvcontinuous : ContinuousOn (v : Space d → ℝ) Dhat := by
    rw [hDhatEq]
    have hscaledContinuous : ContinuousOn (fun x : Space d => a * u x) D :=
      (continuousOn_const : ContinuousOn (fun _ : Space d => a) D).mul hcontinuous
    exact hscaledContinuous.congr (fun x _ => hvrawFormula x)
  have hvzero : (v : Space d → ℝ) 0 = 0 := by
    rw [hvrawFormula 0, hzero]
    exact mul_zero a
  have hpositiveEq :
      {q : Space d | 0 < (v : Space d → ℝ) q} =
        {q : Space d | 0 < (u : Space d → ℝ) q} := by
    ext q
    simp only [Set.mem_ofPred_eq, hvrawFormula q]
    constructor
    · intro hv
      by_contra hu
      have hu_le : u q ≤ 0 := le_of_not_gt hu
      have hprod : a * u q ≤ 0 := by
        calc
          a * u q ≤ a * 0 := mul_le_mul_of_nonneg_left hu_le ha.le
          _ = 0 := mul_zero a
      exact (not_le_of_gt hv) hprod
    · intro hu
      exact mul_pos ha hu
  have hvclosure : (0 : Space d) ∈ closure {q | 0 < (v : Space d → ℝ) q} := by
    rw [hpositiveEq]
    exact hclosure
  obtain ⟨q, hqball, hqheight⟩ :=
    hphaseOne K0 hK htrans Dhat hDhatOpen hDhatBounded hDhatUnit
      v hvminimumUnit hvrange hvcontinuous hvzero hvclosure r hr hr1
  refine ⟨q, hqball, ?_⟩
  have hscaledHeight :=
    mul_le_mul_of_nonneg_left hqheight (Real.sqrt_pos.2 hMpos).le
  calc
    C * Real.sqrt M * r ^ s = Real.sqrt M * (C * r ^ s) := by ring
    _ ≤ Real.sqrt M * (a * u q) := by
      simpa only [hvrawFormula q] using hscaledHeight
    _ = u q := by
      rw [show Real.sqrt M * (a * u q) = (Real.sqrt M * a) * u q by ring,
        mul_comm (Real.sqrt M) a, haRoot, one_mul]

end MathLeanDirichletHeatKernelBounds.Internal
