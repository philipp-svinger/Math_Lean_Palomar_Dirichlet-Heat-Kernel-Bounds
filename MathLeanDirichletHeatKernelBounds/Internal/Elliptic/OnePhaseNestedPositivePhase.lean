/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A literal nested affine transport of an actual one-phase minimum gives
zero interaction pairing on an original positive ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Variational
open scoped ENNReal

/-- The twice-rescaled profile from an actual same-exterior minimum is
harmonic on every original ball where that minimum is pointwise positive.
The kernel is the literal nested rescaling used by the moving-zero profile. -/
theorem onePhase_nested_rescaled_positive_ball_energyForm_eq_zero
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (D : Set (Space d)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D)
    (M : ℝ) (hM : 0 ≤ M) (u : InteractionLift d s D)
    (hminimum : ∀ v : InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
        (u : Space d → ℝ) →
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => K0) 0
          (u : Space d → ℝ) (u : Space d → ℝ) q) +
          M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => K0) 0
          (v : Space d → ℝ) (v : Space d → ℝ) q) +
          M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal)
    (y z : Space d) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball (y + r • z) r ⊆ D)
    (hpositive : ∀ x ∈ Metric.ball (y + r • z) r, 0 < u x) :
    let hhalf : 0 < (1 / 2 : ℝ) := by norm_num
    let hR : 0 < 2 * r := mul_pos (by norm_num : (0 : ℝ) < 2) hr
    let O : Space d ≃ₗᵢ[ℝ] Space d :=
      LinearIsometryEquiv.refl ℝ (Space d)
    let Khat : Kernel d := rescaleKernel (fun _ : ℝ => K0) s 0 y
      (1 / 2 : ℝ) hhalf O
    let KNested : Kernel d := rescaleKernel Khat s 0 0 (2 * r) hR O
    let F : Space d → ℝ := fun x => ((2 * r) ^ s)⁻¹ * u (y + r • x)
    ∀ w : Space d → ℝ, MemHs s w →
      w =ᵐ[(volume : Measure (Space d)).restrict (Metric.ball z 1)ᶜ]
        (0 : Space d → ℝ) →
      energyForm KNested 0 F w = 0 := by
  classical
  dsimp only
  intro w hw hzero
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hR : 0 < 2 * r := mul_pos (by norm_num : (0 : ℝ) < 2) hr
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let Khat : Kernel d := rescaleKernel (fun _ : ℝ => K0) s 0 y
    (1 / 2 : ℝ) hhalf O
  let KNested : Kernel d := rescaleKernel Khat s 0 0 (2 * r) hR O
  let F : Space d → ℝ := fun x => ((2 * r) ^ s)⁻¹ * u (y + r • x)
  let Mhalf : ℝ := M * (1 / 2 : ℝ) ^ (2 * s)
  let a : ℝ := ((2 * r) ^ s)⁻¹
  let B : Set (Space d) := Metric.ball z 1
  let S1 : Space d ≃ₜ Space d := spatialAffine y (1 / 2 : ℝ) hhalf O
  let D1 : Set (Space d) := S1 ⁻¹' D
  let S2 : Space d ≃ₜ Space d := spatialAffine 0 (2 * r) hR O
  let D2 : Set (Space d) := S2 ⁻¹' D1
  change energyForm KNested 0 F w = 0
  have hD1Open : IsOpen D1 := hDopen.preimage S1.continuous
  have hD1Bounded : Bornology.IsBounded D1 := by
    have hcompact : IsCompact (S1.symm '' closure D) :=
      hDbounded.isCompact_closure.image S1.symm.continuous
    apply hcompact.isBounded.subset
    intro x hx
    change S1 x ∈ D at hx
    exact ⟨S1 x, subset_closure hx, by simp⟩
  have hminimumAtZero :
      ∀ v : InteractionLift d s D,
        (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
          (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 (1 / 2 : ℝ) s hhalf 0)
            (u : Space d → ℝ) (u : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 (1 / 2 : ℝ) s hhalf 0)
            (v : Space d → ℝ) (v : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal := by
    intro v hext
    simpa only [timeAffine_apply, mul_zero, zero_add] using hminimum v hext
  obtain ⟨v1, hv1raw, hv1minimum⟩ :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs (fun _ : ℝ => K0) hK hlower hupper
      D D hDopen hDbounded hDopen.measurableSet Subset.rfl
      M u 0 y (1 / 2 : ℝ) hhalf O 0 hminimumAtZero 1 zero_lt_one
  have hKhat : IsEllipticKernel s lower upper Khat :=
    IsEllipticKernel.rescale hK 0 y (1 / 2 : ℝ) hhalf O
  have hKhatStatic : ∀ t : ℝ, ∀ x z : Space d, Khat t x z = Khat 0 x z := by
    intro t x z
    rfl
  have hMhalf : 0 ≤ Mhalf := by
    exact mul_nonneg hM
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) _)
  have hminimum1 :
      ∀ v : InteractionLift d s D1,
        (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D1ᶜ]
          (v1 : Space d → ℝ) →
        (∫ q in (D1ᶜ ×ˢ D1ᶜ)ᶜ,
          energyIntegrand Khat 0 (v1 : Space d → ℝ) (v1 : Space d → ℝ) q) +
            Mhalf * (volume (D1 ∩ {x | 0 < (v1 : Space d → ℝ) x})).toReal ≤
        (∫ q in (D1ᶜ ×ˢ D1ᶜ)ᶜ,
          energyIntegrand Khat 0 (v : Space d → ℝ) (v : Space d → ℝ) q) +
            Mhalf * (volume (D1 ∩ {x | 0 < (v : Space d → ℝ) x})).toReal := by
    intro v hext
    simpa only [one_pow, mul_one] using hv1minimum v hext
  have hKhatTime : Khat (timeAffine 0 (2 * r) s hR 0) = Khat 0 := by
    funext x z
    exact hKhatStatic (timeAffine 0 (2 * r) s hR 0) x z
  have hminimum1AtSecondTime :
      ∀ v : InteractionLift d s D1,
        (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D1ᶜ]
          (v1 : Space d → ℝ) →
        (∫ q in (D1ᶜ ×ˢ D1ᶜ)ᶜ,
          energyIntegrand Khat (timeAffine 0 (2 * r) s hR 0)
            (v1 : Space d → ℝ) (v1 : Space d → ℝ) q) +
            Mhalf * (volume (D1 ∩ {x | 0 < (v1 : Space d → ℝ) x})).toReal ≤
        (∫ q in (D1ᶜ ×ˢ D1ᶜ)ᶜ,
          energyIntegrand Khat (timeAffine 0 (2 * r) s hR 0)
            (v : Space d → ℝ) (v : Space d → ℝ) q) +
            Mhalf * (volume (D1 ∩ {x | 0 < (v : Space d → ℝ) x})).toReal := by
    intro v hext
    simpa only [energyIntegrand, hKhatTime] using hminimum1 v hext
  have ha : 0 < a := inv_pos.mpr (Real.rpow_pos_of_pos hR s)
  have hKNested : IsEllipticKernel s lower upper KNested :=
    IsEllipticKernel.rescale hKhat 0 0 (2 * r) hR O
  have hMNested : 0 ≤ Mhalf * a ^ 2 * (2 * r) ^ (2 * s) := by
    exact mul_nonneg (mul_nonneg hMhalf (sq_nonneg a))
      (Real.rpow_nonneg hR.le _)
  obtain ⟨v2, hv2raw, hv2minimum⟩ :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs Khat hKhat hlower hupper
      D1 D1 hD1Open hD1Bounded hD1Open.measurableSet Subset.rfl
      Mhalf v1 0 0 (2 * r) hR O 0 hminimum1AtSecondTime a ha
  have hD2Open : IsOpen D2 := hD1Open.preimage S2.continuous
  have hD2Bounded : Bornology.IsBounded D2 := by
    have hcompact : IsCompact (S2.symm '' closure D1) :=
      hD1Bounded.isCompact_closure.image S2.symm.continuous
    apply hcompact.isBounded.subset
    intro x hx
    change S2 x ∈ D1 at hx
    exact ⟨S2 x, subset_closure hx, by simp⟩
  have hscale : (1 / 2 : ℝ) * (2 * r) = r := by ring
  have hScomp (x : Space d) : S1 (S2 x) = y + r • x := by
    simp only [S1, S2, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq, zero_add, smul_smul]
    rw [hscale]
  have hballPhysical (x : Space d) (hx : x ∈ B) :
      y + r • x ∈ Metric.ball (y + r • z) r := by
    apply Metric.mem_ball.mpr
    have hdist (x : Space d) :
        dist (y + r • x) (y + r • z) = r * dist x z := by
      simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hdist x]
    calc
      r * dist x z < r * 1 :=
        mul_lt_mul_of_pos_left (Metric.mem_ball.mp hx) hr
      _ = r := by ring
  have hBtoD2 : B ⊆ D2 := by
    intro x hx
    change S2 x ∈ D1
    change S1 (S2 x) ∈ D
    rw [hScomp x]
    exact hball (hballPhysical x hx)
  have hv1formula : ∀ x : Space d, (v1 : Space d → ℝ) x = u (S1 x) := by
    intro x
    simpa only [one_mul] using hv1raw x
  have hprofile : ∀ x : Space d,
      (v2 : Space d → ℝ) x = a * u (y + r • x) := by
    intro x
    rw [hv2raw x, hv1formula (S2 x), hScomp x]
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hpositiveOnB :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict B,
        0 < (v2 : Space d → ℝ) x := by
    apply ae_restrict_of_forall_mem hBopen.measurableSet
    intro x hx
    rw [hprofile x]
    exact mul_pos ha (hpositive (y + r • x) (hballPhysical x hx))
  have hzeroAll :=
    onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
      hd hs hs1 hKNested hlower hupper 0 D2 hD2Open hD2Bounded
      (Mhalf * a ^ 2 * (2 * r) ^ (2 * s)) hMNested v2 hv2minimum
      B hBopen hBtoD2 hpositiveOnB
  let p : HsZero d s B := HsZero.ofMemHs s B w hw hzero
  have hpRep :
      (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] w := by
    change Hs.toL2 s (Hs.ofMemHs s w hw) =ᵐ[volume] w
    exact Hs.ofMemHs_ae s w hw
  have hprofileAE : (v2 : Space d → ℝ) =ᵐ[volume] F :=
    Filter.Eventually.of_forall (by
      intro x
      simpa only [F] using hprofile x)
  have hzeroForm :
      energyForm KNested 0 (v2 : Space d → ℝ)
        (Hs.toL2 s (p : Hs d s)) = 0 := hzeroAll p
  calc
    energyForm KNested 0 F w =
        energyForm KNested 0 (v2 : Space d → ℝ)
          (Hs.toL2 s (p : Hs d s)) :=
      energyForm_congr_ae KNested 0 hprofileAE.symm hpRep.symm
    _ = 0 := hzeroForm

end MathLeanDirichletHeatKernelBounds.Internal
