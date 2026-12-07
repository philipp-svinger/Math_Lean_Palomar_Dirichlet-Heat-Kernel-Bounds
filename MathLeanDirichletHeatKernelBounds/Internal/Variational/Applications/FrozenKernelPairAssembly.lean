/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! Assembling the full frozen-kernel pairing from its four regional errors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

def frozenKernelFullDelta {d : ℕ} (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (z : ℝ × (Space d × Space d)) : ℝ :=
  (frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
    (K z.1 z.2.1 z.2.2).toReal

def frozenKernelFullNearError {d : ℕ} (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (u w : SpaceTime d → ℝ)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - u (z.1, z.2.2)| *
    |w (z.1, z.2.1) - w (z.1, z.2.2)| *
    |frozenKernelFullDelta K t₀ x₀ z|

def frozenKernelFullMeanXError {d : ℕ} (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (u w : SpaceTime d → ℝ) (m : ℝ → ℝ)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - m z.1| * |w (z.1, z.2.1)| *
    |frozenKernelFullDelta K t₀ x₀ z|

def frozenKernelFullMeanYError {d : ℕ} (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (u w : SpaceTime d → ℝ) (m : ℝ → ℝ)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.2) - m z.1| * |w (z.1, z.2.1)| *
    |frozenKernelFullDelta K t₀ x₀ z|

def frozenKernelFullExteriorError {d : ℕ} (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (u w : SpaceTime d → ℝ)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - u (z.1, z.2.2)| * |w (z.1, z.2.1)| *
    |frozenKernelFullDelta K t₀ x₀ z|

private def frozenKernelFullAbsError {d : ℕ} (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (u w : SpaceTime d → ℝ)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
    (w (z.1, z.2.1) - w (z.1, z.2.2)) *
    frozenKernelFullDelta K t₀ x₀ z|

private def frozenKernelFullSwap (d : ℕ) :
    (ℝ × (Space d × Space d)) ≃ᵐ (ℝ × (Space d × Space d)) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm

private def frozenKernelFullMajorant
    (K : Kernel d) (t₀ : ℝ) (x₀ : Space d) (u w : SpaceTime d → ℝ)
    (m : ℝ → ℝ) (B B2 Y Yout : Set (Space d)) :
    ℝ × (Space d × Space d) → ℝ :=
  let H1 := (Set.univ ×ˢ (B2 ×ˢ B2)).indicator (frozenKernelFullNearError K t₀ x₀ u w)
  let H2 := (Set.univ ×ˢ (B ×ˢ Y)).indicator
    (fun z => frozenKernelFullMeanXError K t₀ x₀ u w m z +
      frozenKernelFullMeanYError K t₀ x₀ u w m z)
  let H4 := (Set.univ ×ˢ (B ×ˢ Yout)).indicator (frozenKernelFullExteriorError K t₀ x₀ u w)
  H1 + H2 + H4 + H2 ∘ frozenKernelFullSwap d + H4 ∘ frozenKernelFullSwap d

private theorem frozenKernelFull_abs_le_majorant
    {s lambda Lambda : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (t₀ : ℝ) (x₀ : Space d) (u w : SpaceTime d → ℝ) (m : ℝ → ℝ)
    {B B2 Y Yout : Set (Space d)} (hB : B ⊆ B2)
    (hYshell : Y = ball (0 : Space d) 1 \ B2) (hYout : Yout = (ball (0 : Space d) 1)ᶜ)
    (z : ℝ × (Space d × Space d))
    (hz : (z.2.1 ∉ B → w (z.1, z.2.1) = 0) ∧ (z.2.2 ∉ B → w (z.1, z.2.2) = 0)) :
    frozenKernelFullAbsError K t₀ x₀ u w z ≤
      frozenKernelFullMajorant K t₀ x₀ u w m B B2 Y Yout z := by
  let σ := frozenKernelFullSwap d
  let δ := frozenKernelFullDelta K t₀ x₀
  let G := frozenKernelFullAbsError K t₀ x₀ u w
  let F1 := frozenKernelFullNearError K t₀ x₀ u w
  let F2 := frozenKernelFullMeanXError K t₀ x₀ u w m
  let F3 := frozenKernelFullMeanYError K t₀ x₀ u w m
  let F4 := frozenKernelFullExteriorError K t₀ x₀ u w
  let E1 : Set (ℝ × (Space d × Space d)) := Set.univ ×ˢ (B2 ×ˢ B2)
  let E2 : Set (ℝ × (Space d × Space d)) := Set.univ ×ˢ (B ×ˢ Y)
  let E4 : Set (ℝ × (Space d × Space d)) := Set.univ ×ˢ (B ×ˢ Yout)
  let H1 : ℝ × (Space d × Space d) → ℝ := E1.indicator F1
  let H2 : ℝ × (Space d × Space d) → ℝ := E2.indicator (fun z => F2 z + F3 z)
  let H4 : ℝ × (Space d × Space d) → ℝ := E4.indicator F4
  let M := frozenKernelFullMajorant K t₀ x₀ u w m B B2 Y Yout
  have hσvalue (z : ℝ × (Space d × Space d)) : σ z = (z.1, z.2.swap) := rfl
  have hδsym (z : ℝ × (Space d × Space d)) : δ z = δ (σ z) := by
    dsimp [δ]
    rw [hσvalue]
    change (frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
        (K z.1 z.2.1 z.2.2).toReal =
      (frozenKernel K t₀ x₀ z.1 z.2.2 z.2.1).toReal -
        (K z.1 z.2.2 z.2.1).toReal
    rw [kernel_toReal_symm (frozenKernel_isElliptic hK t₀ x₀)
        z.1 z.2.1 z.2.2,
      kernel_toReal_symm hK z.1 z.2.1 z.2.2]
  have hδnonneg : 0 ≤ |δ z| := abs_nonneg _
  have hWnonneg : 0 ≤ |w (z.1, z.2.1)| := abs_nonneg _
  have hWynonneg : 0 ≤ |w (z.1, z.2.2)| := abs_nonneg _
  have hind (E : Set (ℝ × (Space d × Space d))) (F : ℝ × (Space d × Space d) → ℝ)
      (v : ℝ × (Space d × Space d)) (hF : 0 ≤ F v) : 0 ≤ E.indicator F v := by
    by_cases hv : v ∈ E <;> simp [hv, hF]
  have hH1n : 0 ≤ H1 z := hind E1 F1 z (by dsimp [F1, frozenKernelFullNearError]; positivity)
  have hMid (v : ℝ × (Space d × Space d)) : 0 ≤ H2 v :=
    hind E2 _ v (by
      dsimp [F2, F3, frozenKernelFullMeanXError, frozenKernelFullMeanYError]
      positivity)
  have hOut (v : ℝ × (Space d × Space d)) : 0 ≤ H4 v :=
    hind E4 F4 v (by dsimp [F4, frozenKernelFullExteriorError]; positivity)
  have hH2n := hMid z
  have hH2σn := hMid (σ z)
  have hH4n := hOut z
  have hH4σn := hOut (σ z)
  have hrestNear : 0 ≤ H2 z + H4 z + H2 (σ z) + H4 (σ z) := by positivity
  have hrestMid : 0 ≤ H1 z + H4 z + H2 (σ z) + H4 (σ z) := by positivity
  have hrestOuter : 0 ≤ H1 z + H2 z + H2 (σ z) + H4 (σ z) := by positivity
  have hrestRev : 0 ≤ H1 z + H2 z + H4 z + H4 (σ z) := by positivity
  by_cases hx : z.2.1 ∈ B
  · by_cases hy2 : z.2.2 ∈ B2
    · have hx2 : z.2.1 ∈ B2 := hB hx
      have hnear : G z = F1 z := by
        dsimp [G, F1, δ, frozenKernelFullAbsError,
          frozenKernelFullNearError, frozenKernelFullDelta]
        rw [abs_mul, abs_mul]
      have hM1 : H1 z = F1 z := by
        simp [H1, E1, hx2, hy2]
      change G z ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
      rw [hM1, ← hnear]
      linarith [hrestNear]
    · have hyB : z.2.2 ∉ B := fun hyB => hy2 (hB hyB)
      have hwy : w (z.1, z.2.2) = 0 := hz.2 hyB
      by_cases hyUnit : z.2.2 ∈ ball (0 : Space d) 1
      · have hyY : z.2.2 ∈ Y := by
          simpa only [hYshell, mem_sdiff] using And.intro hyUnit hy2
        have htriangle : |u (z.1, z.2.1) - u (z.1, z.2.2)| ≤
            |u (z.1, z.2.1) - m z.1| +
              |u (z.1, z.2.2) - m z.1| := by
          calc
            _ = |(u (z.1, z.2.1) - m z.1) -
                (u (z.1, z.2.2) - m z.1)| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
        have hcross : G z ≤ F2 z + F3 z := by
          dsimp [G, F2, F3, δ, frozenKernelFullAbsError,
            frozenKernelFullMeanXError, frozenKernelFullMeanYError,
            frozenKernelFullDelta]
          rw [hwy, sub_zero, abs_mul, abs_mul]
          calc
            |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                |w (z.1, z.2.1)| * |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                  (K z.1 z.2.1 z.2.2).toReal| ≤
              (|u (z.1, z.2.1) - m z.1| +
                |u (z.1, z.2.2) - m z.1|) *
                  (|w (z.1, z.2.1)| *
                    |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                      (K z.1 z.2.1 z.2.2).toReal|) :=
                by
                  simpa only [δ, frozenKernelFullDelta, mul_assoc] using
                    mul_le_mul_of_nonneg_right htriangle
                      (mul_nonneg hWnonneg hδnonneg)
            _ = _ := by ring
        have hM2 : H2 z = F2 z + F3 z := by
          simp [H2, E2, hyY, hx]
        change G z ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
        rw [hM2]
        linarith [hcross, hrestMid]
      · have hyOut : z.2.2 ∈ Yout := by simpa only [hYout, mem_compl_iff] using hyUnit
        have hcross : G z = F4 z := by
          dsimp [G, F4, δ, frozenKernelFullAbsError,
            frozenKernelFullExteriorError, frozenKernelFullDelta]
          rw [hwy, sub_zero, abs_mul, abs_mul]
        have hM4 : H4 z = F4 z := by simp [H4, E4, hx, hyOut]
        change G z ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
        rw [hM4, hcross]
        linarith [hrestOuter]
  · by_cases hy : z.2.2 ∈ B
    · by_cases hx2 : z.2.1 ∈ B2
      · have hy2 : z.2.2 ∈ B2 := hB hy
        have hnear : G z = F1 z := by
          dsimp [G, F1, δ, frozenKernelFullAbsError,
            frozenKernelFullNearError, frozenKernelFullDelta]
          rw [abs_mul, abs_mul]
        have hM1 : H1 z = F1 z := by simp [H1, E1, hx2, hy2]
        change G z ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
        rw [hM1, ← hnear]
        linarith [hrestNear]
      · have hxB : z.2.1 ∉ B := fun hxB => hx2 (hB hxB)
        have hwx : w (z.1, z.2.1) = 0 := hz.1 hxB
        by_cases hxUnit : z.2.1 ∈ ball (0 : Space d) 1
        · have hxY : z.2.1 ∈ Y := by
            simpa only [hYshell, mem_sdiff] using And.intro hxUnit hx2
          have htriangle : |u (z.1, z.2.1) - u (z.1, z.2.2)| ≤
              |u (z.1, z.2.2) - m z.1| +
                |u (z.1, z.2.1) - m z.1| := by
            calc
              _ = |(u (z.1, z.2.1) - m z.1) -
                  (u (z.1, z.2.2) - m z.1)| := by congr 1; ring
              _ ≤ |u (z.1, z.2.1) - m z.1| +
                  |u (z.1, z.2.2) - m z.1| := abs_sub _ _
              _ = _ := add_comm _ _
          have hcross : G z ≤ F2 (σ z) + F3 (σ z) := by
            change |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
                (w (z.1, z.2.1) - w (z.1, z.2.2)) * δ z| ≤
              |u (z.1, z.2.2) - m z.1| * |w (z.1, z.2.2)| *
                  |δ (σ z)| +
                |u (z.1, z.2.1) - m z.1| * |w (z.1, z.2.2)| *
                  |δ (σ z)|
            rw [hδsym z]
            rw [hwx, zero_sub, abs_mul, abs_mul, abs_neg]
            calc
              |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.2)| * |δ (σ z)| ≤
                (|u (z.1, z.2.2) - m z.1| +
                  |u (z.1, z.2.1) - m z.1|) *
                    (|w (z.1, z.2.2)| * |δ (σ z)|) := by
                simpa only [mul_assoc] using
                  mul_le_mul_of_nonneg_right htriangle
                    (mul_nonneg hWynonneg (abs_nonneg (δ (σ z))))
              _ = _ := by ring
          have hM2 : H2 (σ z) = F2 (σ z) + F3 (σ z) := by
            simp [H2, E2, hσvalue, hxY, hy]
          change G z ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
          rw [hM2]
          linarith [hcross, hrestRev]
        · have hxOut : z.2.1 ∈ Yout := by simpa only [hYout, mem_compl_iff] using hxUnit
          have hcross : G z = F4 (σ z) := by
            change |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
                (w (z.1, z.2.1) - w (z.1, z.2.2)) * δ z| =
              |u (z.1, z.2.2) - u (z.1, z.2.1)| *
                |w (z.1, z.2.2)| *
                  |δ (σ z)|
            rw [hδsym z]
            rw [hwx, zero_sub, abs_mul, abs_mul, abs_neg,
              abs_sub_comm (u (z.1, z.2.1)) (u (z.1, z.2.2))]
          have hM4 : H4 (σ z) = F4 (σ z) := by
            simp [H4, E4, hσvalue, hy, hxOut]
          change G z ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
          rw [hM4, hcross]
          linarith [hrestRev]
    · have hwx : w (z.1, z.2.1) = 0 := hz.1 hx
      have hwy : w (z.1, z.2.2) = 0 := hz.2 hy
      have hGzero : G z = 0 := by
        dsimp [G, frozenKernelFullAbsError]
        rw [hwx, hwy]
        simp only [sub_self, mul_zero, zero_mul, abs_zero]
      change G z ≤ M z
      rw [hGzero]
      change 0 ≤ H1 z + H2 z + H4 z + H2 (σ z) + H4 (σ z)
      positivity

private theorem frozenKernelFull_density_aestronglyMeasurable
    {s lambda Lambda : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (t₀ : ℝ) (x₀ : Space d) (I : Set ℝ) (u w : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ Set.univ)))
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ Set.univ))) :
    AEStronglyMeasurable
      (fun z : ℝ × (Space d × Space d) =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (w (z.1, z.2.1) - w (z.1, z.2.2)) * frozenKernelFullDelta K t₀ x₀ z)
      (((volume : Measure ℝ).restrict I).prod (volume : Measure (Space d × Space d))) := by
  let μt : Measure ℝ := volume.restrict I
  let ν : Measure (Space d × Space d) := volume
  let τ := μt.prod ν
  let δ := frozenKernelFullDelta K t₀ x₀
  have hST : (volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ) = μt.prod (volume : Measure (Space d)) := by
    dsimp only [μt]
    rw [spacetime_restrict_eq_prod I Set.univ, Measure.restrict_univ]
  have hp1 : QuasiMeasurePreserving
      (fun z : ℝ × (Space d × Space d) => (z.1, z.2.1)) τ
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    rw [hST]
    dsimp only [τ, ν]
    rw [space_pair_volume_eq_prod]
    exact QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_fst
  have hp2 : QuasiMeasurePreserving
      (fun z : ℝ × (Space d × Space d) => (z.1, z.2.2)) τ
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    rw [hST]
    dsimp only [τ, ν]
    rw [space_pair_volume_eq_prod]
    exact QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_snd
  have hδ : Measurable δ := by
    dsimp [δ, frozenKernelFullDelta]
    exact (ENNReal.measurable_toReal.comp
      (frozenKernel_measurable hK t₀ x₀)).sub
      (ENNReal.measurable_toReal.comp hK.1)
  exact (((hu.comp_quasiMeasurePreserving hp1).sub
    (hu.comp_quasiMeasurePreserving hp2)).mul
    ((hw.comp_quasiMeasurePreserving hp1).sub
      (hw.comp_quasiMeasurePreserving hp2))).mul hδ.aestronglyMeasurable

/-- The full pairing is bounded by the sum of the near, shell and exterior errors. -/
theorem frozenKernel_fullPair_from_fourErrors
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (t₀ : ℝ) (x₀ : Space d) (I : Set ℝ)
    (B B2 Y Yout : Set (Space d))
    (hYshell : Y = ball (0 : Space d) 1 \ B2)
    (hYout : Yout = (ball (0 : Space d) 1)ᶜ)
    (u w : SpaceTime d → ℝ) (m : ℝ → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hw : AEStronglyMeasurable w
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hB : B ⊆ B2)
    (hBmeas : MeasurableSet B) (hB2meas : MeasurableSet B2)
    (hYmeas : MeasurableSet Y) (hYoutMeas : MeasurableSet Yout)
    (hF1 : Integrable (frozenKernelFullNearError K t₀ x₀ u w)
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2))))
    (hF2 : Integrable (frozenKernelFullMeanXError K t₀ x₀ u w m)
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y))))
    (hF3 : Integrable (frozenKernelFullMeanYError K t₀ x₀ u w m)
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y))))
    (hF4 : Integrable (frozenKernelFullExteriorError K t₀ x₀ u w)
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout))))
    (hwzero : ∀ᵐ z ∂((volume : Measure (ℝ × (Space d × Space d))).restrict
        (I ×ˢ Set.univ)),
        (z.2.1 ∉ B → w (z.1, z.2.1) = 0) ∧
          (z.2.2 ∉ B → w (z.1, z.2.2) = 0))
    (A : ℝ) (hregionalBound :
      (∫ z, frozenKernelFullNearError K t₀ x₀ u w z
        ∂(((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2)))) +
        2 * (∫ z, frozenKernelFullMeanXError K t₀ x₀ u w m z
          ∂(((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
        2 * (∫ z, frozenKernelFullMeanYError K t₀ x₀ u w m z
          ∂(((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
        2 * (∫ z, frozenKernelFullExteriorError K t₀ x₀ u w z
          ∂(((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout)))) ≤ A) :
    Integrable
      (fun z : ℝ × (Space d × Space d) =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (w (z.1, z.2.1) - w (z.1, z.2.2)) *
          ((frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
            (K z.1 z.2.1 z.2.2).toReal))
      ((volume : Measure (ℝ × (Space d × Space d))).restrict
        (I ×ˢ Set.univ)) ∧
    (∫ z : ℝ × (Space d × Space d),
      |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (w (z.1, z.2.1) - w (z.1, z.2.2)) *
        ((frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
          (K z.1 z.2.1 z.2.2).toReal)|
      ∂((volume : Measure (ℝ × (Space d × Space d))).restrict
        (I ×ˢ Set.univ))) ≤ A := by
  classical
  let μt : Measure ℝ := (volume : Measure ℝ).restrict I
  let ν : Measure (Space d × Space d) := volume
  let τ : Measure (ℝ × (Space d × Space d)) := μt.prod ν
  let σ := frozenKernelFullSwap d
  let δ := frozenKernelFullDelta K t₀ x₀
  let G := frozenKernelFullAbsError K t₀ x₀ u w
  let F1 := frozenKernelFullNearError K t₀ x₀ u w
  let F2 := frozenKernelFullMeanXError K t₀ x₀ u w m
  let F3 := frozenKernelFullMeanYError K t₀ x₀ u w m
  let F4 := frozenKernelFullExteriorError K t₀ x₀ u w
  let E1 : Set (ℝ × (Space d × Space d)) := Set.univ ×ˢ (B2 ×ˢ B2)
  let E2 : Set (ℝ × (Space d × Space d)) := Set.univ ×ˢ (B ×ˢ Y)
  let E4 : Set (ℝ × (Space d × Space d)) := Set.univ ×ˢ (B ×ˢ Yout)
  let H1 : ℝ × (Space d × Space d) → ℝ := E1.indicator F1
  let H2 : ℝ × (Space d × Space d) → ℝ := E2.indicator (fun z => F2 z + F3 z)
  let H4 : ℝ × (Space d × Space d) → ℝ := E4.indicator F4
  let M := frozenKernelFullMajorant K t₀ x₀ u w m B B2 Y Yout
  let μfull : Measure (ℝ × (Space d × Space d)) :=
    (volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ Set.univ)
  have hfull : μfull = τ := by
    dsimp only [μfull, τ, μt, ν]
    rw [Measure.volume_eq_prod ℝ (Space d × Space d),
      ← Measure.restrict_prod_eq_prod_univ]
  have hE1 : MeasurableSet E1 := MeasurableSet.univ.prod (hB2meas.prod hB2meas)
  have hE2 : MeasurableSet E2 := MeasurableSet.univ.prod (hBmeas.prod hYmeas)
  have hE4 : MeasurableSet E4 := MeasurableSet.univ.prod (hBmeas.prod hYoutMeas)
  have hτregion1 : τ.restrict E1 = μt.prod
      ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2)) := by
    dsimp only [τ, ν, E1]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hτregion2 : τ.restrict E2 = μt.prod
      ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)) := by
    dsimp only [τ, ν, E2]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hτregion4 : τ.restrict E4 = μt.prod
      ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout)) := by
    dsimp only [τ, ν, E4]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hH1 : Integrable H1 τ := by
    apply (integrable_indicator_iff hE1).2
    change Integrable F1 (τ.restrict E1)
    rw [hτregion1]
    exact hF1
  have hH2 : Integrable H2 τ := by
    apply (integrable_indicator_iff hE2).2
    change Integrable (fun z => F2 z + F3 z) (τ.restrict E2)
    rw [hτregion2]
    exact hF2.add hF3
  have hH4 : Integrable H4 τ := by
    apply (integrable_indicator_iff hE4).2
    change Integrable F4 (τ.restrict E4)
    rw [hτregion4]
    exact hF4
  have hswapMP : MeasurePreserving σ τ τ := by
    dsimp [σ, frozenKernelFullSwap, τ, μt, ν]
    convert (MeasurePreserving.id ((volume : Measure ℝ).restrict I)).prod
      (Measure.measurePreserving_swap
        (μ := (volume : Measure (Space d)))
        (ν := (volume : Measure (Space d)))) using 1
    funext z
    rfl
  have hM : Integrable M τ := by
    change Integrable (H1 + H2 + H4 + H2 ∘ σ + H4 ∘ σ) τ
    exact (((hH1.add hH2).add hH4).add
      (hswapMP.integrable_comp_of_integrable hH2)).add
      (hswapMP.integrable_comp_of_integrable hH4)
  have hzeroPair : ∀ᵐ z ∂τ,
      (z.2.1 ∉ B → w (z.1, z.2.1) = 0) ∧
      (z.2.2 ∉ B → w (z.1, z.2.2) = 0) := by
    rw [← hfull]
    exact hwzero
  have hGleM : ∀ᵐ z ∂τ, G z ≤ M z :=
    hzeroPair.mono (frozenKernelFull_abs_le_majorant hK t₀ x₀ u w m hB hYshell hYout)
  have hDInt := hM.mono' (frozenKernelFull_density_aestronglyMeasurable hK t₀ x₀ I u w hu hw)
    (hGleM.mono fun z hz => by
      rw [Real.norm_eq_abs]
      exact hz)
  have hGint : Integrable G τ := hDInt.abs
  have hτint1 : (∫ z, H1 z ∂τ) =
      ∫ z, F1 z ∂(μt.prod
        ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2))) := by
    dsimp only [H1]
    rw [integral_indicator hE1, hτregion1]
  have hτint2 : (∫ z, H2 z ∂τ) =
      (∫ z, F2 z ∂(μt.prod
        ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
      (∫ z, F3 z ∂(μt.prod
        ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) := by
    dsimp only [H2]
    rw [integral_indicator hE2, hτregion2, integral_add hF2 hF3]
  have hτint4 : (∫ z, H4 z ∂τ) =
      ∫ z, F4 z ∂(μt.prod
        ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout))) := by
    dsimp only [H4]
    rw [integral_indicator hE4, hτregion4]
  have hτswap2 : (∫ z, (H2 ∘ σ) z ∂τ) = ∫ z, H2 z ∂τ := by
    exact hswapMP.integral_comp σ.measurableEmbedding H2
  have hτswap4 : (∫ z, (H4 ∘ σ) z ∂τ) = ∫ z, H4 z ∂τ := by
    exact hswapMP.integral_comp σ.measurableEmbedding H4
  have hMInt : (∫ z, M z ∂τ) =
      (∫ z, F1 z ∂(μt.prod
          ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2)))) +
        2 * (∫ z, F2 z ∂(μt.prod
          ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
        2 * (∫ z, F3 z ∂(μt.prod
          ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
        2 * (∫ z, F4 z ∂(μt.prod
          ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout)))) := by
    change (∫ z, (H1 + H2 + H4 + H2 ∘ σ + H4 ∘ σ) z ∂τ) = _
    rw [integral_add' (((hH1.add hH2).add hH4).add
        (hswapMP.integrable_comp_of_integrable hH2))
        (hswapMP.integrable_comp_of_integrable hH4),
      integral_add' ((hH1.add hH2).add hH4)
        (hswapMP.integrable_comp_of_integrable hH2),
      integral_add' (hH1.add hH2) hH4, integral_add' hH1 hH2,
      hτswap2, hτswap4, hτint1, hτint2, hτint4]
    ring
  change Integrable _ μfull ∧ (∫ z, G z ∂μfull) ≤ A
  rw [hfull]
  exact ⟨hDInt, (integral_mono_ae hGint hM hGleM).trans (hMInt.trans_le hregionalBound)⟩

/-- Section-wise vanishing outside the test region gives vanishing in both
spatial arguments on the full time-pair product. -/
theorem frozenKernel_fullPair_zero_outside
    (I : Set ℝ) (B : Set (Space d)) (hB : MeasurableSet B) (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ Set.univ)))
    (hwzero : ∀ᵐ t ∂((volume : Measure ℝ).restrict I),
      (fun x => w (t, x)) =ᵐ[(volume : Measure (Space d)).restrict Bᶜ] (fun _ => 0)) :
    ∀ᵐ z ∂((volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ Set.univ)),
      (z.2.1 ∉ B → w (z.1, z.2.1) = 0) ∧
        (z.2.2 ∉ B → w (z.1, z.2.2) = 0) := by
  let μt : Measure ℝ := volume.restrict I
  let W : SpaceTime d → ℝ := hw.mk w
  have hWsection : ∀ᵐ t ∂μt,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [μt, Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have hWzeroSection : ∀ᵐ t ∂μt,
      (fun x => W (t, x)) =ᵐ[(volume : Measure (Space d)).restrict Bᶜ]
        (fun _ => 0) := by
    filter_upwards [hWsection, hwzero] with t hrep hzero
    exact (hrep.filter_mono (ae_mono Measure.restrict_le_self)).symm.trans hzero
  have hWzeroProduct : W =ᵐ[μt.prod
      ((volume : Measure (Space d)).restrict Bᶜ)] (fun _ => 0) := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hw.measurable_mk measurable_const)).2
    exact hWzeroSection
  have hWzeroSpacetime : W =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Bᶜ)] (fun _ => 0) := by
    rw [spacetime_restrict_eq_prod I Bᶜ]
    exact hWzeroProduct
  have hWrepresentative : w =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] W :=
    hw.ae_eq_mk
  have hWrepresentativeExterior : w =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Bᶜ)] W :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl) (Set.subset_univ _)) hWrepresentative
  have hwzeroExterior : w =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Bᶜ)] (fun _ => 0) :=
    hWrepresentativeExterior.trans hWzeroSpacetime
  let μST : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)
  have hwzeroRestricted : w =ᵐ[μST.restrict (Set.univ ×ˢ Bᶜ)] (fun _ => 0) := by
    dsimp only [μST]
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod
      hB.compl)]
    have hsets : (Set.univ ×ˢ Bᶜ) ∩ (I ×ˢ Set.univ) = I ×ˢ Bᶜ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, and_true]
      exact and_comm
    rw [hsets]
    exact hwzeroExterior
  have hwzeroGlobal : ∀ᵐ z ∂μST, z.2 ∉ B → w z = 0 := by
    have h := (ae_restrict_iff'
      (MeasurableSet.univ.prod hB.compl)).1
        hwzeroRestricted
    filter_upwards [h] with z hz
    intro hzB
    exact hz ⟨Set.mem_univ _, hzB⟩
  let μTriple : Measure (ℝ × (Space d × Space d)) :=
    (volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ Set.univ)
  have htriple : μTriple = μt.prod
      (volume : Measure (Space d × Space d)) := by
    dsimp only [μTriple, μt]
    rw [Measure.volume_eq_prod ℝ (Space d × Space d),
      ← Measure.restrict_prod_eq_prod_univ]
  have hST : μST = μt.prod (volume : Measure (Space d)) := by
    dsimp only [μST, μt]
    rw [spacetime_restrict_eq_prod I Set.univ, Measure.restrict_univ]
  have hprojX : QuasiMeasurePreserving
      (fun z : ℝ × (Space d × Space d) => (z.1, z.2.1)) μTriple μST := by
    rw [htriple, hST, space_pair_volume_eq_prod]
    exact QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_fst
  have hprojY : QuasiMeasurePreserving
      (fun z : ℝ × (Space d × Space d) => (z.1, z.2.2)) μTriple μST := by
    rw [htriple, hST, space_pair_volume_eq_prod]
    exact QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_snd
  have hwzeroPair : ∀ᵐ z ∂μTriple,
      (z.2.1 ∉ B → w (z.1, z.2.1) = 0) ∧
        (z.2.2 ∉ B → w (z.1, z.2.2) = 0) := by
    have hx := hprojX.ae hwzeroGlobal
    have hy := hprojY.ae hwzeroGlobal
    filter_upwards [hx, hy] with z hx hy
    exact ⟨hx, hy⟩
  exact hwzeroPair

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
