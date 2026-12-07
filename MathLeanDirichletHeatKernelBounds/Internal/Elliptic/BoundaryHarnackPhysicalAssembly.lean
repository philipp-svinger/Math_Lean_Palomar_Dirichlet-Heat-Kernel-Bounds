/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackHalfAssembly
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackPhysicalChart
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackChartTransport
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackPhysicalData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackCutoffUnitData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackCutoffPair
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedKernel
import Mathlib.Tactic.FinCases

/-! Physical boundary charts with the actual cutoff components. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- On each physical boundary chart the two cutoff triples have the same
global kernel. Their quotient estimate uses the actual denominator at the
inner scale and extends to the closure of the corresponding physical cap. -/
theorem boundary_harnack_boundary_charts_exists
    {d : ℕ} {s α σ β lower upper L : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hβ : 0 < β) (hβσ : β ≤ σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hL : 0 < L)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (hβqr : β ≤ s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
    (hβp : β ≤ s - 2 * s * invExponent p)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) :
    let Q := cylinder s Ω (1 / 2)
    let Data := BoundaryHarnackUnitProblem s σ lower upper p q r Ω L
    ∀ z ∈ closure Q, z.2 ∈ frontier Ω →
      ∃ (W P : Set (SpaceTime d)) (C : ℝ),
        IsOpen W ∧ z ∈ W ∧ Q ∩ W ⊆ P ∧ 0 < C ∧
        ∀ a : Data, ∃ V : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn P (fun w => a.u₁ w / a.u₂ w) V ∧
          parabolicHolderNorm s β (closure P) V ≤ ENNReal.ofReal C := by
  intro Q Data
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hσ : 0 < σ := hβ.trans_le hβσ
  have hα₁ : α ≤ 1 := (hαs.trans hs₁).le
  obtain ⟨R, hR, hR₁, hCharts⟩ := boundary_harnack_physical_charts_exists hd hs hα hα₁ Ω hΩ
  let b : ℝ := R * (1 / 2)
  have hb : 0 < b := mul_pos hR (by norm_num)
  have hbR : b ≤ R := by dsimp only [b]; linarith only [hR]
  have hb₁ : b ≤ 1 := hbR.trans hR₁
  intro z hz hzΩ
  obtain ⟨t₀, O, W, D, hW, hzW, hCover, hParent, hTimes, hSpace, hΩ₁, h₀, hD, hIn, hOut⟩ :=
    hCharts z hz hzΩ
  let X₀ := spatialAffine z.2 R hR O
  let X := spatialAffine z.2 b hb O
  let P₀ := spacetimeAffine t₀ z.2 R s hR O
  let P := spacetimeAffine t₀ z.2 b s hb O
  let Ω₀ := X₀ ⁻¹' Ω
  let Ω₁ := X ⁻¹' Ω
  obtain ⟨hΩEq, hComp⟩ := boundary_harnack_half_scale_affine_comp s t₀ z.2 hR O Ω
  have hΩ₀ : IsC1AlphaDomain α Ω₀ := hΩ.preimage_spatialAffine hα.le z.2 R hR O
  let A := centeredCylinder s Ω t₀ z.2 (b * (1 / 8))
  obtain ⟨hFit, hAmbient⟩ := boundary_harnack_quarter_of_half_fits hs hR Ω t₀ z.2 hParent
  obtain ⟨Ca, hCa, hCaFin, hNormalize⟩ := boundary_harnack_physical_data_exists
    (α := α) hs hs₁ hds hσ hlower hupper hp hq hr hGap R (7 / 8)
    hR hR₁ (by norm_num) (by norm_num)
  let B := L * b ^ s
  have hB : 0 < B := mul_pos hL (Real.rpow_pos_of_pos hb _)
  obtain ⟨Cpatch, Ccut, _, hCcut, _, _, hCut⟩ := boundary_harnack_cutoff_unit_data_exists
    hs hs₁ hds hσ hσs hlower hupper hp hq hr hGap Ω₀ hΩ₀.1
  let Λ := max upper (Cpatch * upper)
  have hΛ : lower ≤ Λ := hupper.trans (le_max_left _ _)
  let N := Ccut * Ca
  have hN : 0 < N := mul_pos hCcut hCa
  let J := Ioo (-1 : ℝ) 0
  let Ball := ball (0 : Space d) 1
  let aR : ℝ := 1 / 2
  have haR : 0 < aR := by norm_num [aR]
  let O₁ := LinearIsometryEquiv.refl ℝ (Space d)
  let X₁ := spatialAffine (0 : Space d) aR haR O₁
  let P₁ := spacetimeAffine 0 (0 : Space d) aR s haR O₁
  let Ωin := X₁ ⁻¹' Ω₀
  change Ωin = Ω₁ at hΩEq
  have hΩin : IsC1AlphaDomain α Ωin := hΩEq.symm ▸ hΩ₁
  have h₀in : (0 : Space d) ∈ frontier Ωin := hΩEq.symm ▸ h₀
  have hIn' : Ωin ∩ ball 0 1 ⊆ D := hΩEq.symm ▸ hIn
  have hOut' : D ⊆ Ωin ∩ ball 0 2 := hΩEq.symm ▸ hOut
  obtain ⟨C, hC, hPair⟩ := boundary_harnack_holder_of_cutoff_pair_exists
    hs hs₁ hds hα hαs hβ hβσ hσs hlower hΛ
    ((show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans hp.le) hq hr hβqr hβp
    Ωin D hΩin hD h₀in hIn' hOut' hN hB
  refine ⟨W, A, b ^ (-β) * C, hW, hzW, hCover,
    mul_pos (Real.rpow_pos_of_pos hb _) hC, ?_⟩
  intro a
  classical
  let u : Fin 2 → SpaceTime d → ℝ := Fin.cases a.u₁ (fun _ => a.u₂)
  let f : Fin 2 → SpaceTime d → ℝ := Fin.cases a.f₁ (fun _ => a.f₂)
  let K₀ := rescaleKernel a.K s t₀ z.2 R hR O
  let Kp := patchedKernel K₀ s lower upper hlower hupper
  let K₁ := rescaleKernel Kp s 0 (0 : Space d) aR haR O₁
  let U₀ (i : Fin 2) (w : SpaceTime d) := u i (P₀ w)
  let F₀ (i : Fin 2) (w : SpaceTime d) := R ^ (2 * s) * f i (P₀ w)
  let U (i : Fin 2) (w : SpaceTime d) := u i (P w)
  let budget (i : Fin 2) := eLpNorm (U₀ i) 2 (volume.restrict (cylinder s Ω₀ 1)) +
    tailTimeNorm p J s (1 / 2) 0 (U₀ i) + mixedLpNorm q r J (Ω₀ ∩ Ball) (F₀ i)
  have hOuter (i : Fin 2) : IsWeakSolution s K₀ J (Ω₀ ∩ Ball) (U₀ i) (F₀ i) ∧
      U₀ i =ᵐ[volume.restrict (J ×ˢ (Ball \ Ω₀))] 0 ∧
      IsEllipticKernel s lower upper K₀ ∧ IsHolderKernelOn s σ upper (cylinder s univ 1) K₀ ∧
      budget i ≤ ENNReal.ofReal Ca := by
    fin_cases i
    · exact hNormalize Ω hΩ t₀ z.2 O hSpace hTimes
        a.K a.elliptic a.holder a.u₁ a.f₁ a.weak₁ a.zero₁ a.norm₁
    · exact hNormalize Ω hΩ t₀ z.2 O hSpace hTimes
        a.K a.elliptic a.holder a.u₂ a.f₂ a.weak₂ a.zero₂ a.norm₂
  obtain ⟨hK₁, hK₁H, hDecompose⟩ := hCut K₀ (hOuter 0).2.2.1 (hOuter 0).2.2.2.1
  let CutData (m n : ℝ≥0∞) (v g : SpaceTime d → ℝ) :=
    let M := eLpNorm v ∞ (volume.restrict (J ×ˢ univ))
    let F := mixedLpNorm m n J (Ωin ∩ Ball) g
    IsWeakSolution s K₁ J (Ωin ∩ Ball) v g ∧
      v =ᵐ[volume.restrict (J ×ˢ (Ball \ Ωin))] 0 ∧
      M < ∞ ∧ F < ∞ ∧ M.toReal + F.toReal ≤ N
  have hTriples (i : Fin 2) : ∃ v w₁ w₂ f g₁ g₂ : SpaceTime d → ℝ,
      CutData q r v f ∧ CutData p ∞ w₁ g₁ ∧ CutData p ∞ w₂ g₂ ∧
      U i =ᵐ[volume.restrict (J ×ˢ Ball)] fun w => v w + w₁ w + w₂ w := by
    obtain ⟨hW, hZero, _, _, hBudget⟩ := hOuter i
    have hFin := ENNReal.add_lt_top.mp (hBudget.trans_lt hCaFin)
    have hTail := (ENNReal.add_lt_top.mp hFin.1).2
    have hReal : (budget i).toReal ≤ Ca :=
      (ENNReal.toReal_mono hCaFin.ne hBudget).trans_eq (ENNReal.toReal_ofReal hCa.le)
    have hCost : Ccut * (budget i).toReal ≤ N := mul_le_mul_of_nonneg_left hReal hCcut.le
    obtain ⟨_, v, w₁, w₂, hv, hw₁, hw₂, hvZero, hw₁Zero, hw₂Zero, hvM, hvF,
      hw₁M, hw₁F, hw₂M, hw₂F, hvN, hw₁N, hw₂N, hSum⟩ :=
      hDecompose (U₀ i) (F₀ i) hW hZero hTail hFin.2
    refine ⟨v, w₁, w₂, _, _, _, ⟨hv, hvZero, hvM, hvF, hvN.trans hCost⟩,
      ⟨hw₁, hw₁Zero, hw₁M, hw₁F, hw₁N.trans hCost⟩,
      ⟨hw₂, hw₂Zero, hw₂M, hw₂F, hw₂N.trans hCost⟩, ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball :
      MeasurableSet (J ×ˢ Ball))] with w hw
    exact ((hSum w hw.2).trans (congrArg (u i) (hComp w))).symm
  choose v w₁ w₂ g g₁ g₂ hV hW₁ hW₂ hRecon using hTriples
  have hLower : ∀ᵐ w ∂volume.restrict (cylinder s Ωin (1 / 4)),
      B * boundaryDistance Ωin w.2 ^ s ≤ U 1 w := by
    rw [hΩEq]
    exact boundary_harnack_affine_denominator_lower hb (by norm_num : (0 : ℝ) ≤ 1 / 4)
      Ω hΩ.1 t₀ z.2 O a.u₂ a.U₂ (cylinder s univ 1) a.representative hAmbient
      (fun w hw => a.lower w (hFit hw))
  obtain ⟨V, hRep, hClosed, hNorm⟩ := hPair K₁ hK₁ hK₁H U v w₁ w₂ g g₁ g₂
    hV hW₁ hW₂ hRecon hLower
  have hRep' : IsContinuousRepresentativeOn (cylinder s Ω₁ (1 / 8))
      (fun w => a.u₁ (P w) / a.u₂ (P w)) V := by
    rw [← hΩEq]
    exact hRep
  have hNorm' : parabolicHolderNorm s β (closure (cylinder s Ω₁ (1 / 8))) V ≤
      ENNReal.ofReal C := by rwa [← hΩEq]
  have hClosed' : ContinuousOn V (closure (cylinder s Ω₁ (1 / 8))) := by rwa [← hΩEq]
  obtain ⟨hPhysicalRep, _, hPhysicalNorm⟩ := closed_cylinder_holder_affine_pushforward
    hs hβ.le Ω t₀ z.2 hb hb₁ O (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (fun w => a.u₁ w / a.u₂ w) V C hRep' hClosed' hNorm'
  exact ⟨fun w => V (P.symm w), hPhysicalRep, hPhysicalNorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
