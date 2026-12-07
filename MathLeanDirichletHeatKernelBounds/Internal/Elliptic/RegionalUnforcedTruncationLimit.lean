/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RegionalOnePhaseLimit
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ExteriorTailForcingBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.TruncationRelativeEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.TruncationOnePhaseComparison

/-! The regional one-phase limit with forcing produced from the actual
exterior data and the actual truncation comparison. The original unforced
relative comparison and exterior tail budget remain explicit sequence data.
No minimizer or scaling adapter is asserted here. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Produce the exterior forcing from the original sequence, transfer the
literal unforced comparison through ball truncation, then apply regional
compactness and the aligned kernel limit. The forcing is twice the exterior
integral, so its coefficient in the unhalved comparison is two. -/
theorem regional_bounded_truncation_unforced_onePhase_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : 0 < r) (hrR : r < 2 * R)
    (vn : ℕ → Space d → ℝ)
    (hvn : ∀ n, MemLocalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n))
    (B E : ℝ) (hB : ∀ n, ‖(hvn n).2.1.toLp (vn n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n)).toReal ≤ E)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)),
      |vn n x| ≤ C)
    (hglobal : ∀ n, AEMeasurable (vn n) (volume : Measure (Space d)))
    (A : ℝ) (hA : 0 ≤ A)
    (hTailBudget : ∀ n, weightedTailNorm s (vn n) ≤ ENNReal.ofReal A)
    (hnonnegExt : ∀ n,
      ∀ᵐ y ∂((volume : Measure (Space d)).restrict (ball x₀ r)ᶜ),
        0 ≤ vn n y)
    (α : ℝ) (D U : Set (Space d)) (hD : IsC1AlphaDomain α D)
    (hα : α ∈ Ioo 0 1) (hb : Bornology.IsBounded D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (hUT : U ⊆ ball x₀ r)
    (ε M : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hM : ∀ n, 0 ≤ M n) (hMt : Tendsto M atTop (𝓝 0))
    (hcomparison : ∀ n, ∀ w : HsZero d s D, ∀ c : ℝ, 0 ≤
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0
          (fun x => vn n x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => vn n x + c * Hs.toL2 s (w : Hs d s) x) z -
        energyIntegrand (fun _ : ℝ => Kn n) 0 (vn n) (vn n) z) +
      M n * ((volume (D ∩ {x | 0 < vn n x +
        c * Hs.toL2 s (w : Hs d s) x})).toReal -
        (volume (D ∩ {x | 0 < vn n x})).toReal) + ε n) :
    let forcing : ℕ → Space d → ℝ := fun n x =>
      2 * ∫ y in (ball x₀ r)ᶜ, vn n y * (Kn n x y).toReal
    ∃ Cforce : ℝ, 0 < Cforce ∧
      ∃ (f : ℕ → Lp ℝ 2 (volume.restrict D))
        (uInf : Space d → ℝ)
        (fInf : Lp ℝ 2 (volume.restrict D))
        (Kinf : Space d → Space d → ℝ≥0∞)
        (σ : ℕ → ℕ),
        (∀ n, MemLp (forcing n) 2 (volume.restrict D)) ∧
        (∀ n, ((f n : Space d → ℝ) =ᵐ[volume.restrict D] forcing n) ∧
          ∀ᵐ x ∂(volume.restrict D), 0 ≤ f n x ∧ f n x ≤ Cforce * A) ∧
        StrictMono σ ∧
        AEMeasurable uInf (volume : Measure (Space d)) ∧
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)ᶜ),
          uInf x = 0) ∧
        weightedTailNorm s uInf < ⊤ ∧
        (∀ᵐ x ∂(volume.restrict D), 0 ≤ fInf x ∧ fInf x ≤ Cforce * A) ∧
        IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
        (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
        (∀ᵐ x ∂(volume : Measure (Space d)),
          Tendsto (fun n => ((ball x₀ r).indicator (vn (σ n))) x)
            atTop (𝓝 (uInf x))) ∧
        Tendsto (fun n => weightedTailNorm s
          (fun x => (ball x₀ r).indicator (vn (σ n)) x - uInf x))
          atTop (𝓝 0) ∧
        (∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (f (σ n))) atTop (𝓝 (ℓ fInf))) ∧
        MemLocalEnergy s D U uInf ∧
        ∀ w : HsZero d s D,
          Integrable (energyIntegrand (fun _ : ℝ => Kinf) 0 uInf
            (Hs.toL2 s (w : Hs d s))) volume ∧
          Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
            (volume.restrict D) ∧
          4 * energyForm (fun _ : ℝ => Kinf) 0 uInf
            (Hs.toL2 s (w : Hs d s)) =
            2 * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := by
  classical
  dsimp only
  let forcing : ℕ → Space d → ℝ := fun n x =>
    2 * ∫ y in (ball x₀ r)ᶜ, vn n y * (Kn n x y).toReal
  have hDsubU : D ⊆ U := subset_closure.trans hDU
  have hDsubBall : D ⊆ ball x₀ r := hDsubU.trans hUT
  have hDT : closure D ⊆ ball x₀ r := hDU.trans hUT
  have hBallSubLarge : ball x₀ r ⊆ ball x₀ (2 * R) := by
    intro x hx
    exact mem_ball.mpr ((mem_ball.mp hx).trans hrR)
  have hDsubLarge : D ⊆ ball x₀ (2 * R) := hDsubBall.trans hBallSubLarge
  have hsepBall : ∀ x ∈ D, ∀ y ∈ (ball x₀ r)ᶜ, δ ≤ ‖x - y‖ := by
    intro x hx y hy
    apply hsep x hx y
    intro hyU
    exact hy (hUT hyU)
  -- The producer chooses this constant from geometry and the ellipticity
  -- upper bound before any kernel, index, or exterior datum is instantiated.
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    separated_exterior_tail_forcing_bounds hd s lower upper hs0 hlower hupper
      D (ball x₀ r) hb hD.1.measurableSet isOpen_ball.measurableSet δ hδ hsepBall
  have hTailFinite (n : ℕ) : weightedTailNorm s (vn n) < ⊤ :=
    (hTailBudget n).trans_lt ENNReal.ofReal_lt_top
  have hTailReal (n : ℕ) : (weightedTailNorm s (vn n)).toReal ≤ A := by
    calc
      (weightedTailNorm s (vn n)).toReal ≤ (ENNReal.ofReal A).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTailBudget n)
      _ = A := ENNReal.toReal_ofReal hA
  have hforceN (n : ℕ) :=
    hforce (fun _ : ℝ => Kn n) (hK n) 0 (vn n) (hglobal n).restrict
      (hTailFinite n)
  have hforcingMemLp (n : ℕ) :
      MemLp (forcing n) 2 (volume.restrict D) := by
    simpa only [forcing] using (hforceN n).2.2.2.1
  have hforcingNonneg (n : ℕ) (x : Space d) (hx : x ∈ D) :
      0 ≤ forcing n x := by
    simpa only [forcing] using (hforceN n).2.2.2.2 (hnonnegExt n) x hx
  have hforcingBound (n : ℕ) (x : Space d) (hx : x ∈ D) :
      |forcing n x| ≤ Cforce * A := by
    calc
      |forcing n x| ≤ Cforce * (weightedTailNorm s (vn n)).toReal := by
        simpa only [forcing] using (hforceN n).2.1 x hx
      _ ≤ Cforce * A :=
        mul_le_mul_of_nonneg_left (hTailReal n) hCforce.le
  let f : ℕ → Lp ℝ 2 (volume.restrict D) :=
    fun n => (hforcingMemLp n).toLp (forcing n)
  have hfCoe (n : ℕ) :
      ((f n : Space d → ℝ) =ᵐ[volume.restrict D] forcing n) := by
    change (((hforcingMemLp n).toLp (forcing n) : Space d → ℝ) =ᵐ[
      volume.restrict D] forcing n)
    exact (hforcingMemLp n).coeFn_toLp
  have hfforceBound (n : ℕ) :
      ∀ᵐ x ∂(volume.restrict D), 0 ≤ f n x ∧ f n x ≤ Cforce * A := by
    filter_upwards [hfCoe n, ae_restrict_mem hD.1.measurableSet] with x hxeq hxD
    constructor
    · rw [hxeq]
      exact hforcingNonneg n x hxD
    · rw [hxeq]
      exact (abs_le.mp (hforcingBound n x hxD)).2
  have hlocalEnergy (n : ℕ) : MemLocalEnergy s D (ball x₀ r) (vn n) := by
    refine ⟨(hvn n).1.mono_measure
        (Measure.restrict_mono_set volume hBallSubLarge),
      (hvn n).2.1.mono_measure
        (Measure.restrict_mono_set volume hDsubLarge), ?_⟩
    exact (fractionalEnergy_mono s (vn n) hDsubLarge hBallSubLarge).trans_lt
      (hvn n).2.2
  let wn : ℕ → Space d → ℝ := fun n => (ball x₀ r).indicator (vn n)
  have hminTrunc : ∀ n, ∀ w : HsZero d s D, ∀ c : ℝ, 0 ≤
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0
          (fun x => wn n x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => wn n x + c * Hs.toL2 s (w : Hs d s) x) z -
        energyIntegrand (fun _ : ℝ => Kn n) 0 (wn n) (wn n) z) -
        2 * ∫ x in D, f n x *
          ((wn n x + c * Hs.toL2 s (w : Hs d s) x) - wn n x)) +
        M n * ((volume (D ∩ {x | 0 < wn n x +
          c * Hs.toL2 s (w : Hs d s) x})).toReal -
          (volume (D ∩ {x | 0 < wn n x})).toReal) + ε n := by
    intro n w c
    let wFun : Space d → ℝ := Hs.toL2 s (w : Hs d s)
    have hwFun : MemHs s wFun := Hs.memHs_rep s (w : Hs d s)
    have hwZero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
        wFun x = 0 := by
      filter_upwards [HsZero.exterior_ae_zero s D w] with x hx
      exact hx
    have hcmp := localEnergy_indicator_relative_onePhase_comparison
      hd hs0 (hK n) hlower hupper 0 D (ball x₀ r) hb hD.1.measurableSet
      isOpen_ball.measurableSet hDT δ hδ hsepBall (vn n) wFun
      (hlocalEnergy n) (hglobal n).restrict (hTailFinite n) hwFun hwZero
      (M n) (ε n) c (hcomparison n w c)
    have hforceIntegral :
        (∫ x in D,
          (2 * ∫ y in (ball x₀ r)ᶜ, vn n y * (Kn n x y).toReal) *
            ((ball x₀ r).indicator (vn n) x + c * wFun x -
              (ball x₀ r).indicator (vn n) x)) =
          ∫ x in D, f n x *
            ((ball x₀ r).indicator (vn n) x + c * wFun x -
              (ball x₀ r).indicator (vn n) x) := by
      apply integral_congr_ae
      filter_upwards [hfCoe n] with x hx
      change forcing n x * _ = f n x * _
      rw [← hx]
    have hineq := hcmp.2.2.2.2
    rw [hforceIntegral] at hineq
    simpa only [wn] using hineq
  have hFnonneg : 0 ≤ Cforce * A := mul_nonneg hCforce.le hA
  obtain ⟨uInf, fInf, Kinf, σ, hσ, huMeas, huZero, huTail, hfInf,
      hKinf, htransInf, haeσ, hweightedσ, hweakσ, hlocalInf, htests⟩ :=
    regional_bounded_truncation_relative_onePhase_limit
      hd hs0 hs1 hlower hupper Kn hK htrans x₀ R hR r hr hrR vn hvn B E hB hE
      C hC hbound α D U hD hα hb hU hDU δ hδ hsep hUT f (Cforce * A)
      hFnonneg hfforceBound 2 ε M hε hM hMt hminTrunc
  exact ⟨Cforce, hCforce, f, uInf, fInf, Kinf, σ,
    hforcingMemLp, fun n => ⟨hfCoe n, hfforceBound n⟩,
    hσ, huMeas, huZero, huTail, hfInf, hKinf, htransInf, haeσ,
    hweightedσ, hweakσ, hlocalInf, htests⟩

end MathLeanDirichletHeatKernelBounds.Internal
