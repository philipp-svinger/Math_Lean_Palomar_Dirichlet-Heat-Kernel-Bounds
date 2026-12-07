/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.HalfspaceCompactHsSmoothDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm

/-! Smooth half-space density applied to the time-integrated raw tensor equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

private theorem tensor_spatial_integral_eq_full
    {d : ℕ} {D : Set (Space d)} (hD : MeasurableSet D)
    (v φ : Space d → ℝ) (hφ : φ =ᵐ[volume.restrict Dᶜ] 0) :
    (∫ x in D, v x * φ x) = ∫ x : Space d, v x * φ x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(ae_restrict_iff' hD.compl).mp hφ] with x hx hxD
  simp [hx hxD]

private def bufferedTensorValue
    {d : ℕ} (I : Set ℝ) (D : Set (Space d)) (K : Kernel d)
    (u : SpaceTime d → ℝ) (η ζ : ℝ → ℝ) (φ : Space d → ℝ) : ℝ :=
  -(∫ t in I, ζ t * ∫ x in D, u (t, x) * φ x) +
    (∫ t in I, η t * energyForm K t (fun x => u (t, x)) φ)

private theorem buffered_tensor_eval_of_spatial_rep
    {d : ℕ} {s : ℝ} {D : Set (Space d)} (hD : MeasurableSet D)
    (I : Set ℝ) (K : Kernel d) (u : SpaceTime d → ℝ) (η ζ : ℝ → ℝ)
    (v : HsZero d s D) (φ : Space d → ℝ)
    (hRep : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] φ) :
    bufferedTensorValue I D K u η ζ (Hs.toL2 s (v : Hs d s)) =
      bufferedTensorValue I univ K u η ζ φ := by
  have hφZero : φ =ᵐ[volume.restrict Dᶜ] 0 :=
    hRep.restrict.symm.trans (HsZero.exterior_ae_zero s D v)
  have hTime (t : ℝ) :
      (∫ x in D, u (t, x) * Hs.toL2 s (v : Hs d s) x) =
        ∫ x : Space d, u (t, x) * φ x := by
    calc
      _ = ∫ x in D, u (t, x) * φ x :=
        integral_congr_ae (hRep.restrict.mono fun _ hx => congrArg (_ * ·) hx)
      _ = _ := tensor_spatial_integral_eq_full hD _ _ hφZero
  have hForm (t : ℝ) :
      energyForm K t (fun x => u (t, x)) (Hs.toL2 s (v : Hs d s)) =
        energyForm K t (fun x => u (t, x)) φ :=
    energyForm_congr_ae K t EventuallyEq.rfl hRep
  simp only [bufferedTensorValue, hTime, hForm, Measure.restrict_univ]

private theorem closed_zero_image_mem_of_tendsto
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (hS : IsClosed (S : Set V)) (F : S →L[ℝ] ℝ)
    (q : ℕ → V) (p : V) (hConv : Tendsto q atTop (𝓝 p))
    (hZero : ∀ n, ∃ w : S, F w = 0 ∧ (w : V) = q n) :
    ∃ w : S, F w = 0 ∧ (w : V) = p := by
  let A : Set S := {w | F w = 0}
  have hA : IsClosed A := isClosed_eq F.continuous continuous_const
  have hClosed : IsClosed (Subtype.val '' A) := hS.isClosedEmbedding_subtypeVal.isClosedMap A hA
  exact hClosed.mem_of_tendsto hConv (Eventually.of_forall hZero)

private theorem buffered_tensor_transfer_from_larger_cap
    {d : ℕ} {s : ℝ} {D E : Set (Space d)}
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    (I : Set ℝ) (K : Kernel d) (u : SpaceTime d → ℝ) (η ζ : ℝ → ℝ)
    (p : HsZero d s D) (q : HsZero d s E)
    (hRep : (Hs.toL2 s (q : Hs d s) : Space d → ℝ) =ᵐ[volume] Hs.toL2 s (p : Hs d s))
    (hZero : bufferedTensorValue I E K u η ζ (Hs.toL2 s (q : Hs d s)) = 0) :
    bufferedTensorValue I D K u η ζ (Hs.toL2 s (p : Hs d s)) = 0 := by
  let f : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hEqE := buffered_tensor_eval_of_spatial_rep hE I K u η ζ q f hRep
  have hEqD := buffered_tensor_eval_of_spatial_rep hD I K u η ζ p f EventuallyEq.rfl
  exact hEqD.trans (hEqE.symm.trans hZero)

private theorem supported_graph_in_zero_image
    {d : ℕ} {s : ℝ} {E : Set (Space d)} (hE : MeasurableSet E)
    (I : Set ℝ) (K : Kernel d) (u : SpaceTime d → ℝ) (η ζ : ℝ → ℝ)
    (F : HsZero d s E →L[ℝ] ℝ)
    (hF : ∀ q : HsZero d s E,
      F q = bufferedTensorValue I E K u η ζ (Hs.toL2 s (q : Hs d s)))
    (φ : Space d → ℝ) (hMem : MemHs s φ) (hSupport : Function.support φ ⊆ E)
    (hSmooth : bufferedTensorValue I univ K u η ζ φ = 0) :
    ∃ q : HsZero d s E, F q = 0 ∧ (q : Hs d s) = Hs.ofMemHs s φ hMem := by
  let q := HsZero.ofMemHs_support s E hE φ hMem hSupport
  have hQ : (q : Hs d s) = Hs.ofMemHs s φ hMem := rfl
  have hRep : (Hs.toL2 s (q : Hs d s) : Space d → ℝ) =ᵐ[volume] φ := by
    rw [hQ]
    exact Hs.ofMemHs_ae s φ hMem
  exact ⟨q, (hF q).trans ((buffered_tensor_eval_of_spatial_rep hE I K u η ζ q φ hRep).trans
    hSmooth), hQ⟩

private theorem buffered_tensor_zero_of_approximation
    {d : ℕ} {s : ℝ} {D E : Set (Space d)}
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    (I : Set ℝ) (K : Kernel d) (u : SpaceTime d → ℝ) (η ζ : ℝ → ℝ)
    (F : HsZero d s E →L[ℝ] ℝ)
    (hF : ∀ q : HsZero d s E,
      F q = bufferedTensorValue I E K u η ζ (Hs.toL2 s (q : Hs d s)))
    (p : HsZero d s D) (φ : ℕ → Space d → ℝ)
    (hMem : ∀ n, MemHs s (φ n)) (hSupport : ∀ n, Function.support (φ n) ⊆ E)
    (hConverge : Tendsto (fun n => Hs.ofMemHs s (φ n) (hMem n)) atTop (𝓝 (p : Hs d s)))
    (hSmooth : ∀ n, bufferedTensorValue I univ K u η ζ (φ n) = 0) :
    bufferedTensorValue I D K u η ζ (Hs.toL2 s (p : Hs d s)) = 0 := by
  have hImage := closed_zero_image_mem_of_tendsto (HsZero d s E) (isClosed_HsZero s E) F
    (fun n => Hs.ofMemHs s (φ n) (hMem n)) (p : Hs d s) hConverge
    (fun n => supported_graph_in_zero_image hE I K u η ζ F hF (φ n) (hMem n)
      (hSupport n) (hSmooth n))
  obtain ⟨q, hZero, hEq⟩ := hImage
  have hRep : (Hs.toL2 s (q : Hs d s) : Space d → ℝ) =ᵐ[volume] Hs.toL2 s (p : Hs d s) := by
    rw [hEq]
  exact buffered_tensor_transfer_from_larger_cap hD hE I K u η ζ p q hRep
    ((hF q).symm.trans hZero)

/-- Continuity in the energy norm and spatial density extend a smooth
tensor identity on the larger cap to every zero-exterior energy factor
on the original cap. All time terms use the original function. -/
theorem halfspace_buffered_tensor_identity_of_smooth
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (ν : Space d) (hν : ‖ν‖ = 1) (R : ℝ) (hR : 0 < R)
    (I : Set ℝ) (K : Kernel d) (u : SpaceTime d → ℝ)
    (η ζ : ℝ → ℝ) :
    let H : Set (Space d) := {x | 0 < inner ℝ x ν}
    let D := ball (0 : Space d) R ∩ H
    let E := ball (0 : Space d) (R + 3) ∩ H
    ∀ F : HsZero d s E →L[ℝ] ℝ,
      (∀ q : HsZero d s E,
        F q = -(∫ t in I, ζ t * ∫ x in E, u (t, x) * Hs.toL2 s (q : Hs d s) x) +
          ∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (q : Hs d s))) →
      (∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ E →
        -(∫ t in I, ζ t * ∫ x : Space d, u (t, x) * φ x) +
          (∫ t in I, η t * energyForm K t (fun x => u (t, x)) φ) = 0) →
      ∀ p : HsZero d s D,
        -(∫ t in I, ζ t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x) +
          (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) = 0 := by
  intro H D E F hF hSmooth p
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hD : MeasurableSet D := (isOpen_ball.inter hH).measurableSet
  have hE : MeasurableSet E := (isOpen_ball.inter hH).measurableSet
  obtain ⟨φ, hMem, hSmoothφ, hConverge⟩ :=
    exists_halfspace_compact_smooth_hs_approximation hd hs hs₁ ν hν R hR p
  have hSmoothValue (n : ℕ) : bufferedTensorValue I univ K u η ζ (φ n) = 0 := by
    simpa only [bufferedTensorValue, Measure.restrict_univ] using
      hSmooth (φ n) (hSmoothφ n).1 (hSmoothφ n).2.1 (hSmoothφ n).2.2
  have hZero := buffered_tensor_zero_of_approximation hD hE I K u η ζ F hF p φ hMem
    (fun n => (subset_tsupport _).trans (hSmoothφ n).2.2) hConverge hSmoothValue
  exact hZero

end MathLeanDirichletHeatKernelBounds.Internal.Variational
