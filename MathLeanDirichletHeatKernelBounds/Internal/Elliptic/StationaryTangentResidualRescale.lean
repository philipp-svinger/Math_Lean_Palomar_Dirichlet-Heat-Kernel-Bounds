/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.LocalEnergyAffineTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Actual stationary residual and tangent barrier under the same affine scaling. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- The homogeneous stationary weak equation transports to every open
time interval on the exact dilated cap. -/
theorem centered_stationary_homogeneous_weak_dilate_on_cap
    {d : ℕ} (hd : 0 < d) {s r R a : ℝ} (hs : 0 < s)
    (hr : 0 < r) (_hR : 0 < R) (ha : 0 < a)
    (Ω : Set (Space d)) (K : Space d → Space d → ℝ≥0∞) (u : Space d → ℝ)
    (hWeak : ∀ p q : ℝ, p < q →
      IsWeakSolution s (fun _ : ℝ => K) (Ioo p q) (Ω ∩ ball 0 (r * R))
        (fun z => u z.2) 0) :
    let Ωr : Set (Space d) := {x | r • x ∈ Ω}
    let Kr (x y : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (r • x) (r • y)
    ∀ p q : ℝ, p < q → IsWeakSolution s (fun _ => Kr) (Ioo p q) (Ωr ∩ ball 0 R)
      (fun z => u (r • z.2) / a) 0 := by
  intro Ωr Kr p q hpq
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let X := spatialAffine (0 : Space d) r hr O
  let T := timeAffine 0 r s hr
  let A := spacetimeAffine 0 (0 : Space d) r s hr O
  have hX (x : Space d) : X x = r • x := by simp [X, spatialAffine_apply, O]
  have hX₀ : X 0 = 0 := by simp [hX]
  have hBall : X ⁻¹' ball (0 : Space d) (r * R) = ball 0 R := by
    have h := spatialAffine_preimage_ball (0 : Space d) r hr O (0 : Space d) R
    change X ⁻¹' ball (X 0) (r * R) = _ at h
    rwa [hX₀] at h
  have hD : X ⁻¹' (Ω ∩ ball 0 (r * R)) = Ωr ∩ ball 0 R := by
    rw [preimage_inter, hBall]
    congr 1
    ext x
    simp only [mem_preimage, hX, Ωr, mem_ofPred_eq]
  have hT : T ⁻¹' Ioo (T p) (T q) = Ioo p q := by
    change (timeAffine 0 r s hr) ⁻¹' Ioo (T p) (T q) = _
    rw [timeAffine_preimage_Ioo]
    exact congrArg₂ Ioo (T.symm_apply_apply p) (T.symm_apply_apply q)
  have hTmono : T p < T q := (timeAffineOrderIso 0 r s hr).strictMono hpq
  have hRescale := IsWeakSolution.rescale hd s hs (fun _ => K)
    (Ioo (T p) (T q)) (Ω ∩ ball 0 (r * R)) _ _ (hWeak _ _ hTmono)
    0 0 r a hr ha O
  have hKernel : energyFormScaledKernel (fun _ : ℝ => K) s 0 0 r hr O = (fun _ => Kr) := by
    funext t x y
    change ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (X x) (X y) = Kr x y
    simp only [hX, Kr]
  have hA₂ (z : SpaceTime d) : (A z).2 = X z.2 := rfl
  change IsWeakSolution s (energyFormScaledKernel (fun _ => K) s 0 0 r hr O)
    (T ⁻¹' Ioo (T p) (T q)) (X ⁻¹' (Ω ∩ ball 0 (r * R)))
    (fun z => a⁻¹ * u (A z).2) (fun _ => (r ^ (2 * s) / a) * 0) at hRescale
  change IsWeakSolution s (fun _ => Kr) (Ioo p q) (Ωr ∩ ball 0 R)
    (fun z => u (r • z.2) / a) (fun _ => 0)
  simpa only [hKernel, hT, hD, hA₂, hX, div_eq_mul_inv, mul_comm a⁻¹, mul_zero] using hRescale

/-- The actual planar barrier and the centered stationary residual have
full regional energy. The residual equation holds on the intersection,
and the actual dilated barrier equation holds on its own half-space. -/
theorem stationary_tangent_residual_and_barrier_rescale
    {d : ℕ} (hd : 0 < d) {s r R A q : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hR : 0 < R) (hA : 0 < A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K : Space d → Space d → ℝ≥0∞) (ν : Space d) (u b : Space d → ℝ)
    (hu : Continuous u) (hb : Continuous b)
    (hUL : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hBL : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) b)
    (hU : ∀ p q : ℝ, p < q →
      IsWeakSolution s (fun _ : ℝ => K) (Ioo p q) (Ω ∩ ball 0 (r * R))
        (fun z => u z.2) 0)
    (hB : ∀ p q : ℝ, p < q →
      IsWeakSolution s (fun _ : ℝ => K) (Ioo p q)
        ({x | 0 < inner ℝ x ν} ∩ ball 0 (r * R)) (fun z => b z.2) 0) :
    let H : Set (Space d) := {x | 0 < inner ℝ x ν}
    let D : Set (Space d) := {x | r • x ∈ Ω} ∩ H
    let Kr (x y : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (r • x) (r • y)
    let v (x : Space d) := (u (r • x) - q * b (r • x)) / A
    let p (x : Space d) := b (r • x) / r ^ s
    Continuous v ∧ Continuous p ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v) ∧
      ∀ a b : ℝ, a < b →
        IsWeakSolution s (fun _ => Kr) (Ioo a b) (D ∩ ball 0 R) (fun z => v z.2) 0 ∧
        IsWeakSolution s (fun _ => Kr) (Ioo a b) (H ∩ ball 0 R) (fun z => p z.2) 0 := by
  intro H D Kr v p
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let X := spatialAffine (0 : Space d) r hr O
  have hX (x : Space d) : X x = r • x := by simp [X, spatialAffine_apply, O]
  have hX₀ : X 0 = 0 := by simp [hX]
  have hc : Continuous (fun x : Space d => r • x) := continuous_id.const_smul r
  have hv : Continuous v := ((hu.comp hc).sub (continuous_const.mul (hb.comp hc))).div_const A
  have hp : Continuous p := (hb.comp hc).div_const _
  refine ⟨hv, hp, ?_, ?_⟩
  · intro L hL
    let E := ball (0 : Space d) L
    have hPre : X ⁻¹' ball (0 : Space d) (r * L) = E := by
      have h := spatialAffine_preimage_ball (0 : Space d) r hr O (0 : Space d) L
      change X ⁻¹' ball (X 0) (r * L) = E at h
      rwa [hX₀] at h
    have hLin (c : ℝ) (f : Space d → ℝ)
        (hf : MemLocalEnergy s (ball (0 : Space d) (r * L)) (ball 0 (r * L)) f) :
        MemLocalEnergy s E E (fun x => c * f (r • x)) := by
      have h := MemLocalEnergy.comp_spatialAffine s c (ball (0 : Space d) (r * L))
        (ball 0 (r * L)) measurableSet_ball measurableSet_ball f hf 0 r hr O
      change MemLocalEnergy s (X ⁻¹' ball 0 (r * L)) (X ⁻¹' ball 0 (r * L))
        (fun x => c * f (X x)) at h
      simpa only [hPre, hX] using h
    let U (x : Space d) := A⁻¹ * u (r • x)
    let B (x : Space d) := (-q / A) * b (r • x)
    have hU' := hLin A⁻¹ u (hUL (r * L) (mul_pos hr hL))
    have hB' := hLin (-q / A) b (hBL (r * L) (mul_pos hr hL))
    have heq : v = fun x => U x + B x := by
      funext x
      dsimp only [v, U, B, div_eq_mul_inv]
      ring
    rw [heq]
    refine ⟨hU'.1.add hB'.1, hU'.2.1.add hB'.2.1, ?_⟩
    have huMeas : Measurable U := (continuous_const.mul (hu.comp hc)).measurable
    have hBound := fractionalEnergy_add_le s E E huMeas (w := B)
    exact hBound.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hU'.2.2,
        ENNReal.mul_lt_top (by norm_num) hB'.2.2⟩)
  · intro a b' hab
    have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hD : IsOpen (D ∩ ball (0 : Space d) R) := ((hΩ.preimage hc).inter hH).inter isOpen_ball
    have hHalfSet : {x : Space d | r • x ∈ H} = H := by
      ext x
      change 0 < inner ℝ (r • x) ν ↔ 0 < inner ℝ x ν
      rw [real_inner_smul_left]
      exact mul_pos_iff_of_pos_left hr
    have hUScale := centered_stationary_homogeneous_weak_dilate_on_cap hd hs hr hR hA
      Ω K u hU a b' hab
    have hBScale := centered_stationary_homogeneous_weak_dilate_on_cap hd hs hr hR hA
      H K b hB a b' hab
    have hpScale := centered_stationary_homogeneous_weak_dilate_on_cap hd hs hr hR
      (Real.rpow_pos_of_pos hr s) H K b hB a b' hab
    change IsWeakSolution s (fun _ => Kr) (Ioo a b') ({x | r • x ∈ H} ∩ ball 0 R)
      (fun z => b (r • z.2) / A) 0 at hBScale
    change IsWeakSolution s (fun _ => Kr) (Ioo a b') ({x | r • x ∈ H} ∩ ball 0 R)
      (fun z => p z.2) 0 at hpScale
    rw [hHalfSet] at hBScale hpScale
    have hUcap := IsWeakSolution.restrict_space s (fun _ => Kr) (Ioo a b')
      ({x | r • x ∈ Ω} ∩ ball 0 R) (D ∩ ball 0 R) _ _ hUScale hD
      (inter_subset_inter_left _ inter_subset_left)
    have hBcap := IsWeakSolution.restrict_space s (fun _ => Kr) (Ioo a b')
      (H ∩ ball 0 R) (D ∩ ball 0 R) _ _ hBScale hD
      (inter_subset_inter_left _ inter_subset_right)
    have hRes := Variational.publicWeakSolution_linear_sources hUcap hBcap 1 (-q)
    have hvEq (z : SpaceTime d) : u (r • z.2) / A + -q * (b (r • z.2) / A) = v z.2 := by
      dsimp only [v, div_eq_mul_inv]
      ring
    refine ⟨?_, hpScale⟩
    change IsWeakSolution s (fun _ => Kr) (Ioo a b') (D ∩ ball 0 R) (fun z => v z.2) (fun _ => 0)
    simpa only [one_mul, hvEq, Pi.zero_apply, mul_zero, add_zero] using hRes

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
