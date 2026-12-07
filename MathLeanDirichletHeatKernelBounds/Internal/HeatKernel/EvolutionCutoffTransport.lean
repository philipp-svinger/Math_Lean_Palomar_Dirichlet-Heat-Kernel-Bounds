/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedLipschitzMultiplication
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Derivative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Compatible cutoff maps for a whole-space energy path and its local trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal NNReal InnerProductSpace

/-- A bounded Lipschitz multiplier supported in an open set maps the
global energy space into its zero-exterior energy space. -/
def boundedLipschitzMulHsZeroCLM {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (hs₁ : s < 1) (D : Set (Space d)) (hD : MeasurableSet D)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (hZero : ∀ x ∉ D, m x = 0) :
    Hs d s →L[ℝ] HsZero d s D :=
  (boundedLipschitzMulHsCLM hd hs hs₁ m M hM hLip).codRestrict
    (HsZero d s D) (by
      intro u
      apply Lp.ext
      let v := boundedLipschitzMulHsCLM hd hs hs₁ m M hM hLip u
      change (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 Dᶜ
        (Hs.toL2 s v) : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
          ((0 : Lp ℝ 2 (volume.restrict Dᶜ)) : Space d → ℝ)
      have hRep := (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s v)).trans
        (boundedLipschitzMulHsCLM_ae hd hs hs₁ m M hM hLip u).restrict
      filter_upwards [hRep, ae_restrict_mem hD.compl,
        Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict Dᶜ)] with x hx hxD hz
      exact hx.trans (by rw [hZero x hxD, zero_mul, hz, Pi.zero_apply]))

private theorem cutoff_l2_inner_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    (m : X → ℝ) (hZero : ∀ x ∉ D, m x = 0)
    (f g : Lp ℝ 2 μ) (fD gD : Lp ℝ 2 (μ.restrict D)) (v : X → ℝ)
    (hf : (fD : X → ℝ) =ᵐ[μ.restrict D] fun x => m x * f x)
    (hg : (gD : X → ℝ) =ᵐ[μ.restrict D] v)
    (hv : (g : X → ℝ) =ᵐ[μ] fun x => m x * v x) :
    ⟪fD, gD⟫_ℝ = ⟪f, g⟫_ℝ := by
  calc
    ⟪fD, gD⟫_ℝ = ∫ x in D, fD x * gD x ∂μ := l2_inner_eq_integral_mul fD gD
    _ = ∫ x in D, f x * (m x * v x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf, hg] with x hx hy
      rw [hx, hy]
      ring
    _ = ∫ x, f x * (m x * v x) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => f x * (m x * v x))
        (fun x hx => by simp only [hZero x hx, zero_mul, mul_zero])
    _ = ∫ x, f x * g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
    _ = ⟪f, g⟫_ℝ := (l2_inner_eq_integral_mul f g).symm

/-- A localized energy path and trace commute with the inclusions.
The local pivot paired with a test equals the global pivot paired with
the same test multiplied by the spatial cutoff. -/
theorem boundedLipschitz_cutoff_energy_maps {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (hZero : ∀ x ∉ D, m x = 0) :
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let S := energyTriple hd s hs hs₁ D hD
    let Bg := boundedLipschitzMulHsCLM hd hs hs₁ m M hM hLip
    let B := boundedLipschitzMulHsZeroCLM hd hs hs₁ D hD.measurableSet m M hM hLip hZero
    let R := LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
    let A := R.comp (boundedLipschitzMulL2CLM m M hM hLip)
    let C := Bg.comp (HsZero d s D).subtypeL
    (∀ u, S.inclusion (B u) = A (T.inclusion u)) ∧
      (∀ h v, S.pivot (A h) v = T.pivot h (C v)) := by
  intro T S Bg B R A C
  constructor
  · intro u
    have hId := congrArg (fun J : Hs d s →L[ℝ] Lp ℝ 2
          (volume : Measure (Space d)) => J u)
        (boundedLipschitzMulHs_toL2_commute hd hs hs₁ m M hM hLip)
    exact congrArg R hId
  · intro h v
    change ⟪A h, S.inclusion v⟫_ℝ = ⟪h, T.inclusion (C v)⟫_ℝ
    have hA : (A h : Space d → ℝ) =ᵐ[volume.restrict D] fun x => m x * h x :=
      (LpToLpRestrictCLM_coeFn ℝ D (boundedLipschitzMulL2CLM m M hM hLip h)).trans
        (boundedLipschitzMulL2CLM_ae m M hM hLip h).restrict
    have hV : (S.inclusion v : Space d → ℝ) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
      LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
    have hC : (T.inclusion (C v) : Space d → ℝ) =ᵐ[volume]
        fun x => m x * Hs.toL2 s (v : Hs d s) x :=
      boundedLipschitzMulHsCLM_ae hd hs hs₁ m M hM hLip (v : Hs d s)
    exact cutoff_l2_inner_eq m hZero h (T.inclusion (C v)) (A h) (S.inclusion v)
      (Hs.toL2 s (v : Hs d s)) hA hV hC

section HilbertTriples

variable {V V' H H' : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- A compatible spatial map transports the weak time derivative, using
the paired test map on the dual. -/
theorem hasEnergyTimeDerivative_compLp_of_pivot
    (T : HilbertTriple V H) (S : HilbertTriple V' H') (I : Set ℝ)
    (B : V →L[ℝ] V') (A : H →L[ℝ] H') (C : V' →L[ℝ] V)
    (hIncl : ∀ u, S.inclusion (B u) = A (T.inclusion u))
    (hPivot : ∀ h v, S.pivot (A h) v = T.pivot h (C v))
    {u : Lp V 2 (volume.restrict I)}
    {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)}
    (hu : HasEnergyTimeDerivative T I u g) :
    HasEnergyTimeDerivative S I (B.compLp u)
      (((ContinuousLinearMap.compL ℝ V' V ℝ).flip C).compLp g) := by
  intro η hη hSupp hηI v
  let F : (V →L[ℝ] ℝ) →L[ℝ] (V' →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V' V ℝ).flip C
  have hU := ContinuousLinearMap.coeFn_compLp B u
  have hG := ContinuousLinearMap.coeFn_compLp F g
  have hLeft : (∫ t in I, deriv η t * S.pivot (S.inclusion (B.compLp u t)) v) =
      ∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) (C v) := by
    apply integral_congr_ae
    filter_upwards [hU] with t ht
    rw [ht, hIncl, hPivot]
  have hRight : (∫ t in I, η t * F.compLp g t v) =
      ∫ t in I, η t * g t (C v) := by
    apply integral_congr_ae
    filter_upwards [hG] with t ht
    rw [ht]
    rfl
  change -(∫ t in I, deriv η t * S.pivot (S.inclusion (B.compLp u t)) v) =
    ∫ t in I, η t * F.compLp g t v
  rw [hLeft, hRight]
  exact hu η hη hSupp hηI (C v)

end HilbertTriples

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
