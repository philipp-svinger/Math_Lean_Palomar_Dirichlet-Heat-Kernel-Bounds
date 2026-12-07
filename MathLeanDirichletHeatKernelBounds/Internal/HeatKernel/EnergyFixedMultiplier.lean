/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity

/-! Energy pairing identities for fixed operators compatible with the Hilbert pivot. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set
open Variational
open scoped InnerProductSpace

/-- A fixed self-adjoint pivot multiplier may be moved through the energy
pairing, with the canonical continuous trace retained at both physical
endpoints. -/
theorem energy_identity_fixed_multiplier
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p : energyTimeSubmodule T a b)
    (L : V →L[ℝ] V) (M : H →L[ℝ] H)
    (hintertwine : ∀ v : V, T.inclusion (L v) = M (T.inclusion v))
    (hselfadjoint : ∀ h k : H, ⟪M h, k⟫_ℝ = ⟪h, M k⟫_ℝ)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (2 : ℝ) * (∫ s in r..t, p.val.2 s (L (p.val.1 s))) =
      ⟪energyTraceRep T a b hab p t, M (energyTraceRep T a b hab p t)⟫_ℝ -
        ⟪energyTraceRep T a b hab p r, M (energyTraceRep T a b hab p r)⟫_ℝ := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  let Lu : Lp V 2 μ :=
    ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ) (E := V) (F := V) L p.val.1
  let pullback : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ L
  let Lg : Lp (V →L[ℝ] ℝ) 2 μ :=
    ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) pullback p.val.2
  have hLu : (Lu : ℝ → V) =ᵐ[μ] (fun s => L (p.val.1 s)) :=
    ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V) (F := V) L p.val.1
  have hLg : (Lg : ℝ → V →L[ℝ] ℝ) =ᵐ[μ]
      (fun s => pullback (p.val.2 s)) :=
    ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) pullback p.val.2
  have hPivot (h : H) (v : V) :
      T.pivot (M h) v = T.pivot h (L v) := by
    simpa only [HilbertTriple.pivot_apply, hintertwine v] using
      hselfadjoint h (T.inclusion v)
  have hpW : HasEnergyTimeDerivative T (Ioo a b) p.val.1 p.val.2 := p.property
  have hLuLg : HasEnergyTimeDerivative T (Ioo a b) Lu Lg := by
    intro η hη hηc hηI v
    have hLeft :
        (∫ s in Ioo a b, deriv η s * T.pivot (T.inclusion (Lu s)) v) =
          ∫ s in Ioo a b, deriv η s *
            T.pivot (T.inclusion (p.val.1 s)) (L v) := by
      apply integral_congr_ae
      filter_upwards [hLu] with s hs
      rw [hs, hintertwine, hPivot]
    have hRight :
        (∫ s in Ioo a b, η s * Lg s v) =
          ∫ s in Ioo a b, η s * p.val.2 s (L v) := by
      apply integral_congr_ae
      filter_upwards [hLg] with s hs
      rw [hs]
      rfl
    calc
      -(∫ s in Ioo a b, deriv η s * T.pivot (T.inclusion (Lu s)) v) =
          -(∫ s in Ioo a b, deriv η s *
            T.pivot (T.inclusion (p.val.1 s)) (L v)) := by rw [hLeft]
      _ = ∫ s in Ioo a b, η s * p.val.2 s (L v) :=
        hpW η hη hηc hηI (L v)
      _ = ∫ s in Ioo a b, η s * Lg s v := hRight.symm
  let q : energyTimeSubmodule T a b := ⟨(Lu, Lg), hLuLg⟩
  let hq : ℝ → H := fun s => M (energyTraceRep T a b hab p s)
  have hqCont : ContinuousOn hq (Icc a b) :=
    M.continuous.comp_continuousOn (energyTraceRep_spec T a b hab p).1
  have hqAE : hq =ᵐ[μ] (fun s => T.inclusion (q.val.1 s)) := by
    filter_upwards [(energyTraceRep_spec T a b hab p).2, hLu] with s hs hLs
    change M (energyTraceRep T a b hab p s) = T.inclusion (Lu s)
    rw [hs, hLs]
    exact (hintertwine (p.val.1 s)).symm
  have hqTrace : EqOn hq (energyTraceRep T a b hab q) (Icc a b) :=
    energyTrace_unique T a b hab q.val.1 hq (energyTraceRep T a b hab q)
      hqCont (energyTraceRep_spec T a b hab q).1 hqAE
      (energyTraceRep_spec T a b hab q).2
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hLuRT : (Lu : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo r t)]
      (fun s => L (p.val.1 s)) :=
    ae_restrict_of_ae_restrict_of_subset hsub hLu
  have hLgRT : (Lg : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo r t)]
      (fun s => pullback (p.val.2 s)) :=
    ae_restrict_of_ae_restrict_of_subset hsub hLg
  have hPair :
      (fun s => p.val.2 s (q.val.1 s) + q.val.2 s (p.val.1 s)) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo r t)]
      (fun s => 2 * p.val.2 s (L (p.val.1 s))) := by
    filter_upwards [hLuRT, hLgRT] with s hUs hGs
    change p.val.2 s (Lu s) + Lg s (p.val.1 s) = _
    rw [hUs, hGs]
    change p.val.2 s (L (p.val.1 s)) +
      p.val.2 s (L (p.val.1 s)) =
      2 * p.val.2 s (L (p.val.1 s))
    ring
  have hIBP := energy_integration_by_parts T a b hab p q r t hr ht hrt
  rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] at hIBP
  rw [← hqTrace ht, ← hqTrace hr] at hIBP
  calc
    (2 : ℝ) * (∫ s in r..t, p.val.2 s (L (p.val.1 s))) =
        ∫ s in Ioo r t, 2 * p.val.2 s (L (p.val.1 s)) := by
          rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul]
    _ = ∫ s in Ioo r t,
        (p.val.2 s (q.val.1 s) + q.val.2 s (p.val.1 s)) := integral_congr_ae hPair.symm
    _ = ⟪energyTraceRep T a b hab p t,
          M (energyTraceRep T a b hab p t)⟫_ℝ -
        ⟪energyTraceRep T a b hab p r,
          M (energyTraceRep T a b hab p r)⟫_ℝ := hIBP

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
