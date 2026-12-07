/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.GlobalZeroExteriorEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates

/-! Vanishing of scalar half-line solutions on the global Sobolev carrier. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- The almost-everywhere statement on the global Sobolev carrier needs no
continuity or polynomial growth assumption. The weak equation is tested on
all bounded positive intervals, and the original negative exterior is zero. -/
theorem halfline_global_sobolev_harmonic_vanishes
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel 1) (hK : IsEllipticKernel s lower upper K) (t : ℝ)
    (v : ℝ → ℝ) (hL : MemLp v 2 volume)
    (hE : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
      ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hz : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hform : ∀ r : ℝ, 0 < r → ∀ p : HsZero 1 s ({z : Space 1 | 0 < z 0} ∩ ball 0 r),
      energyForm K t (fun z => v (z 0)) (Hs.toL2 s (p : Hs 1 s)) = 0) :
    v =ᵐ[volume] 0 := by
  let u (z : Space 1) := v (z 0)
  let H := {z : Space 1 | 0 < z 0}
  obtain ⟨hcoord, hsingle⟩ := one_dimensional_coordinate_measurePreserving
  have hu : MemHs s u := (one_dimensional_memHs_iff_scalar s u).mpr (by
    simpa only [u, PiLp.single_eq_same] using And.intro hL hE)
  have hH : MeasurableSet H := (isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)).measurableSet
  have hpre : (fun z : Space 1 => z 0) ⁻¹' Iic 0 = Hᶜ := by
    ext x
    exact not_lt.symm
  have hExt : 0 < (volume : Measure (Space 1)) Hᶜ := by
    rw [← hpre, hcoord.measure_preimage measurableSet_Iic.nullMeasurableSet, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  have huZero : u =ᵐ[volume.restrict Hᶜ] 0 := by
    apply (ae_restrict_iff' hH.compl).mpr
    have h := hcoord.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Iic).mp hz)
    filter_upwards [h] with z hz' hneg
    exact hz' (le_of_not_gt hneg)
  have hvZero := global_zero_exterior_harmonic_vanishes (by decide) hs hs₁ hlower hupper
    K hK t H hH hExt u hu huZero hform
  change ∀ᵐ x : ℝ ∂volume, v x = 0
  simpa only [u, PiLp.single_eq_same, Pi.zero_apply] using hsingle.quasiMeasurePreserving.ae hvZero

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
