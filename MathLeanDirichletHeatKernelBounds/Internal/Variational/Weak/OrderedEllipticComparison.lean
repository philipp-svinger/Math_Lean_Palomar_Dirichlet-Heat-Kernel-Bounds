/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests

/-! Elliptic comparison from ordered continuous-dual data and the original
separate variational inequalities. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal

/-- An ordered exterior and ordered-source pair of elliptic sub/supersolutions
is ordered almost everywhere in the whole space. The tests are the actual
zero-exterior representatives of their `HsZero` vectors. -/
theorem orderedElliptic_comparison {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) (t : ℝ)
    (u v : Space d → ℝ)
    (hu : MemLocalEnergy s D univ u) (hv : MemLocalEnergy s D univ v)
    (hExterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u x ≤ v x)
    (G_u G_v : HsZero d s D →L[ℝ] ℝ)
    (hSourceOrder : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) → G_u w ≤ G_v w)
    (hSubsolution : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
        energyForm K t u (energyTestRep w) ≤ G_u w)
    (hSupersolution : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
        G_v w ≤ energyForm K t v (energyTestRep w)) :
    u ≤ᵐ[volume] v := by
  obtain ⟨w, hw⟩ := orderedExterior_positivePart_memHsZero s D
    hD.measurableSet u v hu hv hExterior
  let p : Space d → ℝ := fun x => positivePart (u x - v x)
  change (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] p at hw
  have hpos : (0 : Space d → ℝ) ≤ᵐ[volume]
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) := by
    filter_upwards [hw] with x hx
    rw [hx]
    exact le_max_right (u x - v x) 0
  have htestOrder : energyForm K t u (energyTestRep w) ≤
      energyForm K t v (energyTestRep w) :=
    (hSubsolution w hpos).trans
      ((hSourceOrder w hpos).trans (hSupersolution w hpos))
  have htestRep : energyTestRep w =ᵐ[volume] p :=
    (energyTestRep_spec hD.measurableSet w).1.trans hw
  have htestRepU : energyForm K t u p =
      energyForm K t u (energyTestRep w) :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl htestRep.symm
  have htestRepV : energyForm K t v p =
      energyForm K t v (energyTestRep w) :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl htestRep.symm
  have hmono := positivePart_kernel_monotonicity
    (le_trans hlambda.le hlambdaLambda) t (kernel_measurable_fixedTime hK t)
    (fun x y hxy => (hK.2.2 t x y hxy).2)
    D hD.measurableSet u v hu hv hExterior
  have hpositiveEnergy : energyForm K t p p ≤ 0 := by
    calc
      energyForm K t p p ≤ energyForm K t u p - energyForm K t v p := hmono
      _ = energyForm K t u (energyTestRep w) -
          energyForm K t v (energyTestRep w) := by rw [htestRepU, htestRepV]
      _ ≤ 0 := sub_nonpos.mpr htestOrder
  obtain ⟨c, hc, hcoercive⟩ := kernel_uniform_coercivity hd hs D hD hDb
    hK hlambda hlambdaLambda
  have hkernelRep : kernelBilin hd hK hlambda hlambdaLambda D t w w =
      energyForm K t p p := by
    rw [kernelBilin_apply]
    exact energyForm_congr_ae K t hw hw
  have hkernelNonpos : kernelBilin hd hK hlambda hlambdaLambda D t w w ≤ 0 := by
    rw [hkernelRep]
    exact hpositiveEnergy
  have hwNorm : ‖w‖ = 0 := by
    by_contra hne
    have hnormPos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    have hprodPos : 0 < c * ‖w‖ ^ 2 := mul_pos hc (sq_pos_of_pos hnormPos)
    exact (not_lt_of_ge ((hcoercive t w).trans hkernelNonpos)) hprodPos
  have hwZero : w = 0 := norm_eq_zero.mp hwNorm
  have hwRepZero : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (0 : Space d → ℝ) := by
    rw [hwZero]
    change ((0 : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ) =ᵐ[volume] 0
    exact Lp.coeFn_zero ℝ 2 volume
  have hpZero : p =ᵐ[volume] (0 : Space d → ℝ) := hw.symm.trans hwRepZero
  filter_upwards [hpZero] with x hx
  change positivePart (u x - v x) = 0 at hx
  change max (u x - v x) 0 = 0 at hx
  exact sub_nonpos.mp ((le_max_left (u x - v x) 0).trans hx.le)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
