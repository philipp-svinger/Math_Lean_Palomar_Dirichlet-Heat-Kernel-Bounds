/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceTransposeDensity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEndpointDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Pointwise composition for the continuous whole-space Cauchy densities. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped InnerProductSpace

variable {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
  (hlower : 0 < lower) (hupper : lower ≤ upper)
  {K : Kernel d} (hK : IsEllipticKernel s lower upper K)

private theorem continuous_row_action {a b : ℝ} (hab : a < b)
    (p : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le))
    (f : WholeSpaceL2 d) : Continuous (fun x => ∫ y, p.density (x,y) * f y) := by
  obtain ⟨q, hq, hrows, _, _, hrep⟩ := wholeSpace_endpoint_density_exists
    hd hs hs₁ hlower hupper hK hab
  have he : ∀ g : WholeSpaceL2 d, ∀ᵐ x ∂volume,
      wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le g x =
        ∫ y, q (x,y) * g y := fun g => (hrep g).2
  let q' : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le) :=
    ⟨q, hq, wholeSpace_endpoint_density_nonnegative hd hs hs₁ hlower hupper hK hab hq he,
      hrows, he⟩
  have eq' : p.density = q := funext fun z =>
    wholeSpace_density_eq_of_same_operator p q' z.1 z.2
  simpa only [eq'] using (show Continuous (fun x => ∫ y, q (x,y) * f y) from (hrep f).1)

/-- For every pair of spatial points, the product in the composition is
absolutely integrable, and its integral is the full-interval density. -/
theorem wholeSpace_cauchy_chapman_kolmogorov {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (p : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b (hac.trans hcb).le))
    (q : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a c hac.le))
    (r : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper c b hcb.le))
    (x y : Space d) :
    Integrable (fun z => r.density (x,z) * q.density (z,y)) volume ∧
      p.density (x,y) = ∫ z, r.density (x,z) * q.density (z,y) := by
  let hR := IsEllipticKernel.reverse hK a c
  obtain ⟨_, _, hchoose⟩ := dirichlet_cauchy_pointwise_comparison_exists hd hs hs₁ hlower hupper
  let qR := Classical.choose (hchoose _ hR a c hac)
  have ht (z w : Space d) := wholeSpace_endpoint_density_transpose
    hd hs hs₁ hlower hupper hK hac q qR z w
  have hcol : MemLp (fun z => q.density (z,y)) 2 volume := by
    simpa only [fun z => ht z y] using qR.row_memLp y
  refine ⟨(r.row_memLp x).integrable_mul hcol, ?_⟩
  let U := wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a c hac.le
  let B := wholeSpaceEndpointEvolution hd hs hs₁ hR hlower hupper a c hac.le
  let L := (r.row_memLp x).toLp (fun z => r.density (x,z))
  let P := (p.row_memLp x).toLp (fun z => p.density (x,z))
  have hL : (L : Space d → ℝ) =ᵐ[volume] fun z => r.density (x,z) := (r.row_memLp x).coeFn_toLp
  have hP : (P : Space d → ℝ) =ᵐ[volume] fun z => p.density (x,z) := (p.row_memLp x).coeFn_toLp
  have hRiesz : P = B L := by
    apply ext_inner_right ℝ
    intro f
    have hcomp : wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper c b hcb.le (U f) =
        wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b (hac.trans hcb).le f :=
      evolution_compose _ _ a c b hac.le hcb.le f
    have he : (fun w => ∫ z, p.density (w,z) * f z) =ᵐ[volume]
        fun w => ∫ z, r.density (w,z) * U f z := by
      filter_upwards [p.represents f, r.represents (U f)] with w hp hr
      exact hp.symm.trans ((congrArg (fun l : WholeSpaceL2 d => l w) hcomp.symm).trans hr)
    have heq := Measure.eq_of_ae_eq he
      (continuous_row_action hd hs hs₁ hlower hupper hK (hac.trans hcb) p f)
      (continuous_row_action hd hs hs₁ hlower hupper hK hcb r (U f))
    calc
      _ = ∫ z, p.density (x,z) * f z := (l2_inner_eq_integral_mul P f).trans
        (integral_congr_ae (hP.mono fun z hz => congrArg (· * f z) hz))
      _ = ∫ z, r.density (x,z) * U f z := congrFun heq x
      _ = ⟪L, U f⟫_ℝ := (integral_congr_ae (hL.symm.mono fun z hz =>
        congrArg (· * U f z) hz)).trans (l2_inner_eq_integral_mul L (U f)).symm
      _ = ⟪U f, L⟫_ℝ := real_inner_comm _ _
      _ = ⟪f, B L⟫_ℝ := wholeSpace_evolution_reflected_adjoint hd hs hs₁ hK hlower hupper hac f L
      _ = _ := real_inner_comm _ _
  have hre : (fun z => p.density (x,z)) =ᵐ[volume] fun z => ∫ w, qR.density (z,w) * L w := by
    have hB := qR.represents L
    change (B L : Space d → ℝ) =ᵐ[volume] _ at hB
    rw [← hRiesz] at hB
    exact hP.symm.trans hB
  have hc := Measure.eq_of_ae_eq hre (p.continuous_density.comp
    (continuous_const.prodMk continuous_id)) (continuous_row_action hd hs hs₁ hlower hupper hR hac
      qR L)
  refine (congrFun hc y).trans (integral_congr_ae ?_)
  filter_upwards [hL] with z hz
  rw [hz, ht z y, mul_comm]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
