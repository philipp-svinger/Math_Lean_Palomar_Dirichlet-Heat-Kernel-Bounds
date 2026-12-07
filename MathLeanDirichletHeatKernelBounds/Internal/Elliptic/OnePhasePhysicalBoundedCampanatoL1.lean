/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePhysicalBoundedCampanato
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SpatialL2OscillationToL1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Literal L1 Campanato decay of the actual bounded one-phase minimum. -/
@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open scoped ENNReal
/-- Cauchy--Schwarz converts the actual quadratic PDE comparison into the
linear mean-oscillation input of the analytic Campanato embedding. -/
theorem onePhase_physical_bounded_campanato_l1_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∀ L : ℝ, 0 < L →
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ L/4 ∧ 0 < C ∧
      ∀ (center : Space d) (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ball center (2*L) ⊆ D →
      ∀ (u : Variational.InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : Variational.InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u y) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z y) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ x₀ : Space d, x₀ ∈ ball center (L/2) →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        IntegrableOn (u : Space d → ℝ) (ball x₀ r) volume ∧
        IntegrableOn (fun x => |u x - ⨍ y in ball x₀ r, u y|)
          (ball x₀ r) volume ∧
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|) ≤
          C*(1+M)^(1/2 : ℝ)*r^((d : ℝ) + (2*s*s / ((d : ℝ) + 4*s))) := by
  intro L hL
  obtain ⟨r₀,C,hr₀,hr₀le,hC,hbound⟩ :=
    onePhase_physical_bounded_campanato_l2_exists hd hs hs1 hlower hupper L hL
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let C₁ : ℝ := (C*V)^(1/2 : ℝ)
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (mul_pos hC hV) _
  refine ⟨r₀,C₁,hr₀,hr₀le,hC₁,?_⟩
  intro center K0 hK htrans D hD hbD hBD u hu M hM hminimum x₀ hx₀ r hr hrr₀
  obtain ⟨huInt,hOscInt,hbudget⟩ :=
    hbound center K0 hK htrans D hD hbD hBD u hu M hM hminimum x₀ hx₀ r hr hrr₀
  have hballD : ball x₀ r ⊆ D := by
    intro y hy
    apply hBD
    have hx : dist x₀ center < L/2 := hx₀
    have hy' : dist y x₀ < r := hy
    change dist y center < 2*L
    have ht := dist_triangle y x₀ center
    have hrle : r ≤ L/4 := hrr₀.trans hr₀le
    linarith only [hx,hy',ht,hrle,hL]
  let μ : Measure (Space d) := volume.restrict (ball x₀ r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huL2 : MemLp (u : Space d → ℝ) 2 μ :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono hballD le_rfl)
  let f : Space d → ℝ := fun x => u x - ⨍ y in ball x₀ r, u y
  have hf : MemLp f 2 μ := huL2.sub (memLp_const (⨍ y in ball x₀ r, u y))
  have hA : 0 ≤ C*(1+M) := mul_nonneg hC.le (by linarith only [hM])
  have hraw := spatial_l2_ball_budget_to_l1 hd x₀ hr hA f hf hbudget
  have hcoeff : (C*(1+M)*V)^(1/2 : ℝ) = C₁*(1+M)^(1/2 : ℝ) := by
    rw [show C*(1+M)*V = (C*V)*(1+M) by ring]
    exact Real.mul_rpow (mul_nonneg hC.le hV.le) (by linarith only [hM])
  change (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|) ≤
    (C*(1+M)*V)^(1/2 : ℝ)*r^((d : ℝ)+(2*s*s/((d : ℝ)+4*s))) at hraw
  rw [hcoeff] at hraw
  exact ⟨huInt,hf.integrable (by norm_num) |>.abs,hraw⟩
end MathLeanDirichletHeatKernelBounds.Internal
