/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseLocalCampanato
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ContinuousLocalCampanatoBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual local Hölder control for continuous finite-interaction one-phase
minima. The Campanato estimate is produced from the minimum inside the proof. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Variational
open scoped ENNReal

/-- A continuous one-phase minimum with a local absolute bound has a uniform
Hölder estimate on the closed three-quarter ball. The constant precedes the
kernel, minimizer, phase coefficient and local bound. -/
theorem onePhase_local_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ball (0 : Space d) 2 ⊆ D →
      ∀ (u : InteractionLift d s D),
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        ContinuousOn (u : Space d → ℝ) (ball (0 : Space d) 2) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ H : ℝ, 0 ≤ H →
        (∀ᵐ x ∂volume.restrict (ball (0 : Space d) 2), |u x| ≤ H) →
      ∀ x ∈ closedBall (0 : Space d) (3/4),
        ∀ y ∈ closedBall (0 : Space d) (3/4),
          |u x-u y| ≤ C*(H+Real.sqrt M)*
            ‖x-y‖^(2*s*s/((d : ℝ)+4*s)) := by
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < (d : ℝ)+4*s := by linarith only [hdreal, hs]
  have hbeta : 0 < 2*s*s/((d : ℝ)+4*s) :=
    div_pos (mul_pos (mul_pos (by norm_num) hs) hs) hden
  have hbetas : 2*s*s/((d : ℝ)+4*s) < s := by
    apply (div_lt_iff₀ hden).2
    nlinarith only [mul_pos hdreal hs, sq_pos_of_pos hs]
  obtain ⟨r₀, Ccamp, hr₀, hr₀le, hCcamp, hcamp⟩ :=
    onePhase_local_campanato_l1_exists hd hs hs1 hlower hupper
  obtain ⟨Cembed, hCembed, hembed⟩ :=
    Elliptic.continuous_local_campanato_holder_bound_exists hd
      (2*s*s/((d : ℝ)+4*s)) hbeta (hbetas.trans hs1) r₀ hr₀ hr₀le
  refine ⟨Cembed*(1+Ccamp), mul_pos hCembed (by linarith only [hCcamp]), ?_⟩
  intro K0 hK htrans D hD hbD hBD u hu hcont M hM hminimum H hH hlocal
    x hx y hy
  have hHL : 0 ≤ H+Real.sqrt M := add_nonneg hH (Real.sqrt_nonneg _)
  have huMeas : AEMeasurable (u : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using u.localEnergy.1
  have hosc : ∀ z ∈ ball (0 : Space d) 1, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∫ w in ball z r, |u w - ⨍ q in ball z r, u q|) ≤
        (Ccamp*(H+Real.sqrt M))*r^((d : ℝ)+2*s*s/((d : ℝ)+4*s)) := by
    intro z hz r hr hrr
    exact (hcamp K0 hK htrans D hD hbD hBD u hu M hM hminimum
      H hH hlocal z hz r hr hrr).2.2
  have h := hembed u H (Ccamp*(H+Real.sqrt M)) huMeas hcont hH
    (mul_nonneg hCcamp.le hHL) hlocal hosc x hx y hy
  have hcoeff : H+Ccamp*(H+Real.sqrt M) ≤ (1+Ccamp)*(H+Real.sqrt M) := by
    calc
      _ ≤ (H+Real.sqrt M)+Ccamp*(H+Real.sqrt M) :=
        add_le_add (le_add_of_nonneg_right (Real.sqrt_nonneg _)) le_rfl
      _ = _ := by ring
  calc
    _ ≤ Cembed*(H+Ccamp*(H+Real.sqrt M))*
        ‖x-y‖^(2*s*s/((d : ℝ)+4*s)) := h
    _ ≤ Cembed*((1+Ccamp)*(H+Real.sqrt M))*
        ‖x-y‖^(2*s*s/((d : ℝ)+4*s)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hCembed.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal
