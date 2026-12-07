/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePhysicalBoundedCampanatoL1
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalSpatialCampanatoRepresentative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Preliminary Hölder representatives of actual bounded one-phase minima.

This is the bounded preliminary Campanato consequence of RosOton2024,
lines 909–985. It does not assert optimal regularity or the general local
almost-optimal regularity theorem.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

-- Keep the AE integral/average conversion outside the PDE context.
private theorem physicalBoundedMinimum_oscillation_congr {d : ℕ}
    (f g : Space d → ℝ) (B : Set (Space d))
    (hfg : f =ᵐ[volume.restrict B] g) :
    (∫ x in B, |f x - ⨍ y in B, f y|) =
      (∫ x in B, |g x - ⨍ y in B, g y|) := by
  have havg : (⨍ y in B, f y) = (⨍ y in B, g y) := average_congr hfg
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx, havg]

private theorem physicalBoundedMinimum_holder_coefficient
    (E A M : ℝ) (hE : 0 ≤ E) (hM : 0 ≤ M) :
    E * (1 + A * (1 + M) ^ (1 / 2 : ℝ)) ≤
      (E * (1 + A)) * (1 + M) ^ (1 / 2 : ℝ) := by
  have hpow : 1 ≤ (1 + M) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith only [hM]) (by norm_num)
  calc
    E * (1 + A * (1 + M) ^ (1 / 2 : ℝ)) ≤
        E * ((1 + M) ^ (1 / 2 : ℝ) + A * (1 + M) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow le_rfl) hE
    _ = (E * (1 + A)) * (1 + M) ^ (1 / 2 : ℝ) := by ring

/-- An actual globally bounded one-phase minimum has a continuous representative
on a physical quarter ball with the preliminary exponent `2*s*s/(d+4*s)`.
The constant is chosen before the kernel, domain, minimum, and penalty.
No measurability of the original pointwise function is assumed beyond its
actual interaction-energy membership. -/
theorem onePhase_physical_bounded_minimizer_holder_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∀ L : ℝ, 0 < L →
    ∃ C : ℝ, 0 < C ∧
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
      ∃ w : {x : Space d // x ∈ ball center (L/4)} → ℝ,
        Continuous w ∧
        (∀ᵐ x : {x : Space d // x ∈ ball center (L/4)}
          ∂(volume : Measure (Space d)).comap Subtype.val, u x.val = w x) ∧
        ∀ x y, |w x - w y| ≤ C*(1+M)^(1/2 : ℝ)*
          ‖x.val-y.val‖^(2*s*s / ((d : ℝ)+4*s)) := by
  intro L hL
  obtain ⟨r₀, A, hr₀, hr₀le, hA, hcamp⟩ :=
    onePhase_physical_bounded_campanato_l1_exists hd hs hs1 hlower hupper L hL
  have hβ := onePhase_bounded_campanato_exponent_bounds hd hs
  obtain ⟨E, hE, hemb⟩ :=
    Elliptic.bounded_spatial_campanato_holder_representative_physical
      hd (2*s*s / ((d : ℝ)+4*s)) hβ.1 (hβ.2.trans hs1) L hL r₀ hr₀ hr₀le
  refine ⟨E*(1+A), mul_pos hE (by linarith only [hA]), ?_⟩
  intro center K0 hK htrans D hD hbD hBD u hu M hM hminimum
  have huMeas : AEMeasurable (u : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using u.localEnergy.1
  let g : Space d → ℝ := huMeas.mk (u : Space d → ℝ)
  have hg : Measurable g := huMeas.measurable_mk
  have hug : (u : Space d → ℝ) =ᵐ[volume] g := huMeas.ae_eq_mk
  have hugB : (u : Space d → ℝ) =ᵐ[volume.restrict (ball center L)] g :=
    ae_restrict_of_ae hug
  have hBsubset : ball center L ⊆ D :=
    (ball_subset_ball (by linarith only [hL] : L ≤ 2*L)).trans hBD
  let μ : Measure (Space d) := volume.restrict (ball center L)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huL2 : MemLp (u : Space d → ℝ) 2 μ :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono hBsubset le_rfl)
  have huInt : IntegrableOn (u : Space d → ℝ) (ball center L) volume :=
    huL2.integrable (by norm_num)
  have hgInt : IntegrableOn g (ball center L) volume := huInt.congr hugB
  have hgBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball center L),
      |g x| ≤ 1 := by
    filter_upwards [ae_restrict_of_ae hu, hugB] with x hx hux
    rw [← hux, abs_of_nonneg hx.1]
    exact hx.2
  have hbudget : ∀ x ∈ ball center (L/2), ∀ r : ℝ,
      0 < r → r ≤ r₀ →
      (∫ y in ball x r, |g y - ⨍ z in ball x r, g z|) ≤
        (A*(1+M)^(1/2 : ℝ))*r^((d : ℝ)+(2*s*s / ((d : ℝ)+4*s))) := by
    intro x hx r hr hrr
    have hraw :=
      (hcamp center K0 hK htrans D hD hbD hBD u hu M hM hminimum x hx r hr hrr).2.2
    have hosc := physicalBoundedMinimum_oscillation_congr
      (u : Space d → ℝ) g (ball x r) (ae_restrict_of_ae hug)
    rw [hosc] at hraw
    exact hraw
  obtain ⟨w, hwcont, hwae, hwbound⟩ :=
    hemb center g hg hgInt (A*(1+M)^(1/2 : ℝ))
      (mul_nonneg hA.le (Real.rpow_nonneg (by linarith only [hM]) _))
      hgBound hbudget
  have hugSmall : (u : Space d → ℝ) =ᵐ[
      volume.restrict (ball center (L/4))] g := ae_restrict_of_ae hug
  have hugSubtype : ∀ᵐ x : {x : Space d // x ∈ ball center (L/4)}
      ∂(volume : Measure (Space d)).comap Subtype.val, u x.val = g x.val :=
    (ae_restrict_iff_subtype measurableSet_ball).mp hugSmall
  refine ⟨w, hwcont, ?_, ?_⟩
  · filter_upwards [hugSubtype, hwae] with x hx hwx
    exact hx.trans hwx
  · intro x y
    exact (hwbound x y).trans
      (mul_le_mul_of_nonneg_right (physicalBoundedMinimum_holder_coefficient E A M hE.le hM)
        (Real.rpow_nonneg (norm_nonneg _) _))

end MathLeanDirichletHeatKernelBounds.Internal
