/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryLocalL2Holder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalContinuousRepresentativeGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Continuous representatives of bounded stationary harmonic interaction lifts. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

/-- A globally AE bounded harmonic interaction lift has an AE-equivalent
harmonic lift continuous and pointwise bounded on its open domain. Its raw
exterior values are preserved exactly. No boundedness of the domain or
restriction `d > 2*s` is needed. -/
theorem exists_bounded_harmonic_continuous_interactionLift
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (D : Set (Space d)) (hD : IsOpen D)
    (u : InteractionLift d s D)
    (hu : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x ∧ u x ≤ 1)
    (hform : ∀ p : HsZero d s D,
      energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∃ v : InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume] (u : Space d → ℝ) ∧
      ContinuousOn (v : Space d → ℝ) D ∧
      (∀ x ∈ D, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∀ x ∉ D, v x = u x) ∧
      ∀ p : HsZero d s D,
        energyForm (fun _ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  classical
  obtain ⟨rho, C, hrho, hrhoSmall, _hC, hlocal⟩ :=
    Elliptic.elliptic_stationary_local_l2_holder_exists hd hs hs1 hlower hupper
  let U : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let A : ℝ := Real.sqrt U
  have hU : 0 < U := unit_ball_volume_real_pos hd
  have hA : 0 ≤ A := Real.sqrt_nonneg U
  have hAsq : A ^ 2 = U := Real.sq_sqrt hU.le
  have hnonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x :=
    hu.mono fun _ hx => hx.1
  have hballs : ∀ x ∈ D, ∃ r > 0, ball x r ⊆ D ∧
      ∃ g : ball x r → ℝ, Continuous g ∧
        ∀ᵐ y ∂(volume : Measure (Space d)).comap
          (Subtype.val : ball x r → Space d), u y.val = g y := by
    intro x hx
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD x hx
    let uB : InteractionLift d s (ball x R) :=
      ⟨(u : Space d → ℝ), u.localEnergy.mono hball Set.Subset.rfl, u.tail⟩
    have hformB : ∀ p : HsZero d s (ball x R),
        energyForm (fun _ => K0) 0 uB (Hs.toL2 s (p : Hs d s)) = 0 := by
      intro p
      have hcoe : (HsZero.mono s hball p : Hs d s) = (p : Hs d s) := by
        unfold HsZero.mono
        exact Submodule.coe_inclusion _ p
      have heq := congrArg
        (fun q : Hs d s => energyForm (fun _ => K0) 0
          (u : Space d → ℝ) (Hs.toL2 s q)) hcoe
      exact heq.symm.trans (hform (HsZero.mono s hball p))
    have hsquare : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x R),
        (uB y) ^ 2 ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hu] with y hy
      change (u y) ^ 2 ≤ (1 : ℝ)
      nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hy.2), hy.2]
    have hmass : (∫ y in ball x R, (uB y) ^ 2) ≤ A ^ 2 * R ^ d := by
      calc
        _ ≤ ∫ _y in ball x R, (1 : ℝ) :=
          integral_mono_ae uB.localEnergy.2.1.integrable_sq
            (integrableOn_const measure_ball_lt_top.ne) hsquare
        _ = (volume : Measure (Space d)).real (ball x R) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = R ^ d * U := ball_volume_real_eq_radius_pow hd x hR
        _ = A ^ 2 * R ^ d := by rw [hAsq, mul_comm]
    obtain ⟨g, hg, hga, _hgHolder⟩ :=
      hlocal K0 hK htrans x R hR uB hformB hnonneg A hA hmass
    refine ⟨rho * R, mul_pos hrho hR, ?_, g, hg, hga⟩
    apply (ball_subset_ball (show rho * R ≤ R from ?_)).trans hball
    calc
      rho * R ≤ 1 * R :=
        mul_le_mul_of_nonneg_right (hrhoSmall.trans (by norm_num)) hR.le
      _ = R := one_mul R
  obtain ⟨w, hwcont, hwrep⟩ :=
    Elliptic.exists_continuous_ae_representative_of_ball_representatives
      D hD (u : Space d → ℝ) hballs
  let μD : Measure D :=
    (volume : Measure (Space d)).comap (Subtype.val : D → Space d)
  let : μD.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure (Space d))
      hD.isOpenEmbedding_subtypeVal
  have huD : ∀ᵐ x : D ∂μD, 0 ≤ u x.val ∧ u x.val ≤ 1 := by
    have hsub := (ae_restrict_iff_subtype hD.measurableSet).mp
      (ae_restrict_of_ae (s := D) hu)
    filter_upwards [hsub] with x hx
    exact hx
  have hwbound : ∀ᵐ x : D ∂μD, 0 ≤ w x ∧ w x ≤ 1 := by
    filter_upwards [hwrep, huD] with x hx hux
    rw [← hx]
    exact hux
  -- Full support upgrades the range bounds of this same continuous witness.
  let wlo : D → ℝ := fun x => (0 : ℝ) ⊔ w x
  have hwloCont : Continuous wlo := continuous_const.sup hwcont
  have hwloAE : wlo =ᵐ[μD] w := by
    filter_upwards [hwbound] with x hx
    change (0 : ℝ) ⊔ w x = w x
    exact le_antisymm (sup_le_iff.mpr ⟨hx.1, le_rfl⟩) le_sup_right
  have hwloEq : wlo = w :=
    Measure.eq_of_ae_eq (μ := μD) hwloAE hwloCont hwcont
  let whi : D → ℝ := fun x => (1 : ℝ) ⊓ w x
  have hwhiCont : Continuous whi := continuous_const.inf hwcont
  have hwhiAE : whi =ᵐ[μD] w := by
    filter_upwards [hwbound] with x hx
    change (1 : ℝ) ⊓ w x = w x
    exact le_antisymm inf_le_right (le_inf hx.2 le_rfl)
  have hwhiEq : whi = w :=
    Measure.eq_of_ae_eq (μ := μD) hwhiAE hwhiCont hwcont
  have hwpoint (x : D) : 0 ≤ w x ∧ w x ≤ 1 := by
    constructor
    · exact (le_sup_left : (0 : ℝ) ≤ (0 : ℝ) ⊔ w x).trans
        (le_of_eq (congrFun hwloEq x))
    · exact (le_of_eq (congrFun hwhiEq x).symm).trans inf_le_left
  let v : Space d → ℝ := fun x => if hx : x ∈ D then w ⟨x, hx⟩ else u x
  have hrepRestrict : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      ∀ hx : x ∈ D, u x = w ⟨x, hx⟩ := by
    apply (ae_restrict_iff_subtype hD.measurableSet).2
    filter_upwards [hwrep] with x hx
    intro hxD
    exact hx
  have hinside : v =ᵐ[(volume : Measure (Space d)).restrict D] u := by
    filter_upwards [hrepRestrict, ae_restrict_mem hD.measurableSet] with x hxrep hxD
    simpa only [v, dite_eq_left hxD] using (hxrep hxD).symm
  have houtside : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] u := by
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with x hxD
    exact dite_eq_right (show x ∉ D from hxD)
  have hglobal : v =ᵐ[volume] u :=
    ae_of_ae_restrict_of_ae_restrict_compl D hinside houtside
  -- Global AE equality supplies measurability as well as both finite energies.
  refine ⟨⟨v, ⟨?_, ?_, ?_⟩, ?_⟩, hglobal, ?_, ?_, ?_, ?_⟩
  · have hglobalUniv : v =ᵐ[(volume : Measure (Space d)).restrict Set.univ] u := by
      simpa only [Measure.restrict_univ] using hglobal
    exact u.localEnergy.1.congr hglobalUniv.symm
  · exact (memLp_congr_ae (ae_restrict_of_ae hglobal)).2 u.localEnergy.2.1
  · rw [fractionalEnergy_congr_ae s D Set.univ hglobal]
    exact u.localEnergy.2.2
  · rw [weightedTailNorm_congr_ae s hglobal]
    exact u.tail
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hdom : D.domRestrict v = w := by
      funext x
      exact dite_eq_left x.property
    rw [hdom]
    exact hwcont
  · intro x hx
    change 0 ≤ v x ∧ v x ≤ 1
    simpa only [v, dite_eq_left hx] using hwpoint ⟨x, hx⟩
  · intro x hx
    exact dite_eq_right hx
  · intro p
    exact (energyForm_congr_ae (fun _ => K0) 0 hglobal
      Filter.EventuallyEq.rfl).trans (hform p)

end MathLeanDirichletHeatKernelBounds.Internal
