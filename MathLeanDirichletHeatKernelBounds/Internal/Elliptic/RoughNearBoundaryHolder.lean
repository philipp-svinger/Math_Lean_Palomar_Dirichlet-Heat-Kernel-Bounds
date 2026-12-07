/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughBufferedCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalForcedHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ScalarBoundaryRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The fixed near-origin estimate for a rough forced half-line profile. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem weightedTailNorm_le_const_of_ae_abs_le
    (s M : ℝ) {v : Space 1 → ℝ}
    (hv : ∀ᵐ x ∂(volume : Measure (Space 1)), |v x| ≤ M) :
    weightedTailNorm s v ≤ weightedTailNorm s (fun _ : Space 1 => M) := by
  unfold weightedTailNorm
  apply lintegral_mono_ae
  filter_upwards [hv] with x hx
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (hx.trans (le_abs_self M))
      (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) _))

private theorem rough_halfline_holder_budget {M T L A q Ccut tail norm : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hL : 0 ≤ L) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hCcut : 0 ≤ Ccut) (htail : tail ≤ A * M) (hnorm : norm ≤ L + Ccut * T) :
    tail + q * norm ≤ (1 + A + q * (1 + Ccut)) * (M + T + L) := by
  let B := M + T + L
  have hMB : M ≤ B := by dsimp only [B]; linarith only [hT, hL]
  have hTB : T ≤ B := by dsimp only [B]; linarith only [hM, hL]
  have hLB : L ≤ B := by dsimp only [B]; linarith only [hM, hT]
  calc
    _ ≤ A * M + q * (L + Ccut * T) := add_le_add htail (mul_le_mul_of_nonneg_left hnorm hq)
    _ ≤ A * B + q * (B + Ccut * B) :=
      add_le_add (mul_le_mul_of_nonneg_left hMB hA)
        (mul_le_mul_of_nonneg_left (add_le_add hLB (mul_le_mul_of_nonneg_left hTB hCcut)) hq)
    _ ≤ B + (A * B + q * (B + Ccut * B)) := le_add_of_nonneg_left (hM.trans hMB)
    _ = _ := by dsimp only [B]; ring

/-- The genuine buffered cutoff gives an order-`s` estimate for the supplied continuous
representative on the fixed near-origin ball. -/
theorem rough_halfline_near_origin_holder_exists
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u : Space 1 → ℝ), AEMeasurable u volume →
        MemLocalEnergy s (ball (0 : Space 1) (4 / 3)) (ball (0 : Space 1) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
        u =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ x ∂(volume : Measure (Space 1)).restrict
          ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) (3 / 4)), |u x| ≤ M) →
      ∀ (f : Space 1 → ℝ),
        MemLp f ⊤ (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
        (∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
            ∫ z in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
              f z * (Hs.toL2 s (p : Hs 1 s)) z) →
      ∀ (W : Space 1 → ℝ), ContinuousOn W (ball (0 : Space 1) 1) →
        u =ᵐ[volume.restrict (ball (0 : Space 1) 1)] W →
      ∀ x ∈ ball (0 : Space 1) (3 / 20), ∀ y ∈ ball (0 : Space 1) (3 / 20),
        |W x - W y| ≤
          C * (M + (weightedTailNorm s u).toReal +
            (eLpNorm f ⊤
              (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1))).toReal) *
            ‖x - y‖ ^ s := by
  obtain ⟨Ccut, hCcut, hCut⟩ :=
    raw_halfline_buffered_cutoff_weak_form_exists hs hs₁ hlower hupper
  obtain ⟨Ch, hCh, hHolder⟩ := forced_halfline_physical_holder_exists hs hs₁ hlower hupper
  let R : ℝ := 1 / 4
  let q : ℝ := R ^ (2 * s)
  let A : ℝ := (weightedTailNorm s (fun _ : Space 1 => (1 : ℝ))).toReal
  have hR : 0 < R := by norm_num [R]
  have hq : 0 < q := Real.rpow_pos_of_pos hR _
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hweight := Variational.weightedTailNorm_one_lt_top (d := 1) Nat.zero_lt_one hs
  refine ⟨Ch * R ^ (-s) * (1 + A + q * (1 + Ccut)), ?_, ?_⟩
  · exact mul_pos (mul_pos hCh (Real.rpow_pos_of_pos hR _))
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hA)
        (mul_nonneg hq.le (add_nonneg zero_le_one hCcut.le)))
  intro K₀ hK htrans u huMeas huLocal huTail huZero M hM hHeight f hf hForm W hW hRep
  let H : Set (Space 1) := {x | 0 < x 0}
  let E : Set (Space 1) := H ∩ ball 0 1
  let D : Set (Space 1) := H ∩ ball 0 R
  let η : Space 1 → ℝ := ballCutoff 0 1 zero_lt_one
  let v : Space 1 → ℝ := fun x => η x * u x
  let V : Space 1 → ℝ := fun x => η x * W x
  obtain ⟨F, hvHs, _, hvBound, hfD, _, hFbound, hFmeas, hF₂, hCutForm, _⟩ :=
    hCut K₀ hK u huMeas huLocal huTail huZero M hM hHeight f hf hForm
  have hrawBound : ∀ᵐ x ∂(volume : Measure (Space 1)), |v x| ≤ M := hvBound
  have hvHs' : MemHs s v := hvHs
  have ⟨hVcont, hvV⟩ :
      Continuous V ∧ v =ᵐ[(volume : Measure (Space 1))] V :=
    spaceOne_ballCutoff_representative hW hRep
  have hVHs : MemHs s V := by
    refine ⟨hvHs'.1.ae_eq hvV, ?_⟩
    rw [← fractionalEnergy_congr_ae s univ univ hvV]
    exact hvHs'.2
  have hVLocal (r : ℝ) (_hr : 0 < r) :
      MemLocalEnergy s (ball (0 : Space 1) r) (ball (0 : Space 1) r) V :=
    ⟨hVcont.measurable.aemeasurable,
      hVHs.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s V (subset_univ _) (subset_univ _)).trans_lt hVHs.2⟩
  have hconstTail :
      weightedTailNorm s (fun _ : Space 1 => M) =
        ENNReal.ofReal M * weightedTailNorm s (fun _ : Space 1 => (1 : ℝ)) := by
    simpa only [mul_one, abs_of_nonneg hM] using
      (weightedTailNorm_smul s M (fun _ : Space 1 => (1 : ℝ)))
  have hconstTailFinite : weightedTailNorm s (fun _ : Space 1 => M) < ⊤ := by
    rw [hconstTail]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hweight.ne)
  have hVTail : weightedTailNorm s V < ⊤ := by
    rw [← weightedTailNorm_congr_ae s hvV]
    exact (weightedTailNorm_le_const_of_ae_abs_le s M hrawBound).trans_lt hconstTailFinite
  have hVBoundAE : ∀ᵐ x ∂(volume : Measure (Space 1)), |V x| ≤ M := by
    filter_upwards [hvV, hrawBound] with x hx hbound
    change v x = V x at hx
    exact (congrArg abs hx).symm.le.trans hbound
  have hVBound (x : Space 1) : |V x| ≤ M := by
    have hmaxAE : (fun z => max ‖V z‖ M) =ᵐ[(volume : Measure (Space 1))] fun _ => M :=
      hVBoundAE.mono fun _ hz => max_eq_right (by simpa only [Real.norm_eq_abs] using hz)
    have hmax := Measure.eq_of_ae_eq hmaxAE
      (hVcont.norm.max continuous_const) continuous_const
    simpa only [Real.norm_eq_abs] using (le_max_left ‖V x‖ M).trans_eq (congrFun hmax x)
  have hScaledTail : (weightedTailNorm s (fun z => V (R • z))).toReal ≤ A * M := by
    have hbound := weightedTailNorm_le_const_of_ae_abs_le s M
      (v := fun z => V (R • z)) (ae_of_all _ fun z => hVBound (R • z))
    calc
      _ ≤ (weightedTailNorm s (fun _ : Space 1 => M)).toReal :=
        ENNReal.toReal_mono hconstTailFinite.ne hbound
      _ = A * M := by
        change _ = (weightedTailNorm s (fun _ : Space 1 => (1 : ℝ))).toReal * M
        rw [hconstTail, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, mul_comm M]
  -- Continuity upgrades the exterior equality, including the zero coordinate.
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let Nneg : Set (Space 1) := e ⁻¹' Iio (0 : ℝ)
  have hNopen : IsOpen Nneg := isOpen_Iio.preimage e.continuous
  have hUN : u =ᵐ[volume.restrict Nneg] 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => le_of_lt (show x 0 < 0 from hx)) huZero
  have hVNegAE : V =ᵐ[volume.restrict Nneg] 0 := by
    filter_upwards [ae_restrict_of_ae hvV, hUN] with x hEq hZero
    calc
      V x = v x := hEq.symm
      _ = 0 := by
        change η x * u x = 0
        rw [show u x = 0 from hZero, mul_zero]
  have hVNeg : EqOn V (fun _ : Space 1 => (0 : ℝ)) Nneg :=
    Measure.eqOn_open_of_ae_eq hVNegAE hNopen hVcont.continuousOn continuous_const.continuousOn
  have hVZero (x : Space 1) (hx : x ∈ ball (0 : Space 1) R \ H) : V x = 0 := by
    have hxcl : x ∈ closure Nneg := by
      change x ∈ closure (e ⁻¹' Iio (0 : ℝ))
      rw [← e.preimage_closure, closure_Iio]
      exact le_of_not_gt (show ¬ 0 < x 0 from hx.2)
    exact hVNeg.closure hVcont continuous_const hxcl
  have hHopen : IsOpen H := isOpen_lt continuous_const e.continuous
  have hDmeas : MeasurableSet D := (hHopen.inter isOpen_ball).measurableSet
  have hDbdd : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbdd.measure_lt_top.ne
  have hDE : D ⊆ E :=
    fun _ hx => ⟨hx.1, ball_subset_ball (show R ≤ 1 by norm_num [R]) hx.2⟩
  have hfD' : MemLp f ⊤ (volume.restrict D) := hfD
  let T : ℝ := (weightedTailNorm s u).toReal
  let L : ℝ := (eLpNorm f ⊤ (volume.restrict E)).toReal
  let g : Space 1 → ℝ := f + F
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hFboundAE : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict D, ‖F x‖ ≤ Ccut * T := by
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    simpa only [Real.norm_eq_abs] using hFbound x hx
  have hFtop : MemLp F ⊤ (volume.restrict D) :=
    memLp_top_of_bound hFmeas.aestronglyMeasurable (Ccut * T) hFboundAE
  have hg : MemLp g ⊤ (volume.restrict D) := hfD'.add hFtop
  have hfNorm : (eLpNorm f ⊤ (volume.restrict D)).toReal ≤ L :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_mono_measure f (Measure.restrict_mono_set volume hDE))
  have hFNorm : (eLpNorm F ⊤ (volume.restrict D)).toReal ≤ Ccut * T := by
    rw [eLpNorm_exponent_top hFtop.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hFboundAE)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hCcut.le hT))
  have hgNorm : (eLpNorm g ⊤ (volume.restrict D)).toReal ≤ L + Ccut * T := by
    have hfinite := ENNReal.add_ne_top.mpr ⟨hfD'.eLpNorm_ne_top, hFtop.eLpNorm_ne_top⟩
    have hsum := ENNReal.toReal_mono hfinite
      (eLpNorm_add_le (f := f) (g := F) (p := ⊤) (by simp))
    rw [ENNReal.toReal_add hfD'.eLpNorm_ne_top hFtop.eLpNorm_ne_top] at hsum
    exact hsum.trans (add_le_add hfNorm hFNorm)
  have hVForm (p : HsZero 1 s D) :
      energyForm (fun _ : ℝ => K₀) 0 V (Hs.toL2 s (p : Hs 1 s)) =
        ∫ z in D, g z * (Hs.toL2 s (p : Hs 1 s)) z := by
    let w : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
    have hw : MemLp w 2 (volume.restrict D) :=
      (Hs.memHs_rep s (p : Hs 1 s)).1.mono_measure Measure.restrict_le_self
    have hf₂ : MemLp f 2 (volume.restrict D) := hfD'.mono_exponent le_top
    have hfw : Integrable (fun z => f z * w z) (volume.restrict D) :=
      hf₂.integrable_mul hw
    have hFw : Integrable (fun z => F z * w z) (volume.restrict D) :=
      hF₂.integrable_mul hw
    change energyForm (fun _ : ℝ => K₀) 0 V w = ∫ z in D, (f z + F z) * w z
    simp_rw [add_mul]
    rw [integral_add hfw hFw,
      ← energyForm_congr_ae (fun _ : ℝ => K₀) 0 hvV (EventuallyEq.rfl : w =ᵐ[volume] w)]
    exact hCutForm p
  have hcap : ball (0 : Space 1) R ∩ H = D := inter_comm _ _
  have hPhysical := hHolder K₀ hK htrans R hR V hVcont hVLocal hVTail hVZero
  have hPhysical' : ∀ (G : Space 1 → ℝ), MemLp G ⊤ (volume.restrict D) →
      (∀ p : HsZero 1 s D, energyForm (fun _ : ℝ => K₀) 0 V (Hs.toL2 s (p : Hs 1 s)) =
        ∫ z in D, G z * (Hs.toL2 s (p : Hs 1 s)) z) →
      ∀ x ∈ ball (0 : Space 1) (R * (3 / 5)), ∀ y ∈ ball (0 : Space 1) (R * (3 / 5)),
        |V x - V y| ≤ Ch * R ^ (-s) *
          ((weightedTailNorm s (fun z => V (R • z))).toReal +
            q * (eLpNorm G ⊤ (volume.restrict D)).toReal) * ‖x - y‖ ^ s := by
    dsimp only at hPhysical
    rwa [hcap] at hPhysical
  have hEq (z : Space 1) (hz : z ∈ ball (0 : Space 1) (3 / 20)) : V z = W z := by
    have hz' : z ∈ closedBall (0 : Space 1) (1 / 2) :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have hone : η z = 1 := ballCutoff_one 0 1 zero_lt_one hz'
    change η z * W z = W z
    rw [hone, one_mul]
  have hRadius : R * (3 / 5) = 3 / 20 := by norm_num [R]
  intro x hx y hy
  have hx' : x ∈ ball (0 : Space 1) (R * (3 / 5)) := by rwa [hRadius]
  have hy' : y ∈ ball (0 : Space 1) (R * (3 / 5)) := by rwa [hRadius]
  have hPair := hPhysical' g hg hVForm x hx' y hy'
  rw [hEq x hx, hEq y hy] at hPair
  let B : ℝ := M + T + L
  have hBudget := rough_halfline_holder_budget hM hT hL hA hq.le hCcut.le hScaledTail hgNorm
  calc
    |W x - W y| ≤ Ch * R ^ (-s) *
        ((weightedTailNorm s (fun z => V (R • z))).toReal +
          q * (eLpNorm g ⊤ (volume.restrict D)).toReal) * ‖x - y‖ ^ s := hPair
    _ ≤ Ch * R ^ (-s) * ((1 + A + q * (1 + Ccut)) * B) * ‖x - y‖ ^ s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBudget (mul_nonneg hCh.le (Real.rpow_nonneg hR.le _)))
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ = Ch * R ^ (-s) * (1 + A + q * (1 + Ccut)) * B * ‖x - y‖ ^ s := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
