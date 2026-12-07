/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositivePowerCap
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HalfMomentRegularization
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! L¹ past weak Harnack bound from a finite chain of moment gains below a fixed cap. See
Kassmann–Weidner's Lemma MSgen and `Kassmann2024-v2-main.tex`, lines 797–896. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology BigOperators

/-- Finite scalar composition only. The PDE application below supplies
every step, with coefficients chosen before the solution. -/
private theorem l1_finite_chain (F : ℕ → ℝ≥0∞) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (N : ℕ)
    (hstep : ∀ i, i < N → F i ≤ ENNReal.ofReal (a i) * F (i + 1)) :
    F 0 ≤ ENNReal.ofReal (∏ i ∈ Finset.range N, a i) * F N := by
  have hpartial : ∀ n, n ≤ N →
      F 0 ≤ ENNReal.ofReal (∏ i ∈ Finset.range n, a i) * F n := by
    intro n
    induction n with
    | zero => intro _; simp only [Finset.range_zero, Finset.prod_empty,
        ENNReal.ofReal_one, one_mul, le_refl]
    | succ n ih =>
      intro hn
      have hprod : 0 ≤ ∏ i ∈ Finset.range n, a i :=
        Finset.prod_nonneg fun i _ => ha i
      calc
        F 0 ≤ ENNReal.ofReal (∏ i ∈ Finset.range n, a i) * F n :=
          ih (Nat.le_of_succ_le hn)
        _ ≤ ENNReal.ofReal (∏ i ∈ Finset.range n, a i) *
            (ENNReal.ofReal (a n) * F (n + 1)) :=
          mul_le_mul_of_nonneg_left (hstep n (Nat.lt_of_succ_le hn)) (by simp)
        _ = ENNReal.ofReal (∏ i ∈ Finset.range (n + 1), a i) * F (n + 1) := by
          rw [Finset.prod_range_succ, ENNReal.ofReal_mul hprod, mul_assoc]
  exact hpartial N le_rfl

private theorem l1_buffered_volume {d : ℕ} (c : ℝ) {r : ℝ} (hr : 0 < r) :
    let Q := Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2)
    0 < volume Q ∧ volume Q < ∞ := by
  dsimp only
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    show c + r / 2 - (c - r / 2) = r by ring]
  have hb := ball_volume_pos_finite (0 : Space d) (by positivity : 0 < r / 2)
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr).ne' hb.1.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2⟩

/-- Actual finite-chain PDE moment upgrade on buffered past cylinders.
The constant precedes K,u,pTail and epsilon. Original weak L² data derive
all finite norms. There is no moment, gain or integrability premise. -/
theorem publicWeak_unit_l1_half_moment_upgrade_at_radii_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (thetaPast thetaMid : ℝ)
    (hPast0 : 0 < thetaPast) (hPastMid : thetaPast < thetaMid)
    (hMid1 : thetaMid < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε →
        let Qpast : Set (SpaceTime d) :=
          Ioo (-1 / 2 - thetaPast / 2 : ℝ) (-1 / 2 + thetaPast / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaPast / 2)
        let Qmid : Set (SpaceTime d) :=
          Ioo (-1 / 2 - thetaMid / 2 : ℝ) (-1 / 2 + thetaMid / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaMid / 2)
        eLpNorm (fun z => u z + ε) 1 (volume.restrict Qpast) < ∞ ∧
        eLpNorm (fun z => u z + ε) 1 (volume.restrict Qpast) ≤
          ENNReal.ofReal C *
            eLpNorm (fun z => u z + ε) (ENNReal.ofReal (1 / 2 : ℝ))
              (volume.restrict Qmid) := by
  obtain ⟨gamma, hgamma1, _hgamma2, hCaps⟩ :=
    publicWeak_unit_positive_power_cap_gain hd hs0 hs1 hlambda hLambda
  have hgamma0 : 0 < gamma := zero_lt_one.trans hgamma1
  have hinv0 : 0 < gamma⁻¹ := inv_pos.mpr hgamma0
  have hinv1 : gamma⁻¹ < 1 := (inv_lt_one₀ hgamma0).2 hgamma1
  obtain ⟨Ccap, m, hCcap, _hm, hGain⟩ :=
    hCaps gamma⁻¹ hinv0 hinv1
  let p : ℕ → ℝ := fun i => (gamma⁻¹) ^ i
  have hp (i : ℕ) : 0 < p i := pow_pos hinv0 i
  have hp1 (i : ℕ) : p i ≤ 1 := pow_le_one₀ hinv0.le hinv1.le
  have hpCap (i : ℕ) : p (i + 1) ≤ gamma⁻¹ := by
    dsimp only [p]
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp1 i) hinv0.le
  have hpStep (i : ℕ) : p (i + 1) * gamma = p i := by
    dsimp only [p]
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hgamma0.ne', mul_one]
  obtain ⟨N, hNhalf⟩ := exists_pow_lt_of_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) hinv1
  have hpNhalf : p N ≤ 1 / 2 := hNhalf.le
  have hN0 : 0 < N := by
    by_contra hn
    have hNz : N = 0 := Nat.eq_zero_of_not_pos hn
    subst N
    norm_num [p] at hNhalf
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  let delta : ℝ := (thetaMid - thetaPast) / N
  have hdelta : 0 < delta := div_pos (sub_pos.mpr hPastMid) hNR
  have hNdelta : (N : ℝ) * delta = thetaMid - thetaPast := by
    dsimp only [delta]
    field_simp [hNR.ne']
  let r : ℕ → ℝ := fun i => thetaPast + (i : ℝ) * delta
  have hr0 : r 0 = thetaPast := by simp only [r, Nat.cast_zero, zero_mul, add_zero]
  have hrN : r N = thetaMid := by dsimp only [r]; rw [hNdelta]; ring
  have hrpos (i : ℕ) : 0 < r i :=
    add_pos_of_pos_of_nonneg hPast0 (mul_nonneg (Nat.cast_nonneg i) hdelta.le)
  have hrMid (i : ℕ) (hi : i ≤ N) : r i ≤ thetaMid := by
    have hcast : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
    calc
      r i ≤ thetaPast + (N : ℝ) * delta :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast hdelta.le)
      _ = thetaMid := hrN
  have hrstep (i : ℕ) : r i < r (i + 1) := by
    dsimp only [r]
    push_cast
    linarith only [hdelta]
  have hgap (i : ℕ) : r (i + 1) - r i = delta := by
    dsimp only [r]
    push_cast
    ring
  let a : ℕ → ℝ := fun i => (Ccap * delta ^ (-m)) ^ (1 / p (i + 1))
  have hbase : 0 < Ccap * delta ^ (-m) :=
    mul_pos (zero_lt_one.trans_le hCcap) (Real.rpow_pos_of_pos hdelta _)
  have ha (i : ℕ) : 0 < a i := Real.rpow_pos_of_pos hbase _
  let A : ℝ := ∏ i ∈ Finset.range N, a i
  have hA : 0 < A := Finset.prod_pos fun i _ => ha i
  let Q : ℝ → Set (SpaceTime d) := fun t =>
    Ioo (-1 / 2 - t / 2 : ℝ) (-1 / 2 + t / 2) ×ˢ Metric.ball 0 (t / 2)
  have hMid0 : 0 < thetaMid := hPast0.trans hPastMid
  have hvol := l1_buffered_volume (d := d) (-1 / 2) hMid0
  change 0 < volume (Q thetaMid) ∧ volume (Q thetaMid) < ∞ at hvol
  -- Keep the volume factor extended until its positive finiteness is proved.
  let V : ℝ≥0∞ := volume (Q thetaMid) ^ (1 / p N - 2)
  have hVpos : 0 < V := ENNReal.rpow_pos hvol.1 hvol.2.ne
  have hVfin : V < ∞ := lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_ne_zero hvol.1.ne' hvol.2.ne)
  let D : ℝ := V.toReal
  have hD : 0 < D := ENNReal.toReal_pos hVpos.ne' hVfin.ne
  have hVD : ENNReal.ofReal D = V := ENNReal.ofReal_toReal hVfin.ne
  refine ⟨A * D, mul_pos hA hD, ?_⟩
  intro K hK u hu pTail hpTail htail hu0 ε hε
  dsimp only
  let P : Set (SpaceTime d) := Ioo (-1) 1 ×ˢ (univ : Set (Space d))
  let μ : Measure (SpaceTime d) := volume.restrict (Q thetaMid)
  have hQP : Q thetaMid ⊆ P := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      linarith only [hz.1.1, hz.1.2, hMid1]
  have hQparent : Q thetaMid ⊆ Ioo (-1) 1 ×ˢ Metric.ball (0 : Space d) (16 / 7) := by
    intro z hz
    refine ⟨(hQP hz).1, ?_⟩
    have hx : dist z.2 0 < thetaMid / 2 := hz.2
    change dist z.2 0 < 16 / 7
    linarith only [hx, hMid1]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol.2.ne
  have hum : AEStronglyMeasurable u (volume.restrict P) := hu.2.2.2.1
  have humParent : AEStronglyMeasurable u
      (volume.restrict (Ioo (-1) 1 ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have huL2Parent : MemLp u 2
      (volume.restrict (Ioo (-1) 1 ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl _ measure_Ioo_lt_top
      _ measure_ball_lt_top u humParent hu.2.2.2.2.2.2.1
  have huL2 : MemLp u 2 μ :=
    huL2Parent.mono_measure (Measure.restrict_mono hQparent le_rfl)
  have hvL2 : MemLp (fun z => u z + ε) 2 μ := huL2.add (memLp_const ε)
  let F : ℕ → ℝ≥0∞ := fun i =>
    eLpNorm (fun z => u z + ε) (ENNReal.ofReal (p i)) (volume.restrict (Q (r i)))
  have hstep : ∀ i, i < N → F i ≤ ENNReal.ofReal (a i) * F (i + 1) := by
    intro i hi
    have houter : r (i + 1) < 1 := (hrMid _ (Nat.succ_le_of_lt hi)).trans_lt hMid1
    have hactual := (hGain K hK u hu pTail hpTail htail hu0 ε hε
      (-1 / 2) (by constructor <;> norm_num) (r i) (r (i + 1))
      (hrpos i) (hrstep i) houter (p (i + 1)) (hp _) (hpCap i)).2
    rw [hpStep i, hgap i, ENNReal.ofReal_rpow_of_pos hbase] at hactual
    exact hactual
  have hchain := l1_finite_chain F a (fun i => (ha i).le) N hstep
  have hFn : F N = eLpNorm (fun z => u z + ε) (ENNReal.ofReal (p N)) μ := by
    dsimp only [F]
    rw [hrN]
  have hFzero : F 0 = eLpNorm (fun z => u z + ε) 1 (volume.restrict (Q thetaPast)) := by
    dsimp only [F]
    rw [hr0]
    norm_num [p]
  rw [hFn, hFzero] at hchain
  have hembed := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hpNhalf) hvL2.aestronglyMeasurable
  have hembed' : eLpNorm (fun z => u z + ε) (ENNReal.ofReal (p N)) μ ≤
      eLpNorm (fun z => u z + ε) (ENNReal.ofReal (1 / 2 : ℝ)) μ * V := by
    simpa only [μ, Measure.restrict_apply_univ, ENNReal.toReal_ofReal (hp N).le,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 : ℝ) / (1 / 2) = 2 by norm_num] using hembed
  have hbound : eLpNorm (fun z => u z + ε) 1 (volume.restrict (Q thetaPast)) ≤
      ENNReal.ofReal (A * D) *
        eLpNorm (fun z => u z + ε) (ENNReal.ofReal (1 / 2 : ℝ)) μ := by
    calc
      _ ≤ ENNReal.ofReal A * eLpNorm (fun z => u z + ε) (ENNReal.ofReal (p N)) μ := hchain
      _ ≤ ENNReal.ofReal A *
          (eLpNorm (fun z => u z + ε) (ENNReal.ofReal (1 / 2 : ℝ)) μ * V) :=
        mul_le_mul_of_nonneg_left hembed' (by simp)
      _ = _ := by rw [ENNReal.ofReal_mul hA.le, hVD]; ac_rfl
  have hhalfFinite := (hvL2.mono_exponent
    (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 2)).eLpNorm_lt_top
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhalfFinite), hbound⟩

/-- Analytic epsilon removal. Both measures are actual finite cylinder
restrictions in the application; all L² and positivity data are derived there.
The convergence is of genuine integrals, never of totalized infinite norms. -/
private theorem l1_remove_regularization
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure ν]
    {u : X → ℝ} (huμ : AEStronglyMeasurable u μ)
    (hu0μ : ∀ᵐ z ∂μ, 0 ≤ u z) (huν : MemLp u 2 ν)
    (hu0ν : ∀ᵐ z ∂ν, 0 ≤ u z) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ ε : ℝ, 0 < ε →
      eLpNorm (fun z => u z + ε) 1 μ ≤ ENNReal.ofReal C *
        eLpNorm (fun z => u z + ε) (ENNReal.ofReal (1 / 2 : ℝ)) ν) :
    eLpNorm u 1 μ ≤ ENNReal.ofReal C *
      eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) ν := by
  have hpoint (n : ℕ) : eLpNorm u 1 μ ≤ ENNReal.ofReal
      (C * (∫ z, (u z + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ) ∂ν) ^ 2) := by
    have hε : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hmono : eLpNorm u 1 μ ≤ eLpNorm (fun z => u z + (1 / 2 : ℝ) ^ n) 1 μ := by
      apply eLpNorm_mono_ae huμ
      filter_upwards [hu0μ] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz,
        abs_of_pos (add_pos_of_nonneg_of_pos hz hε)]
      exact le_add_of_nonneg_right hε.le
    have hv : MemLp (fun z => u z + (1 / 2 : ℝ) ^ n) 2 ν :=
      huν.add (memLp_const _)
    have hv0 : ∀ᵐ z ∂ν, 0 ≤ u z + (1 / 2 : ℝ) ^ n := by
      filter_upwards [hu0ν] with z hz
      exact add_nonneg hz hε.le
    have hid := (actual_half_power_eLpNorm_eq_square_integral hv hv0).2
    have hb := hmono.trans (hreg _ hε)
    rwa [hid, ← ENNReal.ofReal_mul hC] at hb
  have hm := (actual_half_power_regularization_tendsto huν hu0ν).2
  have hlimit := ENNReal.tendsto_ofReal ((hm.pow 2).const_mul C)
  have hb := ge_of_tendsto' hlimit hpoint
  rw [(actual_half_power_eLpNorm_eq_square_integral huν hu0ν).2,
    ← ENNReal.ofReal_mul hC]
  exact hb

/-- Actual L¹-past weak Harnack at arbitrary buffered radii, for the
original natural unforced symmetric quadratic class. The extended tail
exponent includes infinity. The constant precedes all PDE and tail data. -/
theorem publicWeak_unit_l1_weak_harnack_at_radii_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (thetaPast thetaInner thetaOuter : ℝ)
    (hPast0 : 0 < thetaPast) (hPast1 : thetaPast < 1)
    (hInner0 : 0 < thetaInner) (hInnerOuter : thetaInner < thetaOuter)
    (hOuter1 : thetaOuter < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
        let Qpast : Set (SpaceTime d) :=
          Ioo (-1 / 2 - thetaPast / 2 : ℝ) (-1 / 2 + thetaPast / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaPast / 2)
        let Qfuture : Set (SpaceTime d) :=
          Ioo (1 / 2 - thetaInner / 2 : ℝ) (1 / 2 + thetaInner / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaInner / 2)
        eLpNorm u 1 (volume.restrict Qpast) < ∞ ∧
        ∀ᵐ z ∂volume.restrict Qfuture,
          eLpNorm u 1 (volume.restrict Qpast) ≤ ENNReal.ofReal (C * u z) := by
  let thetaMid : ℝ := (thetaPast + 1) / 2
  have hPastMid : thetaPast < thetaMid := by dsimp only [thetaMid]; linarith only [hPast1]
  have hMid0 : 0 < thetaMid := hPast0.trans hPastMid
  have hMid1 : thetaMid < 1 := by dsimp only [thetaMid]; linarith only [hPast1]
  obtain ⟨Cup, hCup, hUpgrade⟩ := publicWeak_unit_l1_half_moment_upgrade_at_radii_exists
    hd hs0 hs1 hlambda hLambda thetaPast thetaMid hPast0 hPastMid hMid1
  obtain ⟨q, Cwh, hq, _hq0, _hq1, hCwh, hWeak⟩ :=
    publicWeak_unit_weak_harnack_at_radii_exists hd hs0 hs1 hlambda hLambda
      thetaMid thetaInner thetaOuter hMid0 hMid1 hInner0 hInnerOuter hOuter1
  subst q
  refine ⟨Cup * Cwh, mul_pos hCup hCwh, ?_⟩
  intro K hK u hu pTail hpTail htail hu0
  dsimp only
  let Q : ℝ → Set (SpaceTime d) := fun r =>
    Ioo (-1 / 2 - r / 2 : ℝ) (-1 / 2 + r / 2) ×ˢ Metric.ball 0 (r / 2)
  let P : Set (SpaceTime d) := Ioo (-1) 1 ×ˢ (univ : Set (Space d))
  let μ := volume.restrict (Q thetaPast)
  let ν := volume.restrict (Q thetaMid)
  have hQP (r : ℝ) (hr : r < 1) : Q r ⊆ P := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> linarith only [hz.1.1, hz.1.2, hr]
  have hQparent : Q thetaMid ⊆ Ioo (-1) 1 ×ˢ Metric.ball (0 : Space d) (16 / 7) := by
    intro z hz
    refine ⟨(hQP thetaMid hMid1 hz).1, ?_⟩
    have hx : dist z.2 0 < thetaMid / 2 := hz.2
    change dist z.2 0 < 16 / 7
    linarith only [hx, hMid1]
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (l1_buffered_volume (d := d) (-1 / 2) hMid0).2.ne
  have hum : AEStronglyMeasurable u (volume.restrict P) := hu.2.2.2.1
  have humμ : AEStronglyMeasurable u μ :=
    hum.mono_measure (Measure.restrict_mono (hQP thetaPast hPast1) le_rfl)
  have hu0μ : ∀ᵐ z ∂μ, 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (hQP thetaPast hPast1) hu0
  have hu0ν : ∀ᵐ z ∂ν, 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (hQP thetaMid hMid1) hu0
  have humParent : AEStronglyMeasurable u
      (volume.restrict (Ioo (-1) 1 ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have huL2Parent : MemLp u 2
      (volume.restrict (Ioo (-1) 1 ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl _ measure_Ioo_lt_top
      _ measure_ball_lt_top u humParent hu.2.2.2.2.2.2.1
  have huL2ν : MemLp u 2 ν :=
    huL2Parent.mono_measure (Measure.restrict_mono hQparent le_rfl)
  have hreg := hUpgrade K hK u hu pTail hpTail htail hu0
  have hbound := l1_remove_regularization μ ν humμ hu0μ huL2ν hu0ν hCup.le
    (fun ε hε => (hreg ε hε).2)
  have hfinite : eLpNorm u 1 μ < ∞ := by
    have hmono : eLpNorm u 1 μ ≤ eLpNorm (fun z => u z + 1) 1 μ := by
      apply eLpNorm_mono_ae humμ
      filter_upwards [hu0μ] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz,
        abs_of_pos (by linarith only [hz] : 0 < u z + 1)]
      exact le_add_of_nonneg_right zero_le_one
    exact hmono.trans_lt (hreg 1 zero_lt_one).1
  refine ⟨hfinite, ?_⟩
  have hwh := (hWeak K hK u hu pTail hpTail htail hu0).2
  filter_upwards [hwh] with z hz
  calc
    eLpNorm u 1 μ ≤ ENNReal.ofReal Cup *
        eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) ν := hbound
    _ ≤ ENNReal.ofReal Cup * ENNReal.ofReal (Cwh * u z) := mul_le_mul_of_nonneg_left hz (by simp)
    _ = ENNReal.ofReal ((Cup * Cwh) * u z) := by
      rw [← ENNReal.ofReal_mul hCup.le, mul_assoc]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
