/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
import MathLeanDirichletHeatKernelBounds.Internal.Interior.IterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelSetMixedNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mixed-superlevel recurrence on the unit cylinder. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal

private theorem z_energy_square (K : ℝ) (hK : 0 < K)
    (N A E : ℝ≥0∞) (hN : N < ∞) (hA : A < ∞) (hE : E < ∞)
    (h : N ≤ ENNReal.ofReal K * (A + E ^ (1 / 2 : ℝ))) :
    N ^ 2 ≤ ENNReal.ofReal (2 * K ^ 2) * (A ^ 2 + E) := by
  have hroot : E ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne
  have hright : ENNReal.ofReal K * (A + E ^ (1 / 2 : ℝ)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hA, hroot⟩)
  have hr := ENNReal.toReal_mono hright.ne h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le,
    ENNReal.toReal_add hA.ne hroot.ne, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow] at hr
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  have hsplit : (A.toReal + Real.sqrt E.toReal) ^ 2 ≤
      2 * (A.toReal ^ 2 + E.toReal) := by
    nlinarith only [sq_nonneg (A.toReal - Real.sqrt E.toReal),
      Real.sq_sqrt (show 0 ≤ E.toReal from ENNReal.toReal_nonneg)]
  have hm := mul_le_mul_of_nonneg_left hsplit (sq_nonneg K)
  have hreal : N.toReal ^ 2 ≤ (2 * K ^ 2) * (A.toReal ^ 2 + E.toReal) := by
    nlinarith only [hsq, hm]
  have hENN := ENNReal.ofReal_le_ofReal hreal
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K ^ 2),
    ENNReal.ofReal_add (sq_nonneg A.toReal) ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
    ENNReal.ofReal_toReal hN.ne, ENNReal.ofReal_toReal hA.ne,
    ENNReal.ofReal_toReal hE.ne] using hENN

/-- The squared critical mixed Sobolev estimate for the actual a.e. measurable
energy-class representative. Its constant is uniform over the critical line. -/
theorem parabolic_mixed_energy_squared {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hds : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q P : ℝ≥0∞, 2 ≤ Q → 2 ≤ P →
      (d : ℝ) * invExponent P + 2 * s * invExponent Q = (d : ℝ) / 2 →
      ∀ (I : Set ℝ) (w : SpaceTime d → ℝ),
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm ∞ 2 I univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
      mixedLpNorm Q P I univ w < ∞ ∧
      (mixedLpNorm Q P I univ w) ^ 2 ≤ ENNReal.ofReal C *
        ((mixedLpNorm ∞ 2 I univ w) ^ 2 +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) := by
  have sobolev := parabolic_mixed_energy_add s hs hds
  refine sobolev.elim ?_
  intro K hK
  refine ⟨2 * K ^ 2, mul_pos zero_lt_two (sq_pos_of_pos hK.1), ?_⟩
  intro Q P hQ hP hcritical I w hw hA hE
  let wm : SpaceTime d → ℝ := hw.mk w
  have hwm : Measurable wm := hw.measurable_mk
  have hNorm : ∀ q r, mixedLpNorm q r I univ w = mixedLpNorm q r I univ wm :=
    fun q r => mixedLpNorm_congr_ae q r I univ hw.ae_eq_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => wm (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have hEnergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => wm (t, x))) =
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [hsections] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht.symm
  have hc := hK.2 Q P hQ hP hcritical I wm hwm
    ((hNorm ∞ 2) ▸ hA) (hEnergy.symm ▸ hE)
  rw [← hNorm Q P, ← hNorm ∞ 2, hEnergy] at hc
  exact ⟨hc.1, z_energy_square K hK.1 _ _ _ hc.1 hA hE hc.2⟩

private theorem z_mixed_restrict {d : ℕ} (Q P : ℝ≥0∞)
    {I J : Set ℝ} (hIJ : I ⊆ J) (D : Set (Space d)) (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (J ×ˢ univ))) :
    mixedLpNorm Q P I D w ≤ mixedLpNorm Q P J univ w := by
  let wm : SpaceTime d → ℝ := hw.mk w
  have heq : w =ᵐ[volume.restrict (I ×ˢ D)] wm :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ (subset_univ D)) hw.ae_eq_mk
  calc
    _ = mixedLpNorm Q P I D wm := mixedLpNorm_congr_ae Q P I D heq
    _ ≤ mixedLpNorm Q P I univ wm :=
      mixedLpNorm_mono_space Q P I (subset_univ D) wm hw.measurable_mk
    _ ≤ mixedLpNorm Q P J univ wm := mixedLpNorm_mono_time Q P hIJ univ wm
    _ = _ := (mixedLpNorm_congr_ae Q P J univ hw.ae_eq_mk).symm

private theorem z_dyadic_coefficient (D : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) / ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 =
      2 ^ (4 * D + 2) * (2 ^ (D + 2)) ^ n := by
  have hp (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp only [one_div, inv_pow]
  rw [hp (n + 4), hp (n + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (D + 2)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

/-- Convert the cutoff's energy bound into the real mixed-level recurrence
before estimating the geometric coefficient. -/
theorem positiveLevel_z_step_toReal {d n : ℕ} {κ N k kNext gap Cs C : ℝ}
    {mass indicator indicatorNext : ℝ≥0∞}
    (hκ : 0 ≤ κ) (hN : 0 < N) (hk : 0 < k) (hlevelNext : k < kNext)
    (hlevelUpperNext : kNext ≤ 2 * N) (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (hgapPos : 0 < gap)
    (hdeltaExact : kNext - k = N * (1 / 2 : ℝ) ^ (n + 1))
    (hMass : mass < ∞) (hIndicator : indicator < ∞)
    (hbound : ENNReal.ofReal ((kNext - k) ^ 2) * indicatorNext ^ 2 ≤
      ENNReal.ofReal (Cs * (C * gap ^ (-((d : ℝ) + 2)))) *
        (mass + ENNReal.ofReal (k ^ 2) * indicator ^ (2 * (1 + κ)))) :
    let D := (d : ℝ) + 2
    let Y := ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass).toReal
    let Z := (indicator ^ (2 : ℕ)).toReal
    let ZNext := (indicatorNext ^ (2 : ℕ)).toReal
    ZNext ≤ (4 * Cs * C * (gap ^ (-D) / ((1 / 2 : ℝ) ^ (n + 1)) ^ 2)) *
      (Y + Z ^ (1 + κ)) := by
  intro D Y Z ZNext
  have hgainfin : indicator ^ (2 * (1 + κ)) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hIndicator.ne
  have hRfin : ENNReal.ofReal (Cs * (C * gap ^ (-D))) *
      (mass + ENNReal.ofReal (k ^ 2) * indicator ^ (2 * (1 + κ))) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hMass,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgainfin⟩)
  change _ ≤ ENNReal.ofReal (Cs * (C * gap ^ (-D))) * _ at hbound
  have hr := ENNReal.toReal_mono hRfin.ne hbound
  have hcoef0 : 0 ≤ Cs * (C * gap ^ (-D)) := by
    exact mul_nonneg hCs (mul_nonneg hC (Real.rpow_nonneg hgapPos.le _))
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg (kNext - k)),
    ENNReal.toReal_ofReal (sq_nonneg (k)),
    ENNReal.toReal_ofReal hcoef0,
    ENNReal.toReal_add hMass.ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgainfin).ne,
    ← ENNReal.toReal_rpow] at hr
  have hgain : indicator.toReal ^ (2 * (1 + κ)) = Z ^ (1 + κ) := by
    dsimp [Z]
    rw [ENNReal.toReal_pow, Real.rpow_mul ENNReal.toReal_nonneg, Real.rpow_two]
  rw [hgain] at hr
  have hmass : (mass).toReal = N ^ 2 * Y := by
    dsimp [Y]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hN.le]
    field_simp [hN.ne']
  have hlevelUpper : k ≤ 2 * N := hlevelNext.le.trans hlevelUpperNext
  have hlevelSq : k ^ 2 ≤ 4 * N ^ 2 := by
    calc
      k ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hk.le hlevelUpper 2
      _ = 4 * N ^ 2 := by ring
  have hYN : 0 ≤ Y := ENNReal.toReal_nonneg
  have hZN : 0 ≤ Z ^ (1 + κ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hparent : (mass).toReal + k ^ 2 * Z ^ (1 + κ) ≤
      4 * N ^ 2 * (Y + Z ^ (1 + κ)) := by
    rw [hmass]
    have hm := mul_le_mul_of_nonneg_right hlevelSq hZN
    have hy := mul_nonneg (sq_nonneg N) hYN
    nlinarith only [hm, hy]
  have hdeltaPos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hdelta : 0 < kNext - k := sub_pos.mpr hlevelNext
  have hzn : (kNext - k) ^ 2 * ZNext ≤
      (Cs * (C * gap ^ (-D))) *
        (4 * N ^ 2 * (Y + Z ^ (1 + κ))) := by
    exact hr.trans (mul_le_mul_of_nonneg_left hparent hcoef0)
  have hdiv : ZNext ≤
      (4 * Cs * C * (gap ^ (-D) / ((1 / 2 : ℝ) ^ (n + 1)) ^ 2)) *
        (Y + Z ^ (1 + κ)) := by
    have hdivide : ZNext ≤
        ((Cs * (C * gap ^ (-D))) *
          (4 * N ^ 2 * (Y + Z ^ (1 + κ)))) / (kNext - k) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hdelta)).2 (by simpa only [mul_comm] using hzn)
    calc
      ZNext ≤ _ := hdivide
      _ = _ := by
        rw [hdeltaExact]
        field_simp [hN.ne', hdeltaPos.ne']
  exact hdiv

private theorem z_iteration_real_step {d n : ℕ} {κ N k kNext gap Cs C : ℝ}
    {mass indicator indicatorNext : ℝ≥0∞}
    (hκ : 0 ≤ κ) (hN : 0 < N) (hk : 0 < k) (hlevelNext : k < kNext)
    (hlevelUpperNext : kNext ≤ 2 * N) (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (hgapPos : 0 < gap)
    (hgapExact : gap = (1 / 2 : ℝ) ^ (n + 4))
    (hdeltaExact : kNext - k = N * (1 / 2 : ℝ) ^ (n + 1))
    (hMass : mass < ∞) (hIndicator : indicator < ∞)
    (hbound : ENNReal.ofReal ((kNext - k) ^ 2) * indicatorNext ^ 2 ≤
      ENNReal.ofReal (Cs * (C * gap ^ (-((d : ℝ) + 2)))) *
        (mass + ENNReal.ofReal (k ^ 2) * indicator ^ (2 * (1 + κ)))) :
    let D := (d : ℝ) + 2
    let M0 := 4 * Cs * C * 2 ^ (4 * D + 2)
    let M := max 1 M0
    let Y := ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass).toReal
    let Z := (indicator ^ (2 : ℕ)).toReal
    let ZNext := (indicatorNext ^ (2 : ℕ)).toReal
    ZNext ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n * (Y + Z ^ (1 + κ)) := by
  intro D M0 M Y Z ZNext
  have hdiv := positiveLevel_z_step_toReal (d := d) hκ hN hk hlevelNext hlevelUpperNext hCs hC
    hgapPos hdeltaExact hMass hIndicator hbound
  have hYN : 0 ≤ Y := ENNReal.toReal_nonneg
  have hZN : 0 ≤ Z ^ (1 + κ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  change ZNext ≤ (4 * Cs * C * (gap ^ (-D) / ((1 / 2 : ℝ) ^ (n + 1)) ^ 2)) *
    (Y + Z ^ (1 + κ)) at hdiv
  rw [hgapExact, z_dyadic_coefficient D n] at hdiv
  have hD : D + 2 = (d : ℝ) + 4 := by dsimp [D]; ring
  rw [hD] at hdiv
  have hM0 : M0 ≤ M := le_max_right _ _
  have hgrowth : 0 ≤ ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n := by positivity
  have hsum : 0 ≤ Y + Z ^ (1 + κ) := add_nonneg hYN hZN
  calc
    ZNext ≤ M0 * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y + Z ^ (1 + κ)) := by
      simpa only [M0, mul_assoc] using hdiv
    _ ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n * (Y + Z ^ (1 + κ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM0 hgrowth) hsum

/-- The actual Z half of the two-sequence unit-cylinder iteration. The
normalization height controls the original source and original ordinary tail.
The recurrence constant is chosen before the domain, kernel and PDE data. -/
theorem publicWeak_unit_positiveLevel_z_recurrence
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ N : ℝ, 0 < N →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal N →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal N) →
      let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (n + 2)
      let level : ℕ → ℝ := fun n => N + N * (1 - (1 / 2 : ℝ) ^ n)
      let I : ℕ → Set ℝ := fun n => Ioo (-(rho n) ^ (2 * s)) 0
      let B : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) (rho n)
      let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in I n ×ˢ B n,
        ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
      let indicatorNorm : ℕ → ℝ≥0∞ := fun n => mixedLpNorm Q P (I n) (B n)
        (fun z => if level n < u z then (1 : ℝ) else 0)
      let Y : ℕ → ℝ := fun n => ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass n).toReal
      let Z : ℕ → ℝ := fun n => (indicatorNorm n ^ (2 : ℕ)).toReal
      (∀ n, mass n < ∞ ∧ indicatorNorm n < ∞) ∧
      ∀ n, Z (n + 1) ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n + Z n ^ (1 + κ)) := by
  intro κ Q P
  have factory := strict_mixed_iteration_holder_exponents (d : ℝ) s hs0 hds
    q r qprime rprime hgap
  rcases factory with ⟨hκ, _hqprime, _hrprime, hQ, hQfin, hP, hPfin,
    _hU, _hUfin, _hV, _hVfin, _hPmax, hcritical, _hQT, _hPT⟩
  have squared := parabolic_mixed_energy_squared s ⟨hs0, hs1⟩ hds
  refine squared.elim ?_
  intro Cs hCs
  have caccioppoli := publicWeak_unit_positiveLevel_caccioppoli_exists hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine caccioppoli.elim ?_
  intro C hC
  refine hC.2.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Ctime hCtime
  let D : ℝ := (d : ℝ) + 2
  let M0 : ℝ := 4 * Cs * C * 2 ^ (4 * D + 2)
  let M : ℝ := max 1 M0
  refine ⟨M, le_max_left _ _, ?_⟩
  intro Ω hΩ K hK u f hu hzero N hN hfheight htailheight rho level I B mass indicatorNorm Y Z
  let mid : ℕ → ℝ := fun n => (rho n + rho (n + 1)) / 2
  have geom := unit_iteration_geometry N hN
  have hg := geom.1
  have ht := geom.2.1 s hs0
  have hIunit (n : ℕ) : I n ⊆ Ioo (-1) 0 := by
    simpa only [Real.one_rpow] using (ht n).2.2.2
  have hBunit (n : ℕ) : B n ⊆ Metric.ball (0 : Space d) 1 :=
    Metric.ball_subset_ball ((hg n).2.2.2.1.trans (by norm_num))
  have hzeroFull : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ (Ω ∩ Metric.ball (0 : Space d) 1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ Metric.ball (0 : Space d) 1) (Metric.ball (0 : Space d) 1) u f hu
    Metric.isOpen_ball.measurableSet hzeroFull
  have huMeas := hu.2.2.2.1
  let um : SpaceTime d → ℝ := huMeas.mk u
  have hum : Measurable um := huMeas.measurable_mk
  have huEq (n : ℕ) : u =ᵐ[volume.restrict (I n ×ˢ B n)] um :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (hIunit n) (subset_univ (B n))) huMeas.ae_eq_mk
  have hkn (n : ℕ) : 0 < level n := hN.trans_le (hg n).2.2.2.2.2.2.2.1
  have hfinite : ∀ n, mass n < ∞ ∧ indicatorNorm n < ∞ := by
    intro n
    have huLp : MemLp u 2 (volume.restrict (I n ×ˢ B n)) :=
      regional.1.mono_measure (Measure.restrict_mono
        (Set.prod_mono (hIunit n) (hBunit n)) le_rfl)
    have hvMeas := (levelPositivePart_lipschitz (level n)).continuous.comp_aestronglyMeasurable
      huLp.aestronglyMeasurable
    have hvLp : MemLp (fun z => levelPositivePart (level n) (u z)) 2
        (volume.restrict (I n ×ˢ B n)) := by
      apply MemLp.of_le_mul (c := 1) huLp hvMeas
      filter_upwards [] with z
      simpa only [Real.norm_eq_abs, one_mul] using
        levelPositivePart_abs_le_abs (level n) (u z) (hkn n).le
    have hm : mass n < ∞ := by
      change (∫⁻ z in I n ×ˢ B n, ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)) < ∞
      rw [← ofReal_integral_eq_lintegral_ofReal hvLp.integrable_sq
        (ae_of_all _ (fun z => sq_nonneg (levelPositivePart (level n) (u z))))]
      exact ENNReal.ofReal_lt_top
    let S : Set (SpaceTime d) := {z | level n < um z}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hum
    have hi := (mixedLpNorm_indicator_const_one_bound Q P
      (ne_of_gt (zero_lt_two.trans hQ)) hQfin.ne
      (ne_of_gt (zero_lt_two.trans hP)) hPfin.ne
      (I n) (B n) measure_Ioo_lt_top Metric.isBounded_ball.measure_lt_top S hS).2
    have heq : mixedLpNorm Q P (I n) (B n) (fun z => if level n < u z then (1 : ℝ) else 0) =
        mixedLpNorm Q P (I n) (B n) (S.indicator (fun _ => (1 : ℝ))) := by
      apply mixedLpNorm_congr_ae
      filter_upwards [huEq n] with z hz
      simp only [S, indicator_apply, mem_ofPred_eq, hz]
    exact ⟨hm, heq.trans_lt hi⟩
  refine ⟨hfinite, ?_⟩
  intro n
  have hn := hg n
  rcases hn with ⟨hrnext, hrmid, hmidrho, hrho1, _h34, _hrgap, hgapExact,
    hNlevel, hlevelNext, hlevelUpperNext, hdeltaExact⟩
  have hmidhalf : 1 / 2 ≤ mid n := hrnext.le.trans hrmid.le
  have hrhoOne : rho n ≤ 1 := hrho1.trans (by norm_num)
  have cutoff := hCtime.2 (mid n) (rho n) hmidhalf hmidrho hrhoOne
  refine cutoff.elim ?_
  intro eta afterEta
  refine afterEta.elim ?_
  intro zeta data
  rcases data with ⟨heta, hetarange, hetaone, _hetacompact, _hetasupport, _hetaLip,
    hzeta, hzetarange, _hzetazero, hzetaone, _hzetaderiv, hactual⟩
  have htailLevel : ∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
      tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal (level n) := by
    filter_upwards [htailheight] with t ht
    exact ht.trans (ENNReal.ofReal_le_ofReal hNlevel)
  have energy := hactual Ω hΩ K hK u f hu hzero (level n) (hkn n)
    (hfheight.trans (ENNReal.ofReal_le_ofReal hNlevel)) htailLevel
  let w : SpaceTime d → ℝ := fun z => zeta z.1 * (eta z.2 * levelPositivePart (level n) (u z))
  change mixedLpNorm ∞ 2 (I n) univ w < ∞ ∧
    (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
    (mixedLpNorm ∞ 2 (I n) univ w) ^ 2 +
      (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
    ENNReal.ofReal (C * (rho n - mid n) ^ (-D)) *
      (mass n + ENNReal.ofReal (level n ^ 2) * indicatorNorm n ^ (2 * (1 + κ))) at energy
  have huw : AEStronglyMeasurable w (volume.restrict (I n ×ˢ univ)) := by
    have huI := huMeas.mono_measure (Measure.restrict_mono
      (Set.prod_mono (hIunit n) Subset.rfl) le_rfl)
    exact ((hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((heta.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
        ((levelPositivePart_lipschitz (level n)).continuous.comp_aestronglyMeasurable huI)))
  have crit := hCs.2 Q P hQ.le hP.le hcritical (I n) w huw energy.1 energy.2.1
  have hinnerEq : mixedLpNorm Q P (I (n + 1)) (B (n + 1))
      (fun z => levelPositivePart (level n) (u z)) =
      mixedLpNorm Q P (I (n + 1)) (B (n + 1)) w := by
    apply mixedLpNorm_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)] with z hz
    have hx : z.2 ∈ Metric.closedBall (0 : Space d) (mid n) :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrmid.le) hz.2)
    have htinner : z.1 ∈ Ioo (-(mid n) ^ (2 * s)) 0 := (ht n).2.1 hz.1
    simp only [w, hetaone _ hx, hzetaone _ htinner.1.le, one_mul]
  have hgapnorm := mixedLpNorm_superlevel_gap_mul_le_positivePart Q P
    (I (n + 1)) (B (n + 1)) um (level n) (level (n + 1)) hlevelNext hum
  have hindEq : mixedLpNorm Q P (I (n + 1)) (B (n + 1))
      (fun z => if level (n + 1) < um z then (1 : ℝ) else 0) = indicatorNorm (n + 1) := by
    apply mixedLpNorm_congr_ae
    filter_upwards [huEq (n + 1)] with z hz
    simp only [hz]
  have hlevelEq : mixedLpNorm Q P (I (n + 1)) (B (n + 1))
      (fun z => levelPositivePart (level n) (um z)) =
      mixedLpNorm Q P (I (n + 1)) (B (n + 1)) (fun z => levelPositivePart (level n) (u z)) := by
    apply mixedLpNorm_congr_ae
    filter_upwards [huEq (n + 1)] with z hz
    rw [hz]
  rw [hindEq, hlevelEq, hinnerEq] at hgapnorm
  have hInext : I (n + 1) ⊆ I n := (ht n).2.1.trans (ht n).2.2.1
  have hgapNorm : ENNReal.ofReal (level (n + 1) - level n) * indicatorNorm (n + 1) ≤
      mixedLpNorm Q P (I n) univ w :=
    hgapnorm.trans (z_mixed_restrict Q P hInext (B (n + 1)) w huw)
  have hgapSq := pow_le_pow_left₀ (by positivity :
      (0 : ℝ≥0∞) ≤ ENNReal.ofReal (level (n + 1) - level n) * indicatorNorm (n + 1)) hgapNorm 2
  have hbound : ENNReal.ofReal ((level (n + 1) - level n) ^ 2) * indicatorNorm (n + 1) ^ 2 ≤
      ENNReal.ofReal (Cs * (C * (rho n - mid n) ^ (-D))) *
        (mass n + ENNReal.ofReal (level n ^ 2) * indicatorNorm n ^ (2 * (1 + κ))) := by
    calc
      _ = (ENNReal.ofReal (level (n + 1) - level n) * indicatorNorm (n + 1)) ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow (sub_pos.mpr hlevelNext).le]
      _ ≤ ENNReal.ofReal Cs *
          ((mixedLpNorm ∞ 2 (I n) univ w) ^ 2 +
            ∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) := hgapSq.trans crit.2
      _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal (C * (rho n - mid n) ^ (-D)) *
          (mass n + ENNReal.ofReal (level n ^ 2) * indicatorNorm n ^ (2 * (1 + κ)))) :=
        mul_le_mul_right energy.2.2 _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCs.1.le]
  exact z_iteration_real_step (d := d) hκ.le hN (hkn n) hlevelNext hlevelUpperNext.le
    hCs.1.le hC.1.le (sub_pos.mpr hmidrho) hgapExact hdeltaExact
    (hfinite n).1 (hfinite n).2 hbound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
