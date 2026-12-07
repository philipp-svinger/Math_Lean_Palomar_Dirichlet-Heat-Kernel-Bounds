/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.AEHolderRepresentative
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A conditional conversion from a double-AE parabolic pair bound to a
same-constant Hölder representative on the proper quarter-cylinder subtype.
This module contains no PDE estimate or producer of the input bound. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology

private theorem quarterCylinder_parabolic_le_holder
    {d : ℕ} {beta gamma nu K M : ℝ}
    (hbeta : 0 < beta) (hgamma : 0 < gamma) (hnu : 0 < nu)
    (hnuBeta : nu ≤ beta) (hnuGamma : nu ≤ gamma)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (u : SpaceTime d → ℝ)
    (z w : {z : SpaceTime d // z ∈ Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)})
    (hzw : |u z.val - u w.val| ≤ K *
      (‖z.val.2 - w.val.2‖ ^ beta + |z.val.1 - w.val.1| ^ gamma) * M) :
    |u z.val - u w.val| ≤ (2 * K * M) * dist z w ^ nu := by
  let delta : ℝ := dist z w
  have hdist : dist z w =
      max (|z.val.1 - w.val.1|) (‖z.val.2 - w.val.2‖) := by
    change dist z.val w.val = _
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  have hzTime0 : dist z.val.1 0 < (1 / 4 : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (le_of_lt z.property.1.2)]
    linarith only [z.property.1.1]
  have hwTime0 : dist w.val.1 0 < (1 / 4 : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (le_of_lt w.property.1.2)]
    linarith only [w.property.1.1]
  have hzSpace0 : dist (0 : Space d) z.val.2 < (1 / 4 : ℝ) := by
    simpa only [Metric.mem_ball'] using z.property.2
  have hwSpace0 : dist (0 : Space d) w.val.2 < (1 / 4 : ℝ) := by
    simpa only [Metric.mem_ball'] using w.property.2
  have hzSpace0' : dist z.val.2 0 < (1 / 4 : ℝ) := by
    simpa only [dist_comm] using hzSpace0
  have htime : |z.val.1 - w.val.1| < (1 / 2 : ℝ) := by
    calc
      |z.val.1 - w.val.1| = dist z.val.1 w.val.1 := by rw [Real.dist_eq]
      _ ≤ dist z.val.1 0 + dist 0 w.val.1 := dist_triangle _ _ _
      _ < 1 / 4 + 1 / 4 :=
        add_lt_add hzTime0 (by simpa only [dist_comm] using hwTime0)
      _ = 1 / 2 := by norm_num
  have hspace : ‖z.val.2 - w.val.2‖ < (1 / 2 : ℝ) := by
    calc
      ‖z.val.2 - w.val.2‖ = dist z.val.2 w.val.2 := by rw [dist_eq_norm]
      _ ≤ dist z.val.2 0 + dist 0 w.val.2 := dist_triangle _ _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hzSpace0' hwSpace0
      _ = 1 / 2 := by norm_num
  have hdeltaNonneg : 0 ≤ delta := by
    dsimp only [delta]
    exact dist_nonneg
  have hdeltaLeOne : delta ≤ 1 := by
    dsimp only [delta]
    rw [hdist]
    exact (max_lt htime hspace).le.trans (by norm_num)
  have hspaceLe : ‖z.val.2 - w.val.2‖ ≤ delta := by
    dsimp only [delta]
    rw [hdist]
    exact le_max_right _ _
  have htimeLe : |z.val.1 - w.val.1| ≤ delta := by
    dsimp only [delta]
    rw [hdist]
    exact le_max_left _ _
  have hspacePow : ‖z.val.2 - w.val.2‖ ^ beta ≤ delta ^ beta :=
    Real.rpow_le_rpow (norm_nonneg _) hspaceLe hbeta.le
  have htimePow : |z.val.1 - w.val.1| ^ gamma ≤ delta ^ gamma :=
    Real.rpow_le_rpow (abs_nonneg _) htimeLe hgamma.le
  have hdeltaBeta : delta ^ beta ≤ delta ^ nu :=
    Real.rpow_le_rpow_of_exponent_ge' hdeltaNonneg hdeltaLeOne hnu.le hnuBeta
  have hdeltaGamma : delta ^ gamma ≤ delta ^ nu :=
    Real.rpow_le_rpow_of_exponent_ge' hdeltaNonneg hdeltaLeOne hnu.le hnuGamma
  have hsum : ‖z.val.2 - w.val.2‖ ^ beta +
      |z.val.1 - w.val.1| ^ gamma ≤ 2 * delta ^ nu := by
    calc
      _ ≤ delta ^ nu + delta ^ nu :=
        add_le_add (hspacePow.trans hdeltaBeta) (htimePow.trans hdeltaGamma)
      _ = 2 * delta ^ nu := by ring
  have hKM : 0 ≤ K * M := mul_nonneg hK hM
  have hcoeff : K *
      (‖z.val.2 - w.val.2‖ ^ beta + |z.val.1 - w.val.1| ^ gamma) * M ≤
      (2 * K * M) * delta ^ nu := by
    calc
      K * (‖z.val.2 - w.val.2‖ ^ beta +
          |z.val.1 - w.val.1| ^ gamma) * M =
          (K * M) * (‖z.val.2 - w.val.2‖ ^ beta +
            |z.val.1 - w.val.1| ^ gamma) := by ring
      _ ≤ (K * M) * (2 * delta ^ nu) := mul_le_mul_of_nonneg_left hsum hKM
      _ = (2 * K * M) * delta ^ nu := by ring
  calc
    |u z.val - u w.val| ≤ K *
        (‖z.val.2 - w.val.2‖ ^ beta +
          |z.val.1 - w.val.1| ^ gamma) * M := hzw
    _ ≤ (2 * K * M) * dist z w ^ nu := by
      simpa only [delta] using hcoeff

/-- A double-AE parabolic pair estimate on the open backward quarter-cylinder
has a Hölder representative on that cylinder's proper subtype.  The
representative agrees with the original function AE and retains the original
parabolic estimate at every pair of subtype points. -/
theorem exists_holderWith_ae_eq_of_ae_parabolic_pair_bound_on_quarterCylinder
    {d : ℕ} {s beta K M : ℝ}
    (hs : 0 < s) (hbeta : 0 < beta)
    (_hbeta_lt : beta < min 1 (2 * s))
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (u : SpaceTime d → ℝ)
    (hpair : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)),
      ∀ᵐ w ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)),
        |u z - u w| ≤ K *
          (‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s))) * M) :
    ∃ v : {z : SpaceTime d // z ∈
        Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → ℝ,
      HolderWith (Real.toNNReal (2 * K * M))
        (Real.toNNReal (min beta (beta / (2 * s)))) v ∧
      (∀ᵐ z : {z : SpaceTime d // z ∈
          Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} ∂
        (volume : Measure (SpaceTime d)).comap
          (Subtype.val : {z : SpaceTime d // z ∈
            Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → SpaceTime d),
        u z.val = v z) ∧
      ∀ z w : {z : SpaceTime d // z ∈
        Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)},
        |v z - v w| ≤ K *
          (‖z.val.2 - w.val.2‖ ^ beta +
            |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M := by
  let D : Set (SpaceTime d) :=
    Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_ball
  let μD : Measure D := (volume : Measure (SpaceTime d)).comap
    (Subtype.val : D → SpaceTime d)
  have hμDopen : μD.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure (SpaceTime d))
      hDopen.isOpenEmbedding_subtypeVal
  let : μD.IsOpenPosMeasure := hμDopen
  have hsub : ∀ᵐ z : D ∂μD, ∀ᵐ w : D ∂μD,
      |u z.val - u w.val| ≤ K *
        (‖z.val.2 - w.val.2‖ ^ beta +
          |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M := by
    have houter : ∀ᵐ z : D ∂μD, ∀ᵐ w ∂
        (volume : Measure (SpaceTime d)).restrict D,
        |u z.val - u w| ≤ K *
          (‖z.val.2 - w.2‖ ^ beta +
            |z.val.1 - w.1| ^ (beta / (2 * s))) * M :=
      (ae_restrict_iff_subtype hDopen.measurableSet).1 hpair
    filter_upwards [houter] with z hz
    exact (ae_restrict_iff_subtype hDopen.measurableSet).1 hz
  let gamma : ℝ := beta / (2 * s)
  let nu : ℝ := min beta gamma
  have hs2 : 0 < 2 * s := mul_pos (by norm_num) hs
  have hgamma : 0 < gamma := by
    dsimp only [gamma]
    exact div_pos hbeta hs2
  have hnu : 0 < nu := lt_min hbeta hgamma
  have hnuBeta : nu ≤ beta := min_le_left _ _
  have hnuGamma : nu ≤ gamma := min_le_right _ _
  have hCM : 0 ≤ 2 * K * M :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) hM
  have hCcast : ((Real.toNNReal (2 * K * M) : ℝ≥0) : ℝ) = 2 * K * M :=
    Real.coe_toNNReal _ hCM
  have hnuCast : ((Real.toNNReal nu : ℝ≥0) : ℝ) = nu :=
    Real.coe_toNNReal _ hnu.le
  have hmetricAE : ∀ᵐ z : D ∂μD, ∀ᵐ w : D ∂μD,
      dist (u z.val) (u w.val) ≤
        (Real.toNNReal (2 * K * M) : ℝ) *
          dist z w ^ ((Real.toNNReal nu : ℝ)) := by
    filter_upwards [hsub] with z hz
    filter_upwards [hz] with w hzw
    have h := quarterCylinder_parabolic_le_holder hbeta hgamma hnu hnuBeta hnuGamma hK hM u z w hzw
    simpa only [Real.dist_eq, hCcast, hnuCast] using h
  have hnuNN : 0 < Real.toNNReal nu := Real.toNNReal_pos.mpr hnu
  obtain ⟨v, hv, huv⟩ := exists_holderWith_ae_eq_of_ae_pair_bound
    μD (fun z : D => u z.val)
    (Real.toNNReal (2 * K * M)) (Real.toNNReal nu) hnuNN hmetricAE
  have hvcont : Continuous v := (hv.uniformContinuous hnuNN).continuous
  let B : D → D → Prop := fun z w =>
    |v z - v w| ≤ K *
      (‖z.val.2 - w.val.2‖ ^ beta +
        |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M
  have hclosedRight (z : D) : IsClosed {w : D | B z w} := by
    dsimp only [B]
    apply isClosed_le
    · exact continuous_abs.comp (continuous_const.sub hvcont)
    · have hspace : Continuous (fun w : D => ‖z.val.2 - w.val.2‖) :=
        continuous_norm.comp
          (continuous_const.sub (continuous_snd.comp continuous_subtypeVal))
      have htime : Continuous (fun w : D => |z.val.1 - w.val.1|) :=
        continuous_abs.comp
          (continuous_const.sub (continuous_fst.comp continuous_subtypeVal))
      have hspacePow : Continuous (fun w : D =>
          ‖z.val.2 - w.val.2‖ ^ beta) :=
        (Real.continuous_rpow_const hbeta.le).comp hspace
      have htimePow : Continuous (fun w : D =>
          |z.val.1 - w.val.1| ^ (beta / (2 * s))) :=
        (Real.continuous_rpow_const (div_nonneg hbeta.le (le_of_lt hs2))).comp htime
      exact (continuous_const.mul (hspacePow.add htimePow)).mul continuous_const
  have hclosedLeft (w : D) : IsClosed {z : D | B z w} := by
    dsimp only [B]
    apply isClosed_le
    · exact continuous_abs.comp (hvcont.sub continuous_const)
    · have hspace : Continuous (fun z : D => ‖z.val.2 - w.val.2‖) :=
        continuous_norm.comp
          ((continuous_snd.comp continuous_subtypeVal).sub continuous_const)
      have htime : Continuous (fun z : D => |z.val.1 - w.val.1|) :=
        continuous_abs.comp
          ((continuous_fst.comp continuous_subtypeVal).sub continuous_const)
      have hspacePow : Continuous (fun z : D =>
          ‖z.val.2 - w.val.2‖ ^ beta) :=
        (Real.continuous_rpow_const hbeta.le).comp hspace
      have htimePow : Continuous (fun z : D =>
          |z.val.1 - w.val.1| ^ (beta / (2 * s))) :=
        (Real.continuous_rpow_const (div_nonneg hbeta.le (le_of_lt hs2))).comp htime
      exact (continuous_const.mul (hspacePow.add htimePow)).mul continuous_const
  have hvpairAE : ∀ᵐ z : D ∂μD, ∀ᵐ w : D ∂μD, B z w := by
    filter_upwards [hsub, huv] with z hzw hzu
    filter_upwards [hzw, huv] with w hbound hwu
    dsimp only [B]
    calc
      |v z - v w| = |u z.val - u w.val| := by rw [hzu, hwu]
      _ ≤ K * (‖z.val.2 - w.val.2‖ ^ beta +
          |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M := hbound
  have hvpairAE_allRight : ∀ᵐ z : D ∂μD, ∀ w : D, B z w := by
    filter_upwards [hvpairAE] with z hz
    have hdense : Dense {w : D | B z w} := μD.dense_of_ae hz
    have hset : {w : D | B z w} = Set.univ :=
      (hclosedRight z).closure_eq.symm.trans hdense.closure_eq
    intro w
    have hw : w ∈ {w : D | B z w} := by
      rw [hset]
      exact Set.mem_univ _
    exact hw
  have hvpair_all : ∀ z w : D, B z w := by
    intro z w
    have hae : ∀ᵐ z : D ∂μD, B z w :=
      hvpairAE_allRight.mono (fun z hz => hz w)
    have hdense : Dense {z : D | B z w} := μD.dense_of_ae hae
    have hset : {z : D | B z w} = Set.univ :=
      (hclosedLeft w).closure_eq.symm.trans hdense.closure_eq
    have hz : z ∈ {z : D | B z w} := by
      rw [hset]
      exact Set.mem_univ _
    exact hz
  refine ⟨v, hv, huv, ?_⟩
  intro z w
  exact hvpair_all z w

end MathLeanDirichletHeatKernelBounds.Internal.Interior
