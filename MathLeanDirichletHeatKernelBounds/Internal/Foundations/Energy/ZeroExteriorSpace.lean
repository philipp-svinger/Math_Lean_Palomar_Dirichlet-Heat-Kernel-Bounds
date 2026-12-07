/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpaceComplete
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Group.Prod

/-! The closed zero exterior subspace of the Gagliardo graph. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure

variable {d : ℕ}

namespace Hs

/-- The first graph projection as a continuous linear map. -/
def toL2CLM (s : ℝ) : Hs d s →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  (WithLp.fstL 2 ℝ
    (Lp ℝ 2 (volume : Measure (Space d)))
    (Lp ℝ 2 (volume : Measure (Space d × Space d)))).comp (hsGraph d s).subtypeL

@[simp] theorem toL2CLM_apply (s : ℝ) (u : Hs d s) :
    toL2CLM s u = toL2 s u := rfl

end Hs

/-- The exterior restriction of the first graph component. -/
def hsExteriorCLM (s : ℝ) (D : Set (Space d)) :
    Hs d s →L[ℝ] Lp ℝ 2 ((volume : Measure (Space d)).restrict Dᶜ) :=
  (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 Dᶜ).comp
    (Hs.toL2CLM s)

/-- The closed zero exterior space, defined by an L² restriction kernel. -/
def HsZero (d : ℕ) (s : ℝ) (D : Set (Space d)) : Submodule ℝ (Hs d s) :=
  (hsExteriorCLM (d := d) s D).ker

theorem isClosed_HsZero (s : ℝ) (D : Set (Space d)) :
    IsClosed (HsZero d s D : Set (Hs d s)) :=
  (hsExteriorCLM (d := d) s D).isClosed_ker

instance instCompleteSpaceHsZero (s : ℝ) (D : Set (Space d)) :
    CompleteSpace (HsZero d s D) := by
  let : IsClosed (HsZero d s D : Set (Hs d s)) := isClosed_HsZero s D
  infer_instance

namespace HsZero

/-- The first component vanishes almost everywhere on the exterior. -/
theorem exterior_ae_zero (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    (Hs.toL2 s (u : Hs d s) : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
      0 := by
  have h : hsExteriorCLM s D (u : Hs d s) = 0 := u.property
  apply (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s (u : Hs d s))).symm.trans
  change LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Dᶜ
    (Hs.toL2 s (u : Hs d s)) = 0 at h
  rw [h]
  exact (Lp.coeFn_zero (E := ℝ) (p := 2)
    (μ := (volume : Measure (Space d)).restrict Dᶜ))

/-- A finite-energy function vanishing on the exterior defines a zero-exterior graph element. -/
def ofMemHs (s : ℝ) (D : Set (Space d)) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    HsZero d s D := by
  refine ⟨Hs.ofMemHs s v hv, ?_⟩
  apply Lp.ext
  have hz : (Hs.toL2 s (Hs.ofMemHs s v hv) : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
      (0 : Space d → ℝ) := (Hs.ofMemHs_ae s v hv).restrict.trans hzero
  exact (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s (Hs.ofMemHs s v hv))).trans
    (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d)).restrict Dᶜ)).symm)

/-- A finite-energy function supported in the domain has zero exterior trace. -/
def ofMemHs_support (s : ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (v : Space d → ℝ) (hv : MemHs s v) (hsupp : Function.support v ⊆ D) :
    HsZero d s D :=
  ofMemHs s D v hv <| ae_restrict_of_forall_mem hD.compl (by
    intro x hx
    have hnot : x ∉ Function.support v := fun hxv => hx (hsupp hxv)
    exact Function.notMem_support.mp hnot)

/-- Restriction of the first component to the domain. -/
def toL2Domain (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
  LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
    (Hs.toL2 s (u : Hs d s))

/-- The domain inclusion is a continuous linear map. -/
def toL2DomainCLM (s : ℝ) (D : Set (Space d)) :
    HsZero d s D →L[ℝ] Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
  (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp
    ((Hs.toL2CLM s).comp (HsZero d s D).subtypeL)

@[simp] theorem toL2DomainCLM_apply (s : ℝ) (D : Set (Space d))
    (u : HsZero d s D) : toL2DomainCLM s D u = toL2Domain s D u := rfl

/-- The domain L² norm is bounded by the Hˢ norm. -/
theorem norm_toL2Domain_le (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    ‖toL2Domain s D u‖ ≤ ‖u‖ := by
  exact (norm_Lp_toLp_restrict_le D (Hs.toL2 s (u : Hs d s))).trans
    (WithLp.norm_fst_le (x := (u : Hs d s).val))

/-- The spatial restriction determines a zero-exterior graph element. -/
theorem toL2Domain_injective (s : ℝ) (D : Set (Space d)) :
    Function.Injective (toL2Domain (d := d) s D) := by
  intro u v huv
  apply Subtype.ext
  apply Hs.toL2_injective s
  apply Lp.ext
  apply ae_of_ae_restrict_of_ae_restrict_compl D
  · have hu := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (u : Hs d s))
    have hv := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
    change LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D
      (Hs.toL2 s (u : Hs d s)) =
      LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D
        (Hs.toL2 s (v : Hs d s)) at huv
    exact hu.symm.trans (huv ▸ hv)
  · exact (exterior_ae_zero s D u).trans (exterior_ae_zero s D v).symm

/-- Enlarging the domain enlarges the zero-exterior space. -/
def mono (s : ℝ) {D E : Set (Space d)} (hDE : D ⊆ E) :
    HsZero d s D →ₗ[ℝ] HsZero d s E :=
  (HsZero d s D).inclusion (by
    intro u hu
    apply Lp.ext
    have hz : (Hs.toL2 s (u : Hs d s) : Space d → ℝ) =ᵐ[volume.restrict Eᶜ]
        (0 : Space d → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr hDE)
        (exterior_ae_zero s D ⟨u, hu⟩)
    exact (LpToLpRestrictCLM_coeFn ℝ Eᶜ (Hs.toL2 s (u : Hs d s))).trans
      (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := (volume : Measure (Space d)).restrict Eᶜ)).symm))

/-- For zero-exterior functions, the whole-space and domain spatial L² norms agree. -/
theorem norm_toL2_eq_norm_toL2Domain (s : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D) (u : HsZero d s D) :
    ‖Hs.toL2 s (u : Hs d s)‖ = ‖toL2Domain s D u‖ := by
  have hindicator := indicator_ae_eq_of_restrict_compl_ae_eq_zero hD
    (exterior_ae_zero s D u)
  rw [Lp.norm_def, Lp.norm_def]
  rw [← eLpNorm_congr_ae hindicator,
    eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_ae
      (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (u : Hs d s))).symm)

end HsZero

/-- A near/far radial majorant for the fractional energy of a compactly supported Lipschitz
function. -/
def compactEnergyRadialMajorant (s : ℝ) (z : Space d) : ℝ :=
  (Metric.ball (0 : Space d) 1).indicator
      (fun z => ‖z‖ ^ (2 - (d : ℝ) - 2 * s)) z +
    (Metric.ball (0 : Space d) 1)ᶜ.indicator
      (fun z => ‖z‖ ^ (-(d : ℝ) - 2 * s)) z

theorem integrable_compactEnergyRadialMajorant (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (compactEnergyRadialMajorant (d := d) s) volume := by
  have hnear := integrableOn_norm_rpow_ball hd
    (a := 2 - (d : ℝ) - 2 * s) (x := (0 : Space d)) (R := 1) (by linarith) (by norm_num)
  have hfar := integrableOn_norm_rpow_compl_ball hd
    (a := -(d : ℝ) - 2 * s) (x := (0 : Space d)) (R := 1) (by linarith) (by norm_num)
  unfold compactEnergyRadialMajorant
  convert (hnear.integrable_indicator Metric.isOpen_ball.measurableSet).add
    (hfar.integrable_indicator Metric.isOpen_ball.measurableSet.compl) using 1;
    funext z; simp

/-- The radial energy majorant remains integrable after coupling one endpoint to
a finite-volume set. The shear is the translation invariance of spatial volume. -/
theorem integrable_compactEnergyRadialMajorant_pair (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (K : Set (Space d)) (hK : MeasurableSet K)
    (hKfinite : (volume : Measure (Space d)) K ≠ ⊤) :
    Integrable (fun z : Space d × Space d =>
      K.indicator (fun _ => (1 : ℝ)) z.1 *
        compactEnergyRadialMajorant s (z.2 - z.1)) volume := by
  have hKI : Integrable (K.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hKfinite).integrable_indicator hK
  have hprod := hKI.mul_prod (integrable_compactEnergyRadialMajorant hd hs0 hs1)
  have hshear := (measurePreserving_prod_sub
    (volume : Measure (Space d)) (volume : Measure (Space d))).integrable_comp_of_integrable
      hprod
  rw [← space_pair_volume_eq_prod] at hshear
  convert hshear using 1
  rfl

theorem integrable_compactEnergyRadialMajorant_pair_right (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (K : Set (Space d)) (hK : MeasurableSet K)
    (hKfinite : (volume : Measure (Space d)) K ≠ ⊤) :
    Integrable (fun z : Space d × Space d =>
      K.indicator (fun _ => (1 : ℝ)) z.2 *
        compactEnergyRadialMajorant s (z.1 - z.2)) volume := by
  have hKI : Integrable (K.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hKfinite).integrable_indicator hK
  have hprod := hKI.mul_prod (integrable_compactEnergyRadialMajorant hd hs0 hs1)
  have hshear := (measurePreserving_prod_sub_swap
    (volume : Measure (Space d)) (volume : Measure (Space d))).integrable_comp_of_integrable
      hprod
  rw [← space_pair_volume_eq_prod] at hshear
  convert hshear using 1
  rfl

theorem compactEnergyRadialMajorant_neg (s : ℝ) (z : Space d) :
    compactEnergyRadialMajorant s (-z) = compactEnergyRadialMajorant s z := by
  simp [compactEnergyRadialMajorant, Set.indicator, Metric.mem_ball, norm_neg]

theorem compactEnergyRadialMajorant_nonneg (s : ℝ) (z : Space d) :
    0 ≤ compactEnergyRadialMajorant s z := by
  simp only [compactEnergyRadialMajorant]
  by_cases hz : z ∈ Metric.ball (0 : Space d) 1
  · simp [hz, Real.rpow_nonneg (norm_nonneg z)]
  · simp [hz, Real.rpow_nonneg (norm_nonneg z)]

/-- A global Lipschitz and value bound controls the squared difference quotient
by the integrable near/far radial profile. -/
theorem gagliardoDifference_sq_le_compactEnergyRadialMajorant
    (s : ℝ) (v : Space d → ℝ) {L : NNReal} (hL : LipschitzWith L v)
    {M : ℝ} (hM : ∀ x, |v x| ≤ M) (x y : Space d) :
    (gagliardoDifference s v (x, y)) ^ 2 ≤
      ((L : ℝ) ^ 2 + (2 * M) ^ 2) *
        compactEnergyRadialMajorant s (x - y) := by
  let r := ‖x - y‖
  let q := (d : ℝ) + 2 * s
  by_cases hr : r = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr)
    subst y
    have hzero : (gagliardoDifference s v (x, x)) ^ 2 = 0 := by
      simp [gagliardoDifference]
    calc
      (gagliardoDifference s v (x, x)) ^ 2 = 0 := hzero
      _ ≤ ((L : ℝ) ^ 2 + (2 * M) ^ 2) * compactEnergyRadialMajorant s (x - x) := by
        simpa only [sub_self] using
          mul_nonneg (add_nonneg (sq_nonneg (L : ℝ)) (sq_nonneg (2 * M)))
            (compactEnergyRadialMajorant_nonneg s 0)
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have hqpos : 0 < r ^ q := Real.rpow_pos_of_pos hrpos _
  have hlip : |v x - v y| ≤ (L : ℝ) * r := by
    simpa [r, Real.norm_eq_abs] using hL.norm_sub_le x y
  have hsqLip : (v x - v y) ^ 2 ≤ ((L : ℝ) * r) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  have hfar : |v x - v y| ≤ 2 * M := by
    have h := abs_sub_le (v x) 0 (v y)
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [hM x, hM y]
  have hsqFar : (v x - v y) ^ 2 ≤ (2 * M) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hfar 2
  rw [gagliardoDifference_sq]
  change (v x - v y) ^ 2 / r ^ q ≤ _
  by_cases hnear : r < 1
  · have hmem : x - y ∈ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball, r] using hnear
    simp only [compactEnergyRadialMajorant, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), add_zero]
    rw [show 2 - (d : ℝ) - 2 * s = 2 - q by simp [q]; ring,
      Real.rpow_sub hrpos]
    calc
      (v x - v y) ^ 2 / r ^ q ≤ ((L : ℝ) * r) ^ 2 / r ^ q :=
        div_le_div_of_nonneg_right hsqLip hqpos.le
      _ = (L : ℝ) ^ 2 * (r ^ 2 / r ^ q) := by ring
      _ ≤ ((L : ℝ) ^ 2 + (2 * M) ^ 2) * (r ^ 2 / r ^ q) := by
        gcongr
        nlinarith [sq_nonneg (2 * M)]
    simp
  · have hnot : x - y ∉ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball, r] using hnear
    simp only [compactEnergyRadialMajorant, Set.indicator_of_notMem hnot,
      Set.indicator_of_mem (Set.mem_compl hnot), zero_add]
    rw [show -(d : ℝ) - 2 * s = -q by simp [q]; ring,
      Real.rpow_neg hrpos.le]
    calc
      (v x - v y) ^ 2 / r ^ q ≤ (2 * M) ^ 2 / r ^ q :=
        div_le_div_of_nonneg_right hsqFar hqpos.le
      _ = (2 * M) ^ 2 * (r ^ q)⁻¹ := by ring
      _ ≤ ((L : ℝ) ^ 2 + (2 * M) ^ 2) * (r ^ q)⁻¹ := by
        gcongr
        nlinarith [sq_nonneg (L : ℝ)]

/-- The squared quotient is supported on pairs with at least one endpoint in `K`. -/
theorem gagliardoDifference_sq_le_supported_majorant
    (s : ℝ) (v : Space d → ℝ) {L : NNReal} (hL : LipschitzWith L v)
    {M : ℝ} (hM : ∀ x, |v x| ≤ M)
    (K : Set (Space d)) (hsupp : Function.support v ⊆ K)
    (x y : Space d) :
    (gagliardoDifference s v (x, y)) ^ 2 ≤
      (K.indicator (fun _ => (1 : ℝ)) x + K.indicator (fun _ => (1 : ℝ)) y) *
        (((L : ℝ) ^ 2 + (2 * M) ^ 2) *
          compactEnergyRadialMajorant s (x - y)) := by
  let A := ((L : ℝ) ^ 2 + (2 * M) ^ 2) *
    compactEnergyRadialMajorant s (x - y)
  have hA : 0 ≤ A := mul_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (compactEnergyRadialMajorant_nonneg s _)
  have hbase : (gagliardoDifference s v (x, y)) ^ 2 ≤ A :=
    gagliardoDifference_sq_le_compactEnergyRadialMajorant s v hL hM x y
  by_cases hx : x ∈ K
  · have hI : 1 ≤ K.indicator (fun _ => (1 : ℝ)) x +
        K.indicator (fun _ => (1 : ℝ)) y := by
      simp only [Set.indicator_of_mem hx]
      by_cases hy : y ∈ K <;> simp [hy]
    calc
      (gagliardoDifference s v (x, y)) ^ 2 ≤ A := hbase
      _ ≤ (K.indicator (fun _ => (1 : ℝ)) x +
          K.indicator (fun _ => (1 : ℝ)) y) * A := by nlinarith
  by_cases hy : y ∈ K
  · have hI : 1 ≤ K.indicator (fun _ => (1 : ℝ)) x +
        K.indicator (fun _ => (1 : ℝ)) y := by simp [hx, hy]
    calc
      (gagliardoDifference s v (x, y)) ^ 2 ≤ A := hbase
      _ ≤ (K.indicator (fun _ => (1 : ℝ)) x +
          K.indicator (fun _ => (1 : ℝ)) y) * A := by nlinarith
  have hvx : v x = 0 := Function.notMem_support.mp (fun h => hx (hsupp h))
  have hvy : v y = 0 := Function.notMem_support.mp (fun h => hy (hsupp h))
  simp [gagliardoDifference, hvx, hvy, hx, hy]

/-- The compact-support majorant gives an integrable squared difference field. -/
theorem integrable_gagliardoDifference_sq_of_supported_lipschitz
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : Measurable v)
    {L : NNReal} (hL : LipschitzWith L v)
    {M : ℝ} (hM : ∀ x, |v x| ≤ M)
    (K : Set (Space d)) (hK : MeasurableSet K)
    (hKfinite : (volume : Measure (Space d)) K ≠ ⊤)
    (hsupp : Function.support v ⊆ K) :
    Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume := by
  let I : Space d → ℝ := K.indicator (fun _ => 1)
  let C : ℝ := (L : ℝ) ^ 2 + (2 * M) ^ 2
  let R : Space d → ℝ := compactEnergyRadialMajorant s
  have hleft : Integrable (fun z : Space d × Space d =>
      I z.1 * R (z.1 - z.2)) volume := by
    convert integrable_compactEnergyRadialMajorant_pair hd hs0 hs1 K hK hKfinite using 1
    funext z
    simp only [I, R]
    rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
      compactEnergyRadialMajorant_neg]
  have hright : Integrable (fun z : Space d × Space d =>
      I z.2 * R (z.1 - z.2)) volume := by
    exact integrable_compactEnergyRadialMajorant_pair_right hd hs0 hs1 K hK hKfinite
  have hsum : Integrable (fun z : Space d × Space d =>
      (I z.1 + I z.2) * (C * R (z.1 - z.2))) volume := by
    convert (hleft.add hright).const_mul C using 1
    funext z
    simp only [Pi.add_apply]
    ring
  apply Integrable.mono' hsum
    ((measurable_gagliardoDifference s hv).pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact gagliardoDifference_sq_le_supported_majorant s v hL hM K hsupp z.1 z.2

/-- A compactly supported Lipschitz function of bounded amplitude has finite Hˢ energy. -/
theorem memHs_of_supported_lipschitz
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : Measurable v) (hvLp : MemLp v 2 volume)
    {L : NNReal} (hL : LipschitzWith L v)
    {M : ℝ} (hM : ∀ x, |v x| ≤ M)
    (K : Set (Space d)) (hK : MeasurableSet K)
    (hKfinite : (volume : Measure (Space d)) K ≠ ⊤)
    (hsupp : Function.support v ⊆ K) : MemHs s v := by
  apply (memHs_iff_memLp_gagliardo s v).2
  refine ⟨hvLp, ?_⟩
  apply (memLp_two_iff_integrable_sq
    (measurable_gagliardoDifference s hv).aestronglyMeasurable).2
  exact integrable_gagliardoDifference_sq_of_supported_lipschitz hd hs0 hs1
    v hv hL hM K hK hKfinite hsupp

/-- The near and far radial integrals give finite Gagliardo energy for smooth compactly supported
functions when `0 < s < 1`. -/
theorem memHs_of_contDiff_compact
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hcomp : HasCompactSupport v) : MemHs s v := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hv (by simp)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuous hv.continuous
  have hmeas : Measurable v := hv.continuous.measurable
  have hLp : MemLp v 2 volume :=
    hcomp.memLp_of_bound hmeas.aestronglyMeasurable M
      (Filter.Eventually.of_forall (by
        intro x
        simpa [Real.norm_eq_abs] using hM x))
  exact memHs_of_supported_lipschitz hd hs0 hs1 v hmeas hLp hL
    (fun x => by simpa [Real.norm_eq_abs] using hM x)
    (tsupport v) (isClosed_tsupport v).measurableSet
    hcomp.measure_lt_top.ne (subset_tsupport v)

namespace HsZero

/-- A smooth compactly supported function whose support lies in the domain gives
an element of the closed zero-exterior space. -/
def ofSmoothCompact (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (v : Space d → ℝ) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hcomp : HasCompactSupport v) (hsupp : Function.support v ⊆ D) :
    HsZero d s D :=
  ofMemHs_support s D hD v
    (memHs_of_contDiff_compact hd hs0 hs1 v hv hcomp) hsupp

theorem ofSmoothCompact_ae (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (v : Space d → ℝ) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hcomp : HasCompactSupport v) (hsupp : Function.support v ⊆ D) :
    (Hs.toL2 s ((ofSmoothCompact hd s hs0 hs1 D hD v hv hcomp hsupp :
      HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume] v :=
  Hs.ofMemHs_ae s v (memHs_of_contDiff_compact hd hs0 hs1 v hv hcomp)

/-- Every measurable domain containing an open ball has a nonzero member of its
zero-exterior Hˢ space. -/
theorem exists_nonzero_of_ball (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (x : Space d) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D) :
    ∃ u : HsZero d s D, u ≠ 0 := by
  obtain ⟨v, hvt, hcomp, hv, -, hvx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Metric.ball_mem_nhds x hr)
  have hsupp : Function.support v ⊆ D :=
    (subset_tsupport v).trans (hvt.trans hball)
  let u : HsZero d s D := ofSmoothCompact hd s hs0 hs1 D hD v hv hcomp hsupp
  refine ⟨u, ?_⟩
  intro hu
  have hL2 : Hs.toL2 s (u : Hs d s) = 0 := by
    have hval : (u : Hs d s) = 0 := congrArg Subtype.val hu
    rw [hval]
    rfl
  have hae : (Hs.toL2 s (u : Hs d s) : Space d → ℝ) =ᵐ[volume] v :=
    ofSmoothCompact_ae hd s hs0 hs1 D hD v hv hcomp hsupp
  have hvae : v =ᵐ[volume] (fun _ : Space d => (0 : ℝ)) := by
    exact hae.symm.trans (by
      rw [hL2]
      exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (Space d)))) )
  have heq : v = fun _ : Space d => (0 : ℝ) :=
    (hv.continuous.ae_eq_iff_eq volume continuous_const).mp hvae
  have := congrFun heq x
  simp [hvx] at this

end HsZero

end MathLeanDirichletHeatKernelBounds.Internal
