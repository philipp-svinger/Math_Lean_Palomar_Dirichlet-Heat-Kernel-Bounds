/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: DirichletHeatKernelBounds.tex 1122–1179 (actual frozen correction).
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalFrozenCorrectionHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicHolderL2Smallness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform approximation by a frozen-kernel solution on a strictly interior cylinder, with an
energy bound for the correction and continuous representatives of both terms. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped Topology ENNReal

/-- Tonelli is applied to a measurable extension of the actual continuous
representative. The original all-time section budget is used only on the
open time interval. The terminal singleton is removed by measure equality. -/
private theorem approximation_actual_moment
    {d : ℕ} (s t₀ R L b E : ℝ) (x₀ : Space d)
    (_hR : 0 < R) (hL : 0 ≤ L) (hLR : L ≤ R ^ (2 * s))
    (hbR : b ≤ R) (hE : 0 ≤ E)
    (w g : SpaceTime d → ℝ) (hg : Measurable g)
    (hAE : w =ᵐ[volume.restrict (Ioc (t₀ - L) t₀ ×ˢ ball x₀ b)] g)
    (hbudget : (⨆ t : ℝ, ⨆ (_ht : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) ≤
        ENNReal.ofReal E) :
    (∫⁻ z in Ioc (t₀ - L) t₀ ×ˢ ball x₀ b,
      ENNReal.ofReal ((g z) ^ 2)) ≤ ENNReal.ofReal (R ^ (2 * s) * E) := by
  let eta : Measure ℝ := volume.restrict (Ioo (t₀ - L) t₀)
  let nu : Measure (Space d) := volume.restrict (ball x₀ b)
  have hmeasure : volume.restrict (Ioc (t₀ - L) t₀ ×ˢ ball x₀ b) =
      eta.prod nu := by
    rw [← spacetime_volume_restrict_Ioo_eq_Ioc, spacetime_restrict_eq_prod]
  have hAE' : w =ᵐ[eta.prod nu] g := by rwa [← hmeasure]
  have hslices := Measure.ae_ae_of_ae_prod hAE'
  have hslice : ∀ᵐ t ∂eta,
      (∫⁻ x, ENNReal.ofReal (g (t, x) ^ 2) ∂nu) ≤ ENNReal.ofReal E := by
    filter_upwards [hslices, ae_restrict_mem measurableSet_Ioo] with t ht htJ
    have htI : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀ :=
      ⟨by linarith only [htJ.1, hLR], htJ.2⟩
    have hnorm : eLpNorm (fun x => g (t, x)) 2 nu ≤
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) := by
      rw [(eLpNorm_congr_ae ht).symm]
      exact eLpNorm_mono_measure _
        (Measure.restrict_mono_set _ (ball_subset_ball hbR))
    have hsup :
        (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2 ≤
          ENNReal.ofReal E := by
      apply le_trans _ hbudget
      apply le_iSup_of_le t
      apply le_iSup_of_le htI
      exact le_rfl
    have hmoment := eLpNorm_real_rpow_eq_lintegral nu 2 (by norm_num)
      (fun x => g (t, x)) (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmoment' :
        eLpNorm (fun x => g (t, x)) 2 nu ^ (2 : ℕ) =
          ∫⁻ x, ENNReal.ofReal (g (t, x) ^ 2) ∂nu := by
      simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_two, Real.rpow_two, sq_abs]
        using hmoment
    rw [← hmoment']
    exact (pow_le_pow_left' hnorm 2).trans hsup
  have hmass : eta univ = ENNReal.ofReal L := by
    rw [show eta = volume.restrict (Ioo (t₀ - L) t₀) by rfl,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  calc
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (g (t, x) ^ 2) ∂nu ∂eta := by
      rw [hmeasure]
      exact lintegral_prod _ (hg.pow_const 2).ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ _t, ENNReal.ofReal E ∂eta := lintegral_mono_ae hslice
    _ = ENNReal.ofReal (L * E) := by
      rw [lintegral_const, hmass, mul_comm,
        ← ENNReal.ofReal_mul hL]
    _ ≤ ENNReal.ofReal (R ^ (2 * s) * E) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLR hE)

private theorem approximation_affine_preimage
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s A B : ℝ) (hR : 0 < R) :
    spacetimeAffine t₀ x₀ R s hR (LinearIsometryEquiv.refl ℝ (Space d)) ⁻¹'
      (Ioc (t₀ - A * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R * B)) =
        Ioc (-A) 0 ×ˢ ball (0 : Space d) B := by
  have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hspace := spatialAffine_preimage_ball x₀ R hR
    (LinearIsometryEquiv.refl ℝ (Space d)) (0 : Space d) B
  have hspace' : spatialAffine x₀ R hR
      (LinearIsometryEquiv.refl ℝ (Space d)) ⁻¹' ball x₀ (R * B) =
        ball (0 : Space d) B := by simpa only [spatialAffine_apply, map_zero,
          smul_zero, add_zero] using hspace
  ext z
  change ((t₀ - A * R ^ (2 * s) < t₀ + R ^ (2 * s) * z.1 ∧
      t₀ + R ^ (2 * s) * z.1 ≤ t₀) ∧
      spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d)) z.2 ∈
        ball x₀ (R * B)) ↔ _
  rw [show spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d)) z.2 ∈
      ball x₀ (R * B) ↔ z.2 ∈ ball (0 : Space d) B from
        Set.ext_iff.mp hspace' z.2]
  have ht : (t₀ - A * R ^ (2 * s) < t₀ + R ^ (2 * s) * z.1 ∧
      t₀ + R ^ (2 * s) * z.1 ≤ t₀) ↔ (-A < z.1 ∧ z.1 ≤ 0) := by
    have hl : (t₀ - A * R ^ (2 * s) < t₀ + R ^ (2 * s) * z.1) ↔ -A < z.1 := by
      rw [show t₀ - A * R ^ (2 * s) = t₀ + R ^ (2 * s) * (-A) by ring,
        add_lt_add_iff_left, mul_lt_mul_iff_right₀ hp]
    have hr : (t₀ + R ^ (2 * s) * z.1 ≤ t₀) ↔ z.1 ≤ 0 := by
      calc
        _ ↔ R ^ (2 * s) * z.1 ≤ R ^ (2 * s) * 0 := by
          constructor <;> intro hh <;> linarith only [hh]
        _ ↔ z.1 ≤ 0 := mul_le_mul_iff_right₀ hp
    exact and_congr hl hr
  exact and_congr ht Iff.rfl

/-- The scaling uses the actual subtype map and the exact Jacobian. A global
extension below is only an integration device, never a PDE with indicators. -/
private theorem approximation_normalized_moment
    {d : ℕ} (s t₀ R A B E : ℝ) (x₀ : Space d) (hR : 0 < R)
    (D : Set (SpaceTime d)) (hD : MeasurableSet D)
    (hDform : D = Ioc (t₀ - A * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R * B))
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hE : 0 ≤ E)
    (w : SpaceTime d → ℝ) (wRep : D → ℝ) (hwCont : Continuous wRep)
    (hwAE : ∀ᵐ z : D ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : D → SpaceTime d), w z.val = wRep z)
    (hbudget : (⨆ t : ℝ, ⨆ (_ht : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) ≤
        ENNReal.ofReal E) :
    let P := spacetimeAffine t₀ x₀ R s hR (LinearIsometryEquiv.refl ℝ (Space d))
    let Q := Ioc (-A) 0 ×ˢ ball (0 : Space d) B
    ∃ F : Q → D,
      (∀ z, (F z).val = P z.val) ∧ Continuous F ∧
      eLpNorm (fun z => wRep (F z)) (ENNReal.ofReal 2)
        ((volume : Measure (SpaceTime d)).comap (Subtype.val : Q → SpaceTime d)) ^
          (2 : ℝ) ≤
        ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹ * (R ^ (2 * s) * E)) := by
  classical
  intro P Q
  have hpre : P ⁻¹' D = Q := by
    rw [hDform]
    exact approximation_affine_preimage t₀ x₀ R s A B hR
  let F : Q → D := fun z => ⟨P z.val, by
    have hz : z.val ∈ P ⁻¹' D := by rw [hpre]; exact z.property
    exact hz⟩
  have hF : Continuous F := (P.continuous.comp continuous_subtypeVal).subtype_mk _
  obtain ⟨g, hg, hgRep⟩ :=
    (MeasurableEmbedding.subtypeVal hD).exists_measurable_extend
      hwCont.measurable (fun _ => inferInstance)
  have hgRep' : ∀ z : D, g z.val = wRep z := congrFun hgRep
  have hwg : w =ᵐ[volume.restrict D] g := by
    apply (ae_restrict_iff_subtype hD).mpr
    filter_upwards [hwAE] with z hz
    exact hz.trans (hgRep' z).symm
  have hmomentPhysical : (∫⁻ z in D, ENNReal.ofReal (g z ^ 2)) ≤
      ENNReal.ofReal (R ^ (2 * s) * E) := by
    have h := approximation_actual_moment s t₀ R (A * R ^ (2 * s)) (R * B) E x₀
      hR (mul_nonneg hA (Real.rpow_nonneg hR.le _))
      (mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) hA1)
      (mul_le_of_le_one_right hR.le hB1) hE w g hg
      (by rwa [← hDform]) hbudget
    simpa only [hDform] using h
  have hQmeas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_ball
  have hmoment := eLpNorm_real_rpow_eq_lintegral
    ((volume : Measure (SpaceTime d)).comap (Subtype.val : Q → SpaceTime d))
    2 (by norm_num) (fun z => wRep (F z)) (hwCont.comp hF).aestronglyMeasurable
  have htransport :
      (∫⁻ z : Q, ENNReal.ofReal (|wRep (F z)| ^ (2 : ℝ)) ∂
        (volume : Measure (SpaceTime d)).comap (Subtype.val : Q → SpaceTime d)) =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) *
        ∫⁻ z in D, ENNReal.ofReal (g z ^ 2) := by
    calc
      _ = ∫⁻ z : Q, ENNReal.ofReal (g (P z.val) ^ 2) ∂
          (volume : Measure (SpaceTime d)).comap (Subtype.val : Q → SpaceTime d) := by
        apply lintegral_congr
        intro z
        rw [← hgRep' (F z)]
        simp only [F, Real.rpow_two, sq_abs]
      _ = ∫⁻ z in Q, ENNReal.ofReal (g (P z) ^ 2) :=
        lintegral_subtype_comap (μ := (volume : Measure (SpaceTime d))) hQmeas
          (fun z => ENNReal.ofReal (g (P z) ^ 2))
      _ = _ := by
        rw [← hpre]
        exact spacetimeAffine_lintegral_restrict t₀ x₀ R s hR
          (LinearIsometryEquiv.refl ℝ (Space d)) D hD
          (fun z => ENNReal.ofReal (g z ^ 2)) (hg.pow_const 2).ennreal_ofReal
  refine ⟨F, fun _ => rfl, hF, ?_⟩
  rw [hmoment, htransport]
  calc
    _ ≤ ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) *
        ENNReal.ofReal (R ^ (2 * s) * E) :=
      mul_le_mul_of_nonneg_left hmomentPhysical bot_le
    _ = _ := (ENNReal.ofReal_mul (inv_nonneg.mpr
      (Real.rpow_nonneg hR.le _))).symm

/-- The smallness threshold is chosen before the amplitude. In the zero
amplitude case the actual zero norm and this same smallness theorem force
every inner point to vanish. -/
private theorem approximation_scaled_smallness
    {d : ℕ} (hd : 0 < d) (s beta C A B epsilon : ℝ)
    (hs : 0 < s) (hbeta : 0 < beta) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (S : ℝ), 0 ≤ S →
      ∀ (W : (Ioc (-A) 0 ×ˢ ball (0 : Space d) B) → ℝ),
        Continuous W →
        (∀ z p, |W z - W p| ≤ C * S *
          (‖z.val.2 - p.val.2‖ ^ beta +
            |z.val.1 - p.val.1| ^ (beta / (2 * s)))) →
        eLpNorm W (ENNReal.ofReal 2)
          ((volume : Measure (SpaceTime d)).comap
            (Subtype.val : (Ioc (-A) 0 ×ˢ ball (0 : Space d) B) → SpaceTime d)) ≤
          ENNReal.ofReal (delta * S) →
        ∀ z, z.val ∈ Ioc (-(A / 2)) 0 ×ˢ ball (0 : Space d) (B / 2) →
          |W z| ≤ epsilon * S := by
  obtain ⟨delta, hdelta, hsmall⟩ := parabolic_holder_l2_smallness hd
    s beta C (A / 2) A (B / 2) B epsilon hs hbeta hC
      (by positivity) hA (by linarith only [hA])
      (by positivity) hB (by linarith only [hB]) hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro S hS W hW hHolder hNorm z hz
  let Q : Set (SpaceTime d) := Ioc (-A) 0 ×ˢ ball (0 : Space d) B
  let mu : Measure Q :=
    (volume : Measure (SpaceTime d)).comap (Subtype.val : Q → SpaceTime d)
  rcases eq_or_lt_of_le hS with hzero | hpos
  · have hSzero : S = 0 := hzero.symm
    have hNormZero : eLpNorm W (ENNReal.ofReal 2) mu = 0 := by
      change eLpNorm W (ENNReal.ofReal 2) mu ≤ ENNReal.ofReal (delta * S) at hNorm
      rw [hSzero, mul_zero, ENNReal.ofReal_zero] at hNorm
      exact le_antisymm hNorm bot_le
    have hHolderZero : ∀ p q : Q, |W p - W q| ≤ C *
        (‖p.val.2 - q.val.2‖ ^ beta +
          |p.val.1 - q.val.1| ^ (beta / (2 * s))) := by
      intro p q
      have hh := hHolder p q
      rw [hSzero, mul_zero, zero_mul] at hh
      exact hh.trans (mul_nonneg hC (add_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
    have hpoint : |W z| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      by_contra hn
      have hp : 0 < |W z| := lt_of_not_ge hn
      obtain ⟨eta, heta, hsmallZero⟩ := parabolic_holder_l2_smallness hd
        s beta C (A / 2) A (B / 2) B (|W z| / 2) hs hbeta hC
          (by positivity) hA (by linarith only [hA])
          (by positivity) hB (by linarith only [hB]) (by positivity)
      have hh := hsmallZero W hW hHolderZero
        (by rw [show eLpNorm W (ENNReal.ofReal 2) mu = 0 from hNormZero]; exact bot_le) z hz
      linarith only [hh, hp]
    rw [hpoint, hSzero, mul_zero]
  · let V : Q → ℝ := fun p => S⁻¹ * W p
    have hV : Continuous V := continuous_const.mul hW
    have hVHolder : ∀ p q : Q, |V p - V q| ≤ C *
        (‖p.val.2 - q.val.2‖ ^ beta +
          |p.val.1 - q.val.1| ^ (beta / (2 * s))) := by
      intro p q
      calc
        _ = S⁻¹ * |W p - W q| := by
          dsimp [V]
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        _ ≤ S⁻¹ * (C * S * (‖p.val.2 - q.val.2‖ ^ beta +
            |p.val.1 - q.val.1| ^ (beta / (2 * s)))) :=
          mul_le_mul_of_nonneg_left (hHolder p q) (inv_nonneg.mpr hS)
        _ = _ := by field_simp [hpos.ne']
    have hVNorm : eLpNorm V (ENNReal.ofReal 2) mu ≤ ENNReal.ofReal delta := by
      calc
        _ = ENNReal.ofReal S⁻¹ * eLpNorm W (ENNReal.ofReal 2) mu := by
          change eLpNorm (S⁻¹ • W) (ENNReal.ofReal 2) mu = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_pos (inv_pos.mpr hpos)]
        _ ≤ ENNReal.ofReal S⁻¹ * ENNReal.ofReal (delta * S) :=
          mul_le_mul_of_nonneg_left hNorm bot_le
        _ = ENNReal.ofReal delta := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hS)]
          congr 1
          field_simp [hpos.ne']
    have hp := hsmall V hV hVHolder hVNorm z hz
    have hp' : |W z| / S ≤ epsilon := by
      simpa only [V, abs_mul, abs_of_pos (inv_pos.mpr hpos), div_eq_mul_inv,
        mul_comm] using hp
    exact (div_le_iff₀ hpos).mp hp'

private theorem approximation_radius
    (C m Rmax delta : ℝ) (hC : 0 < C) (hm : 0 < m)
    (hRmax : 0 < Rmax) (hdelta : 0 < delta) :
    ∃ Re : ℝ, 0 < Re ∧ Re ≤ Rmax ∧ Re ≤ 1 ∧
      ∀ R : ℝ, 0 < R → R ≤ Re → C * R ^ (2 * m) ≤ delta ^ 2 := by
  let b := delta ^ 2 / (C + 1)
  let r := b ^ (2 * m)⁻¹
  have hb : 0 < b := div_pos (sq_pos_of_pos hdelta) (by linarith only [hC])
  have hr : 0 < r := Real.rpow_pos_of_pos hb _
  refine ⟨min Rmax (min 1 r), lt_min hRmax (lt_min (by norm_num) hr),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro R hR hRe
  have hRr : R ≤ r := hRe.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpow : R ^ (2 * m) ≤ b := by
    calc
      _ ≤ r ^ (2 * m) := Real.rpow_le_rpow hR.le hRr (by positivity)
      _ = b := Real.rpow_inv_rpow hb.le (by positivity)
  have hbcap : C * b ≤ delta ^ 2 := by
    dsimp [b]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [hC] : 0 < C + 1)).mpr
    nlinarith only [sq_nonneg delta]
  exact (mul_le_mul_of_nonneg_left hpow hC.le).trans hbcap

private theorem approximation_power_budget
    {d : ℕ} (s alpha rho R C H N : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H) (hN : 0 ≤ N) :
    (R ^ ((d : ℝ) + 2 * s))⁻¹ *
      (R ^ (2 * s) * (C * (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 +
        R ^ ((d : ℝ) + 2 * rho) * N ^ 2))) ≤
      C * R ^ (2 * min alpha rho) * (H + N) ^ 2 := by
  have hcancel (p : ℝ) : (R ^ ((d : ℝ) + 2 * s))⁻¹ *
      (R ^ (2 * s) * R ^ ((d : ℝ) + 2 * p)) = R ^ (2 * p) := by
    rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← Real.rpow_add hR]
    congr 1
    ring
  have hpa : R ^ (2 * alpha) ≤ R ^ (2 * min alpha rho) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hpr : R ^ (2 * rho) ≤ R ^ (2 * min alpha rho) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  calc
    _ = C * (R ^ (2 * alpha) * H ^ 2 + R ^ (2 * rho) * N ^ 2) := by
      rw [mul_add, mul_add]
      calc
        _ = C * ((R ^ ((d : ℝ) + 2 * s))⁻¹ *
            (R ^ (2 * s) * R ^ ((d : ℝ) + 2 * alpha))) * H ^ 2 +
          C * ((R ^ ((d : ℝ) + 2 * s))⁻¹ *
            (R ^ (2 * s) * R ^ ((d : ℝ) + 2 * rho))) * N ^ 2 := by ring
        _ = _ := by rw [hcancel alpha, hcancel rho]; ring
    _ ≤ C * (R ^ (2 * min alpha rho) * H ^ 2 +
        R ^ (2 * min alpha rho) * N ^ 2) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hpa (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hpr (sq_nonneg _))) hC
    _ ≤ C * R ^ (2 * min alpha rho) * (H + N) ^ 2 := by
      have hsq : H ^ 2 + N ^ 2 ≤ (H + N) ^ 2 := by
        nlinarith only [mul_nonneg hH hN]
      calc
        _ = (C * R ^ (2 * min alpha rho)) * (H ^ 2 + N ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq
          (mul_nonneg hC (Real.rpow_nonneg hR.le _))

private theorem approximation_pair_distances {d : ℕ}
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R) (z p : SpaceTime d) :
    let P := spacetimeAffine t₀ x₀ R s hR (LinearIsometryEquiv.refl ℝ (Space d))
    ‖(P z).2 - (P p).2‖ / R = ‖z.2 - p.2‖ ∧
      |(P z).1 - (P p).1| / R ^ (2 * s) = |z.1 - p.1| := by
  constructor
  · change ‖spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d)) z.2 -
      spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d)) p.2‖ / R = _
    rw [← dist_eq_norm, spatialAffine_dist, dist_eq_norm]
    field_simp [hR.ne']
  · have hp := Real.rpow_pos_of_pos hR (2 * s)
    change |(t₀ + R ^ (2 * s) * z.1) - (t₀ + R ^ (2 * s) * p.1)| / R ^ (2 * s) = _
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hp]
    field_simp [hp.ne']

/-- Uniform frozen approximation for the actual original forced PDE.
The epsilon radius precedes the kernel, center, radius and all solution data.
The same higher comparison and full correction energy budget are retained. -/
theorem publicWeak_natural_frozen_uniform_approximation_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 < alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    let dimension := (d : ℝ) + 2 * s
    let forcingrho := 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q
    let m := min alpha forcingrho
    let a := (dimension + 2 * gamma) / (dimension + 2 * m + 2 * gamma)
    let beta0 := gamma * (1 - a)
    0 < beta0 ∧ beta0 < gamma ∧
    ∃ Cerr TAU RHO CH Cu CW Rmax : ℝ,
      0 < Cerr ∧ 0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < CH ∧
      0 < Cu ∧ 0 < CW ∧ CW = Cu + CH ∧ 0 < Rmax ∧ Rmax ≤ 1 / 8 ∧
      (4 * Rmax) ^ (2 * s) ≤ 1 / 2 ∧ Rmax ^ (2 * s) ≤ 1 / 8 ∧
      ∀ epsilon : ℝ, 0 < epsilon →
      ∃ Re : ℝ, 0 < Re ∧ Re ≤ Rmax ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ),
        t₀ ∈ Ioo (-(1 / 8 : ℝ)) 0 → x₀ ∈ ball (0 : Space d) (1 / 16) →
        0 < R → R ≤ Re →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
        mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      let Sunit := tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u
      let H := M + Sunit.toReal
      let N := (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f).toReal
      let beta := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q
      let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t₀ ×ˢ
        ball x₀ ((RHO * (1 / 4 : ℝ)) * (R / 2))
      ∃ uHolder : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn
          (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) u uHolder ∧
        parabolicHolderNorm s beta0
          (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) uHolder ≤
            ENNReal.ofReal (Cu * (H + N)) ∧
      ∃ w : SpaceTime d → ℝ,
        IsWeakSolution s (frozenKernel K t₀ x₀) I (ball x₀ R)
          (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ ball x₀ R → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ ball x₀ R →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict A)) (𝓝[>] (t₀ - R ^ (2 * s))) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        ((⨆ t : ℝ, ⨆ (_ht : t ∈ I),
            (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
            ENNReal.ofReal (Cerr * (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2)) ∧
        ∃ v : {z : SpaceTime d // z ∈ D} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
            u z.val - w z.val = v z) ∧
          (∀ z p : {z : SpaceTime d // z ∈ D},
            |v z - v p| ≤ CH * (H + N) *
              ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
                (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s)))) ∧
          ∃ wRep : {z : SpaceTime d // z ∈ D} → ℝ,
            Continuous wRep ∧
            (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
              (volume : Measure (SpaceTime d)).comap
                (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
              w z.val = wRep z) ∧
            (∀ z, wRep z = uHolder z.val - v z) ∧
            (∀ z p : {z : SpaceTime d // z ∈ D},
              |wRep z - wRep p| ≤ CW * (H + N) *
                ((‖z.val.2 - p.val.2‖ / R) ^ beta0 +
                  (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (beta0 / (2 * s)))) ∧
            ∀ z : {z : SpaceTime d // z ∈ D},
              z.val ∈
                Ioc (t₀ - ((TAU * (1 / 4 : ℝ) ^ (2 * s)) *
                  (R / 2) ^ (2 * s)) / 2) t₀ ×ˢ
                ball x₀ (((RHO * (1 / 4 : ℝ)) * (R / 2)) / 2) →
              |wRep z| ≤ epsilon * (H + N) := by
  intro dimension forcingrho m a beta0
  obtain ⟨hbeta0, hbetaGamma, Cerr, TAU, RHO, CH, Cu, CW, Rmax,
      hCerr, hTAU, hTAU1, hRHO, hRHO1, hCH, hCu, hCW, hCWsum,
      hRmax, hRmaxSmall, hRmaxParent, hRmaxPow, hCorrection⟩ :=
    publicWeak_natural_frozen_correction_holder_exists hd hs0 hs1 hds
      halpha halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  let A : ℝ := TAU * (1 / 8 : ℝ) ^ (2 * s)
  let B : ℝ := RHO / 8
  have hA : 0 < A := mul_pos hTAU (Real.rpow_pos_of_pos (by norm_num) _)
  have hA1 : A ≤ 1 := by
    have hp : (1 / 8 : ℝ) ^ (2 * s) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    exact (mul_le_mul_of_nonneg_left hp hTAU.le).trans
      (by linarith only [hTAU1])
  have hB : 0 < B := div_pos hRHO (by norm_num)
  have hB1 : B ≤ 1 := by dsimp [B]; linarith only [hRHO1]
  have hrho : 0 < forcingrho := by dsimp [forcingrho]; linarith only [hgap]
  have hm : 0 < m := lt_min halpha hrho
  refine ⟨hbeta0, hbetaGamma, Cerr, TAU, RHO, CH, Cu, CW, Rmax,
    hCerr, hTAU, hTAU1, hRHO, hRHO1, hCH, hCu, hCW, hCWsum,
    hRmax, hRmaxSmall, hRmaxParent, hRmaxPow, ?_⟩
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hsmall⟩ := approximation_scaled_smallness hd
    s beta0 CW A B epsilon hs0 hbeta0 hCW.le hA hB hepsilon
  obtain ⟨Re, hRe, hReMax, hRe1, hReSmall⟩ :=
    approximation_radius Cerr m Rmax delta hCerr hm hRmax hdelta
  refine ⟨Re, hRe, hReMax, ?_⟩
  intro K hK hHolder t₀ x₀ R ht₀ hx₀ hR hRRe u f hu hf M hM hbound hTail
    I Sunit H N beta D
  have hRRmax : R ≤ Rmax := hRRe.trans hReMax
  obtain ⟨uHolder, huHolder, huNorm, w, hwWeak, hwZero, hwTrace, hwEnergy,
      hwBudget, v, hvCont, hvAE, hvGamma, wRep, hwCont, hwAE, hwRep, hwHolder⟩ :=
    hCorrection K hK hHolder t₀ x₀ R ht₀ hx₀ hR hRRmax
      u f hu hf M hM hbound hTail
  refine ⟨uHolder, huHolder, huNorm, w, hwWeak, hwZero, hwTrace, hwEnergy,
    hwBudget, v, hvCont, hvAE, hvGamma, wRep, hwCont, hwAE, hwRep, hwHolder, ?_⟩
  have hR1 : R ≤ 1 := hRRe.trans hRe1
  have hH : 0 ≤ H := add_nonneg hM ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hS : 0 ≤ H + N := add_nonneg hH hN
  have hlength : (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s) =
      A * R ^ (2 * s) := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity),
      show (1 / 4 : ℝ) * (R / 2) = 1 / 8 * R by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) hR.le, ← mul_assoc]
  have hradius : (RHO * (1 / 4 : ℝ)) * (R / 2) = R * B := by dsimp [B]; ring
  have hDform : D = Ioc (t₀ - A * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R * B) := by
    dsimp [D]
    rw [hlength, hradius]
  let E : ℝ := Cerr * (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbudget : (⨆ t : ℝ, ⨆ (_ht : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) ≤
        ENNReal.ofReal E := le_self_add.trans hwBudget
  obtain ⟨F, hFval, hFcont, hFmoment⟩ := approximation_normalized_moment
    s t₀ R A B E x₀ hR D (measurableSet_Ioc.prod measurableSet_ball) hDform
      hA.le hA1 hB1 hE w wRep hwCont hwAE hbudget
  let Q : Set (SpaceTime d) := Ioc (-A) 0 ×ˢ ball (0 : Space d) B
  let P := spacetimeAffine t₀ x₀ R s hR (LinearIsometryEquiv.refl ℝ (Space d))
  let W : Q → ℝ := fun z => wRep (F z)
  let mu := (volume : Measure (SpaceTime d)).comap (Subtype.val : Q → SpaceTime d)
  have hWcont : Continuous W := hwCont.comp hFcont
  have hWHolder : ∀ z p : Q, |W z - W p| ≤ CW * (H + N) *
      (‖z.val.2 - p.val.2‖ ^ beta0 +
        |z.val.1 - p.val.1| ^ (beta0 / (2 * s))) := by
    intro z p
    have hh := hwHolder (F z) (F p)
    obtain ⟨hspace, htime⟩ := approximation_pair_distances t₀ x₀ R s hR z.val p.val
    rw [hFval z, hFval p, hspace, htime] at hh
    exact hh
  have hbeta : beta = (d : ℝ) + 2 * forcingrho := by dsimp [beta, forcingrho]; ring
  have hmoment : eLpNorm W (ENNReal.ofReal 2) mu ^ (2 : ℝ) ≤
      ENNReal.ofReal (Cerr * R ^ (2 * m) * (H + N) ^ 2) := by
    apply hFmoment.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp [E]
    rw [hbeta]
    exact approximation_power_budget s alpha forcingrho R Cerr H N
      hR hR1 hCerr.le hH hN
  have hNorm : eLpNorm W (ENNReal.ofReal 2) mu ≤ ENNReal.ofReal (delta * (H + N)) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hdelta.le hS) (by norm_num),
      Real.rpow_two]
    apply hmoment.trans
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right (hReSmall R hR hRRe) (sq_nonneg (H + N))
    nlinarith only [hh]
  have hWsmall := hsmall (H + N) hS W hWcont hWHolder hNorm
  intro z hz
  have hInnerPre := approximation_affine_preimage t₀ x₀ R s (A / 2) (B / 2) hR
  have hzInner : z.val ∈ Ioc (t₀ - (A / 2) * R ^ (2 * s)) t₀ ×ˢ
      ball x₀ (R * (B / 2)) := by
    rw [hlength, hradius] at hz
    rw [show (A / 2) * R ^ (2 * s) = (A * R ^ (2 * s)) / 2 by ring,
      show R * (B / 2) = (R * B) / 2 by ring]
    exact hz
  have hqInner : P.symm z.val ∈ Ioc (-(A / 2)) 0 ×ˢ ball (0 : Space d) (B / 2) := by
    rw [← hInnerPre]
    change P (P.symm z.val) ∈
      Ioc (t₀ - (A / 2) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R * (B / 2))
    rw [P.apply_symm_apply]
    exact hzInner
  have hqOuter : P.symm z.val ∈ Q := by
    refine ⟨⟨?_, hqInner.1.2⟩, ?_⟩
    · linarith only [hqInner.1.1, hA]
    · exact ball_subset_ball (by linarith only [hB]) hqInner.2
  let qz : Q := ⟨P.symm z.val, hqOuter⟩
  have hFq : F qz = z := by
    apply Subtype.ext
    rw [hFval qz]
    exact P.apply_symm_apply z.val
  have hh := hWsmall qz hqInner
  change |wRep (F qz)| ≤ epsilon * (H + N) at hh
  rwa [hFq] at hh

end MathLeanDirichletHeatKernelBounds.Internal.Interior
