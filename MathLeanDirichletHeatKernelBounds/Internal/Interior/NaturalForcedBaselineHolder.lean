/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalForcedCampanatoBaseline
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoConstruction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A continuous parabolic Hölder representative from the actual forced
baseline decay. The zero extension is used only for integration. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem naturalHolder_rect_finite {d : ℕ} (a b R : ℝ) :
    (volume : Measure (SpaceTime d)) (Ioo a b ×ˢ ball (0 : Space d) R) ≠ ∞ := by
  rw [spacetime_volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_ball_lt_top.ne

/-- A globally measurable, globally AE bounded integrand equal to the original
solution on its unit PDE cylinder. No equation is transported to this function. -/
private theorem naturalHolder_measurable_aux {d : ℕ} {s : ℝ} {K : Kernel d}
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ᵐ z ∂volume.restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) :
    ∃ U : SpaceTime d → ℝ, Measurable U ∧
      u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)] U ∧
      (∀ᵐ z ∂volume, |U z| ≤ M) := by
  classical
  let L : Set (SpaceTime d) := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
  have hL : MeasurableSet L := measurableSet_Ioo.prod measurableSet_ball
  have hmu : AEStronglyMeasurable u (volume.restrict L) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono (by
      intro z hz; exact ⟨hz.1, mem_univ _⟩) le_rfl)
  let W := hmu.mk u
  let U := L.indicator W
  have hW : Measurable W := hmu.measurable_mk
  have hU : Measurable U := hW.indicator hL
  have heq : u =ᵐ[volume.restrict L] U := by
    filter_upwards [hmu.ae_eq_mk, ae_restrict_mem hL] with z hz hzL
    simpa only [U, Set.indicator_of_mem hzL] using hz
  have hlocal : ∀ᵐ z ∂volume.restrict L, |U z| ≤ M := by
    filter_upwards [heq, hb] with z hz hzbound
    rwa [← hz]
  have hglobal : ∀ᵐ z ∂volume, |U z| ≤ M := by
    have hc := (ae_restrict_iff' hL).1 hlocal
    filter_upwards [hc] with z hz
    by_cases hzL : z ∈ L
    · exact hz hzL
    · simpa only [U, Set.indicator_of_notMem hzL, abs_zero] using hM
  exact ⟨U, hU, heq, hglobal⟩

private theorem naturalHolder_integrable_bound {d : ℕ}
    (U : SpaceTime d → ℝ) (hU : Measurable U) (M : ℝ)
    (hb : ∀ᵐ z ∂volume, |U z| ≤ M) (E : Set (SpaceTime d))
    (hE : (volume : Measure (SpaceTime d)) E ≠ ∞) :
    IntegrableOn U E volume ∧
      (∫ z in E, |U z|) ≤ (volume : Measure (SpaceTime d)).real E * M := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hE.lt_top⟩
  have hm : AEStronglyMeasurable U (volume.restrict E) :=
    hU.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hbE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E, |U z| ≤ M :=
    ae_mono Measure.restrict_le_self hb
  have hi : IntegrableOn U E volume :=
    (MemLp.of_bound (p := 1) hm M (by
      simpa only [Real.norm_eq_abs] using hbE)).integrable le_rfl
  refine ⟨hi, ?_⟩
  have h := integral_mono_ae hi.abs (integrable_const M) hbE
  simpa only [integral_const, smul_eq_mul, Measure.restrict_apply_univ,
    measureReal_def] using h

/-- The exact ordinary L² error controls the ordinary L¹ error. -/
private theorem naturalHolder_l1_l2 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ) (hg : MemLp g 2 μ) :
    (∫ z, |g z| ∂μ) ≤ Real.sqrt (μ.real univ) *
      Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (f := g) (g := fun _ => (1 : ℝ))
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num [Real.holderConjugate_iff])
    (by simpa using hg) (by simpa using (memLp_const (p := 2) (1 : ℝ)))
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, sq_abs,
    Real.one_rpow, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow, one_mul, mul_comm] using h

private theorem naturalHolder_cylinder_inside {d : ℕ} {s R r : ℝ}
    (hs : 0 < s) (hRsmall : R ≤ 1 / 8)
    (hRtime : R ^ (2 * s) ≤ 1 / 4) {z : SpaceTime d}
    (hz : z ∈ Ioo (-(1 / 2 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4))
    (hr : 0 < r) (hrR : r ≤ R) :
    centeredCylinder s univ z.1 z.2 r ⊆
      Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1 := by
  have hp : r ^ (2 * s) ≤ 1 / 4 :=
    (Real.rpow_le_rpow hr.le hrR (by positivity)).trans hRtime
  intro w hw
  constructor
  · have ht : z.1 - r ^ (2 * s) < w.1 ∧ w.1 < z.1 := hw.1
    exact ⟨by linarith only [hz.1.1, ht.1, hp], ht.2.trans hz.1.2⟩
  · have hx : dist w.2 z.2 < r := hw.2.2
    have hz0 : dist z.2 0 < 1 / 4 := hz.2
    change dist w.2 0 < 1
    calc
      dist w.2 0 ≤ dist w.2 z.2 + dist z.2 0 := dist_triangle _ _ _
      _ < r + 1 / 4 := add_lt_add hx hz0
      _ < 1 := by linarith only [hrR, hRsmall]

private theorem naturalHolder_l1_decay {d : ℕ} (hd : 0 < d)
    (s β C B r : ℝ) (hC : 0 < C) (hB : 0 ≤ B) (hr : 0 < r)
    (z : SpaceTime d) (u U : SpaceTime d → ℝ)
    (heq : u =ᵐ[volume.restrict (centeredCylinder s univ z.1 z.2 r)] U)
    (hu : MemLp u 2 (volume.restrict (centeredCylinder s univ z.1 z.2 r)))
    (hosc : (∫ w in centeredCylinder s univ z.1 z.2 r,
      (u w - cylinderAverage s univ z.1 z.2 r u) ^ 2) ≤
        C * B ^ 2 * r ^ ((d : ℝ) + 2 * s + 2 * β)) :
    (∫ w in centeredCylinder s univ z.1 z.2 r,
      |U w - cylinderAverage s univ z.1 z.2 r U|) ≤
      Real.sqrt (C * (volume : Measure (Space d)).real (ball 0 1)) * B *
        r ^ ((d : ℝ) + 2 * s + β) := by
  let E := centeredCylinder s univ z.1 z.2 r
  let μ : Measure (SpaceTime d) := volume.restrict E
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  have hE : (volume : Measure (SpaceTime d)) E ≠ ∞ :=
    centeredCylinder_volume_ne_top hd s z.1 r z.2 hr univ
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hE.lt_top⟩
  have hLpU : MemLp U 2 μ := MemLp.ae_eq heq hu
  have hmean : cylinderAverage s univ z.1 z.2 r u =
      cylinderAverage s univ z.1 z.2 r U := average_congr heq
  have hLp : MemLp (fun w => U w - cylinderAverage s univ z.1 z.2 r U) 2 μ :=
    hLpU.sub (memLp_const _)
  have hsq : (∫ w, (U w - cylinderAverage s univ z.1 z.2 r U) ^ 2 ∂μ) ≤
      C * B ^ 2 * r ^ ((d : ℝ) + 2 * s + 2 * β) := by
    have he : (∫ w, (U w - cylinderAverage s univ z.1 z.2 r U) ^ 2 ∂μ) =
        ∫ w in E, (u w - cylinderAverage s univ z.1 z.2 r u) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [heq] with w hw
      rw [hw, hmean]
    exact he.trans_le hosc
  have hvol : μ.real univ = V * r ^ ((d : ℝ) + 2 * s) := by
    dsimp [μ, V]
    rw [measureReal_def, Measure.restrict_apply_univ,
      centeredCylinder_volume hd z.1 z.2 r s hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr _).le]
    exact mul_comm _ _
  have hV : 0 ≤ V := measureReal_nonneg
  have hp := naturalHolder_l1_l2 μ _ hLp
  have hpow : r ^ ((d : ℝ) + 2 * s) *
      r ^ ((d : ℝ) + 2 * s + 2 * β) =
      (r ^ ((d : ℝ) + 2 * s + β)) ^ 2 := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  calc
    _ ≤ Real.sqrt (μ.real univ) *
        Real.sqrt (∫ w, (U w - cylinderAverage s univ z.1 z.2 r U) ^ 2 ∂μ) := hp
    _ ≤ Real.sqrt (V * r ^ ((d : ℝ) + 2 * s)) *
        Real.sqrt (C * B ^ 2 * r ^ ((d : ℝ) + 2 * s + 2 * β)) := by
      rw [hvol]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((C * V) * (B * r ^ ((d : ℝ) + 2 * s + β)) ^ 2) := by
      rw [← Real.sqrt_mul (mul_nonneg hV (Real.rpow_nonneg hr.le _))]
      congr 1
      calc
        _ = (C * V) * B ^ 2 *
            (r ^ ((d : ℝ) + 2 * s) * r ^ ((d : ℝ) + 2 * s + 2 * β)) := by ring
        _ = _ := by rw [hpow]; ring
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hC.le hV), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg hB (Real.rpow_nonneg hr.le _))]
      ring

/-- Bounded original forced solutions have an actual continuous parabolic
Hölder representative on (-1/4,0) × B_(1/8). Constants precede all PDE data;
the exponent and original B1 source and extended tail are kept literally. -/
theorem publicWeak_natural_forced_baseline_holder_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 < alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    let D := (d : ℝ) + 2 * s
    let rho := 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q
    let m := min alpha rho
    let a := (D + 2 * gamma) / (D + 2 * m + 2 * gamma)
    let beta0 := gamma * (1 - a)
    0 < beta0 ∧ beta0 < gamma ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
          IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
          mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ z ∂volume.restrict
            (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
          tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn
            (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) u v ∧
          parabolicHolderNorm s beta0
            (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) v ≤
              ENNReal.ofReal (C * (M +
                (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal +
                (mixedLpNorm q r (Ioo (-1 : ℝ) 0)
                  (ball (0 : Space d) 1) f).toReal)) := by
  intro D rho m a beta0
  obtain ⟨hbeta, _hbetaM, Cbase, rbase, hCbase, hrbase, hbase⟩ :=
    publicWeak_natural_forced_campanato_baseline_exists hd hs0 hs1 hds
      halpha halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  have hD : 0 < D := by dsimp [D]; positivity
  have hrho : 0 < rho := by dsimp [rho]; linarith only [hgap]
  have hm : 0 < m := lt_min halpha hrho
  have ha : 0 < a := (campanato_scale_exponent_bounds D m gamma hD hm hgamma).1
  have hbetaGamma : beta0 < gamma := by
    dsimp [beta0]
    nlinarith only [mul_pos hgamma ha]
  have hbetaOne : beta0 < 1 := hbetaGamma.trans (lt_min_iff.mp hgammaMax).2
  have hbetaS : beta0 < 2 * s := hbetaGamma.trans (lt_min_iff.mp hgammaMax).1
  let A0 : Set (SpaceTime d) :=
    Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)
  let A : Set (SpaceTime d) :=
    Ioo (-(1 / 2 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  let L : Set (SpaceTime d) := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) (by norm_num)).ne' measure_ball_ne_top
  have hLvol : (volume : Measure (SpaceTime d)).real L = V := by
    dsimp [L, V]
    rw [measureReal_def, spacetime_volume_eq_prod, Measure.prod_prod]
    norm_num [Real.volume_Ioo, measureReal_def]
  let timeRoot : ℝ := (1 / 4 : ℝ) ^ (1 / (2 * s))
  let rbuf : ℝ := min (1 / 8 : ℝ) timeRoot
  have htimeRoot : 0 < timeRoot := Real.rpow_pos_of_pos (by norm_num) _
  have hrbuf : 0 < rbuf := lt_min (by norm_num) htimeRoot
  have hrbuf8 : rbuf ≤ 1 / 8 := min_le_left _ _
  have hrootpow : timeRoot ^ (2 * s) = (1 / 4 : ℝ) := by
    dsimp [timeRoot]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have he : (1 / (2 * s)) * (2 * s) = 1 := by field_simp [hs0.ne']
    rw [he, Real.rpow_one]
  have hrbufTime : rbuf ^ (2 * s) ≤ 1 / 4 := by
    calc
      _ ≤ timeRoot ^ (2 * s) :=
        Real.rpow_le_rpow hrbuf.le (min_le_right _ _) (by positivity)
      _ = _ := hrootpow
  let R := min rbase rbuf
  have hR : 0 < R := lt_min hrbase hrbuf
  have hRbase : R ≤ rbase := min_le_left _ _
  have hRbuf : R ≤ rbuf := min_le_right _ _
  have hR8 : R ≤ 1 / 8 := hRbuf.trans hrbuf8
  have hRtime : R ^ (2 * s) ≤ 1 / 4 :=
    (Real.rpow_le_rpow hR.le hRbuf (by positivity)).trans hrbufTime
  have hA0A : A0 ⊆ A := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2⟩,
      (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)) hz.2⟩
  have hA0L : A0 ⊆ L := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2⟩,
      (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)) hz.2⟩
  let kappa := cylinderEnlargementFactor s
  have hkappa : 0 < kappa := by
    have h := (cylinderEnlargementFactor_bounds hs0).1
    dsimp [kappa]
    linarith only [h]
  let C0 : ℝ := max 1
    ((((1 / (V * (1 / 2 : ℝ) ^ D)) / (1 - (1 / 2 : ℝ) ^ beta0) +
      1 / (V * (1 / 2 : ℝ) ^ D)) / (1 / 2 : ℝ) ^ beta0))
  let C1 : ℝ := 2 * C0 + 2 * kappa ^ (D + beta0) / V
  let eta : ℝ := (R / kappa) ^ beta0
  have hC0 : 0 ≤ C0 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have heta : 0 < eta := Real.rpow_pos_of_pos (div_pos hR hkappa) _
  obtain ⟨CE, hCE, hEmbed⟩ :=
    ParabolicCampanato.quantitative_unique_representative hd s beta0 hs0
      hbeta hbetaOne hbetaS univ MeasurableSet.univ
      (-1) 1 (-(1 / 4)) 0 (1 / 8) (1 / 2) rbuf 0
      hrbuf (by linarith only [hrbufTime]) (by norm_num)
      (by linarith only [hrbuf8]) A0 A L
      (isOpen_Ioo.prod isOpen_ball) (measurableSet_Ioo.prod measurableSet_ball)
      (naturalHolder_rect_finite _ _ _)
      (fun z hz => hz.1.1.le) (fun z hz => hz.1.2.le)
      (fun z hz => (show dist z.2 0 < 1 / 8 from hz.2).le)
      (fun z hz => mem_univ _) hA0A 1 (by norm_num) (by norm_num)
      (by
        intro r hr _ z _
        rw [centeredCylinder_volume hd z.1 z.2 r s hr, one_mul])
      (1 / 2) R V C0 C1 eta (by norm_num) (by norm_num) hR hV hC0 hC1 heta
      (le_max_right _ _) (by exact le_rfl) le_rfl
      (by
        intro z
        exact naturalHolder_cylinder_inside hs0 hR8 hRtime z.property hR le_rfl)
      (by
        intro z w
        constructor
        · exact ⟨lt_max_of_lt_left (by linarith only [z.property.1.1]),
            max_lt z.property.1.2 w.property.1.2⟩
        · exact (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)) z.property.2)
  let F : ℝ := Real.sqrt (Cbase * V)
  have hF : 0 < F := Real.sqrt_pos.2 (mul_pos hCbase hV)
  let C : ℝ := CE * (R ^ (-D) * V + F * R ^ beta0) * (1 + R ^ (-beta0))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨hbeta, hbetaGamma, C, hC, ?_⟩
  intro K hK hHolder u f hu hf M hM hbound huTail
  let B : ℝ := M +
    (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal +
    (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f).toReal
  have hB : 0 ≤ B := add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hMB : M ≤ B := by
    dsimp [B]
    linarith only [ENNReal.toReal_nonneg
      (a := tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u),
      ENNReal.toReal_nonneg
      (a := mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f)]
  obtain ⟨U, hU, heq, hUb⟩ := naturalHolder_measurable_aux hu M hM hbound
  have hRect : IntegrableOn U
      (Ioo (-1 : ℝ) 1 ×ˢ (univ ∩ ball (0 : Space d) (1 / 2))) volume := by
    simpa only [univ_inter] using
      (naturalHolder_integrable_bound U hU M hUb
        (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space d) (1 / 2))
        (naturalHolder_rect_finite _ _ _)).1
  obtain ⟨hUL, hsize⟩ := naturalHolder_integrable_bound U hU M hUb L
    (naturalHolder_rect_finite _ _ _)
  have hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      V * r ^ ((d : ℝ) + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s univ z.val.1 z.val.2 r) := by
    intro z r hr _
    rw [measureReal_def, centeredCylinder_volume hd z.val.1 z.val.2 r s hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr _).le]
    exact le_of_eq (mul_comm _ _)
  have hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s univ z.val.1 z.val.2 r,
        |U w - cylinderAverage s univ z.val.1 z.val.2 r U|) ≤
          (F * B) * r ^ ((d : ℝ) + 2 * s + beta0) := by
    intro z r hr hrR
    obtain ⟨huLp, huOsc⟩ := hbase K hK hHolder z.val.1 z.val.2
      z.property.1 z.property.2 u f hu hf M hM hbound huTail r hr (hrR.trans hRbase)
    have heqR : u =ᵐ[volume.restrict
        (centeredCylinder s univ z.val.1 z.val.2 r)] U :=
      ae_mono (Measure.restrict_mono
        (naturalHolder_cylinder_inside hs0 hR8 hRtime z.property hr hrR) le_rfl) heq
    exact naturalHolder_l1_decay hd s beta0 Cbase B r hCbase hB hr z.val u U
      heqR huLp huOsc
  obtain ⟨v, hv, hnorm, _hunique, _hzero⟩ :=
    hEmbed U hU hRect hUL (F * B) (V * M) (mul_nonneg hF.le hB)
      (mul_nonneg hV.le hM) hlower hosc (by simpa only [hLvol] using hsize)
  refine ⟨v, ⟨hv.1, ?_⟩, hnorm.trans ?_⟩
  · have hUV : u =ᵐ[volume.restrict A0] U :=
      ae_mono (Measure.restrict_mono hA0L le_rfl) heq
    exact hUV.trans hv.2
  · apply ENNReal.ofReal_le_ofReal
    have hN : R ^ (-D) * (V * M) ≤ R ^ (-D) * (V * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMB hV.le)
        (Real.rpow_nonneg hR.le _)
    calc
      CE * (R ^ (-D) * (V * M) + (F * B) * R ^ beta0) *
          (1 + R ^ (-beta0)) ≤
        CE * (R ^ (-D) * (V * B) + (F * B) * R ^ beta0) *
          (1 + R ^ (-beta0)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add hN le_rfl) hCE.le)
              (by positivity)
      _ = C * B := by dsimp [C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
