/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoConstruction
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySpatialHolderSlice
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded spatial Campanato class has an actual Hölder representative.

The construction is analytic. It uses the existing full parabolic Campanato
representative for the stationary function `u (t, x) = f x` with `s = 1/2`,
then selects a good spatial time slice. The input has no continuity or
preselected representative assumption.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open scoped ENNReal Topology

private theorem boundedSpatial_scaled_le
    (B A D η q : ℝ) (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hB : B ≤ A * q) (hD : 2 * A / η ≤ D) :
    2 * B / η ≤ D * q := by
  calc
    2 * B / η = (2 / η) * B := by ring
    _ ≤ (2 / η) * (A * q) :=
      mul_le_mul_of_nonneg_left hB (div_nonneg (by norm_num) hη)
    _ = (2 * A / η) * q := by ring
    _ ≤ D * q := mul_le_mul_of_nonneg_right hD hq

private theorem boundedSpatial_rect_finite {d : ℕ} (a b R : ℝ) :
    (volume : Measure (SpaceTime d))
      (Ioo a b ×ˢ ball (0 : Space d) R) ≠ ∞ := by
  rw [spacetime_volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_ball_lt_top.ne

private theorem boundedSpatial_integrable_bound {X : Type*} [MeasureSpace X]
    (U : X → ℝ) (hU : Measurable U)
    (hb : ∀ᵐ x ∂(volume : Measure X), |U x| ≤ 1)
    (E : Set X) (hE : (volume : Measure X) E ≠ ∞) :
    IntegrableOn U E volume ∧
      (∫ x in E, |U x| ∂volume) ≤ (volume : Measure X).real E := by
  let μ : Measure X := volume.restrict E
  have hμfin : μ univ ≠ ∞ := by
    simpa only [μ, Measure.restrict_apply_univ] using hE
  let : IsFiniteMeasure μ := ⟨hμfin.lt_top⟩
  have hm : AEStronglyMeasurable U μ :=
    hU.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hbE : ∀ᵐ x ∂μ, |U x| ≤ 1 := ae_mono Measure.restrict_le_self hb
  have hi : Integrable U μ :=
    (MemLp.of_bound (p := 1) hm 1 (by
      simpa only [Real.norm_eq_abs] using hbE)).integrable le_rfl
  refine ⟨hi, ?_⟩
  have h := integral_mono_ae hi.abs (integrable_const (1 : ℝ)) hbE
  simpa only [μ, integral_const, smul_eq_mul, Measure.restrict_apply_univ,
    measureReal_def, mul_one] using h

private theorem boundedSpatial_backward_interval (t r : ℝ) :
    backwardInterval (1 / 2 : ℝ) t r = Ioo (t - r) t := by
  have hs : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [backwardInterval, hs, Real.rpow_one]

private theorem boundedSpatial_stationary_average {d : ℕ}
    (t : ℝ) (x : Space d) {r : ℝ} (hr : 0 < r)
    (f g : Space d → ℝ)
    (hfg : ∀ y ∈ ball x r, g y = f y) :
    cylinderAverage (1 / 2 : ℝ) (Set.univ : Set (Space d)) t x r
        (fun z : SpaceTime d => g z.2) =
      ⨍ y in ball x r, f y ∂volume := by
  let I : Set ℝ := Ioo (t - r) t
  let μt : Measure ℝ := volume.restrict I
  let μx : Measure (Space d) := volume.restrict (ball x r)
  have htime : μt.real univ = r := by
    change ((volume.restrict (Ioo (t - r) t)) univ).toReal = r
    rw [Measure.restrict_apply_univ, Real.volume_Ioo,
      show t - (t - r) = r by ring, ENNReal.toReal_ofReal hr.le]
  have hvol := ball_volume_pos_finite x hr
  have hμxpos : 0 < μx.real univ := by
    simpa only [μx, measureReal_def, Measure.restrict_apply_univ] using
      (ENNReal.toReal_pos hvol.1.ne' hvol.2.ne)
  have hprodreal : (μt.prod μx).real univ = μt.real univ * μx.real univ := by
    simpa using (measureReal_prod_prod (μ := μt) (ν := μx) univ univ)
  have hball : ∀ᵐ y ∂μx, y ∈ ball x r := ae_restrict_mem measurableSet_ball
  have hballProd : ∀ᵐ z : ℝ × Space d ∂(μt.prod μx), z.2 ∈ ball x r :=
    Measure.quasiMeasurePreserving_snd.ae hball
  have hfgProd : (fun z : ℝ × Space d => g z.2) =ᵐ[μt.prod μx]
      (fun z => f z.2) := by
    filter_upwards [hballProd] with z hz
    exact hfg z.2 hz
  change (⨍ z in centeredCylinder (1 / 2 : ℝ) (Set.univ : Set (Space d))
        t x r, g z.2 ∂volume) = _
  rw [centeredCylinder, Set.univ_inter, boundedSpatial_backward_interval,
    spacetime_restrict_eq_prod]
  change (⨍ z, g z.2 ∂(μt.prod μx)) = ⨍ y, f y ∂μx
  rw [average_eq (μt.prod μx) (fun z : ℝ × Space d => g z.2),
    average_eq μx f, integral_congr_ae hfgProd, integral_fun_snd]
  simp only [smul_eq_mul]
  rw [hprodreal, htime]
  field_simp [ne_of_gt hr, ne_of_gt hμxpos]

private theorem boundedSpatial_stationary_oscillation {d : ℕ}
    (t : ℝ) (x : Space d) {r : ℝ} (hr : 0 < r)
    (f g : Space d → ℝ)
    (hfg : ∀ y ∈ ball x r, g y = f y) :
    (∫ z in centeredCylinder (1 / 2 : ℝ) (Set.univ : Set (Space d)) t x r,
      |g z.2 - cylinderAverage (1 / 2 : ℝ) (Set.univ : Set (Space d))
        t x r (fun w : SpaceTime d => g w.2)| ∂volume) =
      r * (∫ y in ball x r,
        |f y - (⨍ w in ball x r, f w ∂volume)| ∂volume) := by
  have havg := boundedSpatial_stationary_average t x hr f g hfg
  let I : Set ℝ := Ioo (t - r) t
  let μt : Measure ℝ := volume.restrict I
  let μx : Measure (Space d) := volume.restrict (ball x r)
  have htime : μt.real univ = r := by
    change ((volume.restrict (Ioo (t - r) t)) univ).toReal = r
    rw [Measure.restrict_apply_univ, Real.volume_Ioo,
      show t - (t - r) = r by ring, ENNReal.toReal_ofReal hr.le]
  have hball : ∀ᵐ y ∂μx, y ∈ ball x r := ae_restrict_mem measurableSet_ball
  have hballProd : ∀ᵐ z : ℝ × Space d ∂(μt.prod μx), z.2 ∈ ball x r :=
    Measure.quasiMeasurePreserving_snd.ae hball
  have hoscProd :
      (fun z : ℝ × Space d =>
        |g z.2 - (⨍ y in ball x r, f y ∂volume)|) =ᵐ[μt.prod μx]
      (fun z => |f z.2 - (⨍ y in ball x r, f y ∂volume)|) := by
    filter_upwards [hballProd] with z hz
    rw [hfg z.2 hz]
  rw [havg]
  change (∫ z in centeredCylinder (1 / 2 : ℝ) (Set.univ : Set (Space d))
      t x r, |g z.2 - (⨍ y in ball x r, f y ∂volume)| ∂volume) = _
  rw [centeredCylinder, Set.univ_inter, boundedSpatial_backward_interval,
    spacetime_restrict_eq_prod]
  change (∫ z, |g z.2 - (⨍ y in ball x r, f y ∂volume)| ∂(μt.prod μx)) = _
  rw [integral_congr_ae hoscProd,
    integral_fun_snd (μ := μt) (ν := μx)
      (fun y => |f y - (⨍ w in ball x r, f w ∂volume)|)]
  simp only [smul_eq_mul, htime]
  rfl

private theorem boundedSpatial_cylinder_real_volume {d : ℕ}
    (hd : 0 < d) (t : ℝ) (x : Space d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (SpaceTime d)).real
      (centeredCylinder (1 / 2 : ℝ) (Set.univ : Set (Space d)) t x r) =
        ((volume : Measure (Space d)).real (ball 0 1)) * r ^ ((d : ℝ) + 1) := by
  have hpow : (d : ℝ) + 2 * (1 / 2 : ℝ) = (d : ℝ) + 1 := by ring
  rw [measureReal_def, centeredCylinder_volume hd t x r (1 / 2 : ℝ) hr, hpow]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  exact mul_comm _ _

private theorem boundedSpatial_campanato_geometry {d : ℕ}
    (hd : 0 < d) {r₀ : ℝ} (hr₀le : r₀ ≤ 1 / 4) :
    let s : ℝ := 1 / 2
    let D : Set (Space d) := univ
    let Nset : Set (SpaceTime d) := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space d) 1
    let A₀ : Set (SpaceTime d) :=
      Ioo (-(1 / 4 : ℝ)) (1 / 4 : ℝ) ×ˢ ball (0 : Space d) (1 / 4 : ℝ)
    let A : Set (SpaceTime d) :=
      Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ×ˢ ball (0 : Space d) (1 / 2 : ℝ)
    (-2 : ℝ) + r₀ ^ (2 * s) < -(1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 2 ∧
    (1 / 4 : ℝ) + r₀ < 1 ∧
    (∀ z ∈ A₀, -(1 / 4 : ℝ) ≤ z.1) ∧ (∀ z ∈ A₀, z.1 ≤ 1 / 4) ∧
    (∀ z ∈ A₀, dist z.2 0 ≤ (1 / 4 : ℝ)) ∧ (∀ z ∈ A₀, z.2 ∈ D) ∧
    A₀ ⊆ A ∧ (∀ z w : A₀, (max z.val.1 w.val.1, z.val.2) ∈ A) ∧
    (∀ z : A, centeredCylinder s D z.val.1 z.val.2 r₀ ⊆ Nset) ∧
    (1 : ℝ≥0∞) ≠ 0 ∧ (1 : ℝ≥0∞) ≠ ∞ ∧
    (∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ A₀,
      (1 : ℝ≥0∞) * (ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
        (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r)) := by
  intro s D Nset A₀ A
  have hTlo : (-2 : ℝ) + r₀ ^ (2 * s) < -(1 / 4 : ℝ) := by
    have hsimp : 2 * s = 1 := by dsimp [s]; norm_num
    rw [hsimp, Real.rpow_one]
    linarith
  have hTfuture : (1 / 4 : ℝ) < 2 := by norm_num
  have hspace : (1 / 4 : ℝ) + r₀ < 1 := by linarith
  have hA₀time₁ : ∀ z ∈ A₀, -(1 / 4 : ℝ) ≤ z.1 := by
    intro z hz
    exact le_of_lt hz.1.1
  have hA₀time₂ : ∀ z ∈ A₀, z.1 ≤ 1 / 4 := by
    intro z hz
    exact le_of_lt hz.1.2
  have hA₀space : ∀ z ∈ A₀, dist z.2 0 ≤ (1 / 4 : ℝ) := by
    intro z hz
    exact le_of_lt hz.2
  have hA₀domain : ∀ z ∈ A₀, z.2 ∈ D := by
    intro z hz
    exact Set.mem_univ _
  have hA₀A : A₀ ⊆ A := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    exact ball_subset_ball (by norm_num) hx
  have hcommon : ∀ z w : A₀, (max z.val.1 w.val.1, z.val.2) ∈ A := by
    intro z w
    change (max z.val.1 w.val.1) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ∧
      z.val.2 ∈ ball (0 : Space d) (1 / 2 : ℝ)
    have hz := z.property
    have hw := w.property
    constructor
    · constructor
      · have hleft : -(1 / 2 : ℝ) < z.val.1 := by linarith [hz.1.1]
        exact lt_of_lt_of_le hleft (le_max_left _ _)
      · exact max_lt_iff.mpr ⟨by linarith [hz.1.2], by linarith [hw.1.2]⟩
    · exact ball_subset_ball (by norm_num) hz.2
  have hLgeom : ∀ z : A,
      centeredCylinder s D z.val.1 z.val.2 r₀ ⊆ Nset := by
    intro z q hq
    have hz := z.property
    change q ∈ backwardInterval s z.val.1 r₀ ×ˢ (D ∩ ball z.val.2 r₀) at hq
    rcases hq with ⟨hqt, ⟨_, hqx⟩⟩
    change q ∈ Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space d) 1
    constructor
    · have hq' : q.1 ∈ Ioo (z.val.1 - r₀) z.val.1 := by
        simpa [backwardInterval, s] using hqt
      constructor
      · have hleft : -1 < z.val.1 - r₀ := by linarith [hz.1.1, hr₀le]
        exact lt_trans hleft hq'.1
      · exact lt_trans hq'.2 (by linarith [hz.1.2])
    · have hdist : dist q.2 z.val.2 < r₀ := hqx
      have hcenter : dist z.val.2 0 < 1 / 2 := hz.2
      have hqdist := dist_triangle q.2 z.val.2 (0 : Space d)
      have hbound : dist q.2 0 < r₀ + 1 / 2 := by
        exact lt_of_le_of_lt hqdist (add_lt_add hdist hcenter)
      exact lt_of_lt_of_le hbound (by linarith [hr₀le])
  have hθdensitypos : (1 : ℝ≥0∞) ≠ 0 := by norm_num
  have hθdensityfin : (1 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ A₀,
      (1 : ℝ≥0∞) * (ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
        (volume : Measure (SpaceTime d))
          (centeredCylinder s D z.1 z.2 r) := by
    intro r hr hrr z hz
    have hvol := centeredCylinder_volume hd z.1 z.2 r s hr
    rw [hvol]
    have hexp : (d : ℝ) + 2 * s = (d : ℝ) + 1 := by dsimp [s]; ring
    rw [hexp]
    simp
  exact ⟨hTlo, hTfuture, hspace, hA₀time₁, hA₀time₂, hA₀space, hA₀domain, hA₀A, hcommon,
    hLgeom, hθdensitypos, hθdensityfin, hden⟩

private theorem boundedSpatial_norm_budget {s β r₀ V N C₀ C₁ η M : ℝ}
    {norm : ℝ≥0∞} (d : ℕ)
    (hr₀ : 0 < r₀) (hV : 0 < V) (hNnonneg : 0 ≤ N) (hC₀const : 0 ≤ C₀)
    (hC₁const : 0 ≤ C₁) (hη : 0 < η) (hM : 0 ≤ M)
    (hvnorm : norm ≤ ENNReal.ofReal
      (C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s))) +
      ENNReal.ofReal
        (max (C₁ * M)
          (2 * (C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s))) / η))) :
    let Aconst := C₀ * r₀ ^ β
    let Econst := N / (V * r₀ ^ ((d : ℝ) + 2 * s))
    let Dconst := 1 + Aconst + Econst + C₁ + 2 * (Aconst + Econst) / η
    let C := 2 * Dconst
    norm ≠ ∞ ∧ norm.toReal ≤ C * (1 + M) := by
  intro Aconst Econst Dconst C
  have hright : ENNReal.ofReal
      (C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s))) +
      ENNReal.ofReal
        (max (C₁ * M)
          (2 * (C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s))) / η)) ≠ ∞ := by
    finiteness
  have hvfin : norm ≠ ∞ := by
    apply ne_top_of_le_ne_top _ hvnorm
    exact hright
  let Bcamp : ℝ := C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s))
  have hBcamp : 0 ≤ Bcamp := by
    dsimp [Bcamp]
    positivity
  have hmaxcamp : 0 ≤ max (C₁ * M) (2 * Bcamp / η) := by
    exact le_max_of_le_left (mul_nonneg hC₁const hM)
  have hnormReal : (norm).toReal ≤
      C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s)) +
        max (C₁ * M)
          (2 * (C₀ * M * r₀ ^ β + N / (V * r₀ ^ ((d : ℝ) + 2 * s))) / η) := by
    have h := ENNReal.toReal_mono hright hvnorm
    change (norm).toReal ≤
      (ENNReal.ofReal Bcamp +
        ENNReal.ofReal (max (C₁ * M) (2 * Bcamp / η))).toReal at h
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hBcamp, ENNReal.toReal_ofReal hmaxcamp] at h
    exact h
  have hAconst : 0 ≤ Aconst := by
    dsimp [Aconst]
    positivity
  have hEconst : 0 ≤ Econst := by
    dsimp [Econst]
    positivity
  have hAplusE : Aconst + Econst ≤ Dconst := by
    dsimp [Dconst]
    have hterm : 0 ≤ 2 * (Aconst + Econst) / η := by positivity
    linarith
  have hC₁D : C₁ ≤ Dconst := by
    dsimp [Dconst]
    have hterm : 0 ≤ 2 * (Aconst + Econst) / η := by positivity
    linarith
  have hBcampBound : Bcamp ≤ (Aconst + Econst) * (1 + M) := by
    have hMone : M ≤ 1 + M := by linarith
    have hAM : Aconst * M ≤ Aconst * (1 + M) :=
      mul_le_mul_of_nonneg_left hMone hAconst
    have hEone : Econst ≤ Econst * (1 + M) := by
      nlinarith [mul_nonneg hEconst hM]
    calc
      Bcamp = Aconst * M + Econst := by
        dsimp [Bcamp, Aconst, Econst]
        ring
      _ ≤ Aconst * (1 + M) + Econst * (1 + M) := add_le_add hAM hEone
      _ = (Aconst + Econst) * (1 + M) := by ring
  have hEtaD : 2 * (Aconst + Econst) / η ≤ Dconst := by
    dsimp [Dconst]
    have hnonneg : 0 ≤ 1 + Aconst + Econst + C₁ := by positivity
    linarith
  have hMnonneg' : 0 ≤ 1 + M := by linarith
  have hTerm1 : C₁ * M ≤ Dconst * (1 + M) := by
    calc
      C₁ * M ≤ C₁ * (1 + M) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁const
      _ ≤ Dconst * (1 + M) :=
        mul_le_mul_of_nonneg_right hC₁D hMnonneg'
  have hTerm2 : 2 * Bcamp / η ≤ Dconst * (1 + M) :=
    boundedSpatial_scaled_le Bcamp (Aconst + Econst) Dconst η (1 + M)
      hη.le hMnonneg' hBcampBound hEtaD
  have hmax : max (C₁ * M) (2 * Bcamp / η) ≤ Dconst * (1 + M) :=
    max_le hTerm1 hTerm2
  have hnormFinal : (norm).toReal ≤ C * (1 + M) := by
    calc
      _ ≤ Bcamp + max (C₁ * M) (2 * Bcamp / η) := by simpa [Bcamp] using hnormReal
      _ ≤ (Aconst + Econst) * (1 + M) + Dconst * (1 + M) :=
        add_le_add hBcampBound hmax
      _ ≤ Dconst * (1 + M) + Dconst * (1 + M) :=
        add_le_add (mul_le_mul_of_nonneg_right hAplusE hMnonneg') le_rfl
      _ = C * (1 + M) := by dsimp [C]; ring
  exact ⟨hvfin, hnormFinal⟩

private theorem boundedSpatial_stationary_representative {d : ℕ} {β C M : ℝ}
    (hβ : 0 < β) (f : Space d → ℝ) (v : SpaceTime d → ℝ) :
    let s : ℝ := 1 / 2
    let A₀ : Set (SpaceTime d) :=
      Ioo (-(1 / 4 : ℝ)) (1 / 4 : ℝ) ×ˢ ball (0 : Space d) (1 / 4 : ℝ)
    let B := ball (0 : Space d) 1
    let F := B.indicator f
    let U (z : SpaceTime d) := F z.2
    IsContinuousRepresentativeOn A₀ U v →
    parabolicHolderNorm s β A₀ v ≠ ∞ →
    (parabolicHolderNorm s β A₀ v).toReal ≤ C * (1 + M) →
    ∃ w : {x : Space d // x ∈ ball (0 : Space d) (1 / 4 : ℝ)} → ℝ,
      Continuous w ∧
      (∀ᵐ x : {x : Space d // x ∈ ball (0 : Space d) (1 / 4 : ℝ)}
        ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
      ∀ x y, |w x - w y| ≤ C * (1 + M) * ‖x.val - y.val‖ ^ β := by
  intro s A₀ B F U hvrep hvfin hnormFinal
  have hpoint :=
    parabolicHolder_pointwise_of_finite s β A₀ v hvfin
  let J : Set (SpaceTime d) :=
    Ioc (-(1 / 8 : ℝ)) (1 / 8 : ℝ) ×ˢ ball (0 : Space d) (1 / 4 : ℝ)
  have hJmeas : MeasurableSet J := measurableSet_Ioc.prod measurableSet_ball
  have hJA₀ : J ⊆ A₀ := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
  let vJ : {z : SpaceTime d // z ∈ J} → ℝ := fun z => v z.val
  have hvJ : Continuous vJ := by
    apply hvrep.1.comp_continuous continuous_subtypeVal
    intro z
    exact hJA₀ z.property
  have hvJae : ∀ᵐ z : {z : SpaceTime d // z ∈ J}
      ∂(volume : Measure (SpaceTime d)).comap Subtype.val,
      U z.val = vJ z := by
    have hvrepJ :=
      MathLeanDirichletHeatKernelBounds.Internal.continuousRepresentative_restrict
        hJA₀ hvrep
    have hsub := (ae_restrict_iff_subtype hJmeas).mp hvrepJ.2
    simpa only [vJ] using hsub
  have hsliceBound : ∀ t (ht : t ∈ Ioc (-(1 / 8 : ℝ)) (1 / 8 : ℝ)),
      ∀ x (hx : x ∈ ball (0 : Space d) (1 / 4 : ℝ)),
      ∀ y (hy : y ∈ ball (0 : Space d) (1 / 4 : ℝ)),
        |vJ ⟨(t, x), ht, hx⟩ - vJ ⟨(t, y), ht, hy⟩| ≤
          C * (1 + M) * ‖x - y‖ ^ β := by
    intro t ht x hx y hy
    by_cases hxy : x = y
    · subst y
      simp [Real.zero_rpow hβ.ne']
    have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let z : SpaceTime d := (t, x)
    let w : SpaceTime d := (t, y)
    have hzA : z ∈ A₀ := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
    have hwA : w ∈ A₀ := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩
    have hq := hpoint.2 z hzA w hwA
    have hq' : |v z - v w| / ‖x - y‖ ^ β ≤
        (parabolicHolderNorm s β A₀ v).toReal := by
      simpa [z, w, s, Real.zero_rpow hβ.ne'] using hq
    have hden : 0 < ‖x - y‖ ^ β := Real.rpow_pos_of_pos hdist β
    have hmul := (div_le_iff₀ hden).mp hq'
    have hpow : 0 ≤ ‖x - y‖ ^ β := (Real.rpow_pos_of_pos hdist β).le
    calc
      |vJ ⟨(t, x), ht, hx⟩ - vJ ⟨(t, y), ht, hy⟩| = |v z - v w| := by rfl
      _ ≤ (parabolicHolderNorm s β A₀ v).toReal * ‖x - y‖ ^ β := hmul
      _ ≤ C * (1 + M) * ‖x - y‖ ^ β :=
        mul_le_mul_of_nonneg_right hnormFinal hpow
  obtain ⟨w, hwcont, hwae, hwbound⟩ :=
    exists_stationary_spatial_holder_slice
      (by norm_num : (-(1 / 8 : ℝ)) < 1 / 8) (0 : Space d) f vJ hvJ
      (by
        filter_upwards [hvJae] with z hz
        have hzB : z.val.2 ∈ B := by
          exact ball_subset_ball (by norm_num) z.property.2
        calc
          f z.val.2 = U z.val := by simp [U, F, B, Set.indicator_of_mem hzB]
          _ = vJ z := hz)
      hsliceBound
  refine ⟨w, hwcont, ?_, hwbound⟩
  filter_upwards [hwae] with x hx
  exact hx

/-- A bounded spatial L¹ Campanato class has a continuous Hölder representative.
The constant depends only on dimension, exponent, and the available radius.
The boundedness input is only almost everywhere on the unit ball; the function
is given as a global measurable model so no extension of raw nonintegrable data
outside that ball is assumed. -/
theorem bounded_spatial_campanato_holder_representative
    {d : ℕ} (hd : 0 < d) (β : ℝ) (hβ : 0 < β) (hβone : β < 1)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀le : r₀ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Space d → ℝ), Measurable f →
        IntegrableOn f (ball (0 : Space d) 1) volume →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1),
            |f x| ≤ 1) →
          (∀ x ∈ ball (0 : Space d) (1 / 2 : ℝ), ∀ r : ℝ,
            0 < r → r ≤ r₀ →
            (∫ y in ball x r,
              |f y - (⨍ z in ball x r, f z ∂volume)| ∂volume) ≤
                M * r ^ ((d : ℝ) + β)) →
          ∃ w : {x : Space d // x ∈ ball (0 : Space d) (1 / 4 : ℝ)} → ℝ,
            Continuous w ∧
            (∀ᵐ x : {x : Space d // x ∈ ball (0 : Space d) (1 / 4 : ℝ)}
              ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
            ∀ x y, |w x - w y| ≤ C * (1 + M) * ‖x.val - y.val‖ ^ β := by
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let s : ℝ := 1 / 2
  let θ : ℝ := 1 / 2
  let κ : ℝ := cylinderEnlargementFactor s
  have hκ : 0 < κ := by
    have h := (cylinderEnlargementFactor_bounds (s := s) (by norm_num [s])).1
    linarith
  let C₀ : ℝ :=
    (((1 / (V * θ ^ ((d : ℝ) + 2 * s))) / (1 - θ ^ β) +
      1 / (V * θ ^ ((d : ℝ) + 2 * s))) / θ ^ β)
  let C₁ : ℝ := 2 * C₀ + 2 * κ ^ ((d : ℝ) + 2 * s + β) / V
  let η : ℝ := (r₀ / κ) ^ β
  let Nset : Set (SpaceTime d) :=
    Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space d) 1
  let A₀ : Set (SpaceTime d) :=
    Ioo (-(1 / 4 : ℝ)) (1 / 4 : ℝ) ×ˢ ball (0 : Space d) (1 / 4 : ℝ)
  let A : Set (SpaceTime d) :=
    Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ×ˢ ball (0 : Space d) (1 / 2 : ℝ)
  let D : Set (Space d) := Set.univ
  let N : ℝ := (volume : Measure (SpaceTime d)).real Nset
  let Aconst : ℝ := C₀ * r₀ ^ β
  let Econst : ℝ := N / (V * r₀ ^ ((d : ℝ) + 2 * s))
  let Dconst : ℝ :=
    1 + Aconst + Econst + C₁ + 2 * (Aconst + Econst) / η
  let C : ℝ := 2 * Dconst
  have hθ : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hs : 0 < s := by norm_num [s]
  have hβs : β < 2 * s := by simpa [s] using hβone
  have hθβlt : θ ^ β < 1 :=
    Real.rpow_lt_one (by norm_num [θ]) (by norm_num [θ]) hβ
  have hθβden : 0 < 1 - θ ^ β := sub_pos.mpr hθβlt
  have hC₀pos : 0 < C₀ := by
    dsimp [C₀]
    have hbase : 0 < V * θ ^ ((d : ℝ) + 2 * s) :=
      mul_pos hV (Real.rpow_pos_of_pos hθ _)
    have hpowβ : 0 < θ ^ β := Real.rpow_pos_of_pos hθ β
    positivity
  have hC₀const : 0 ≤ C₀ := hC₀pos.le
  have hC₁const : 0 ≤ C₁ := by
    dsimp [C₁]
    positivity
  have hη : 0 < η := by
    dsimp [η]
    exact Real.rpow_pos_of_pos (div_pos hr₀ hκ) β
  have hC₀rate :
      (((1 / (V * θ ^ ((d : ℝ) + 2 * s))) / (1 - θ ^ β) +
        1 / (V * θ ^ ((d : ℝ) + 2 * s))) / θ ^ β) ≤ C₀ := le_rfl
  have hC₁rate : 2 * C₀ +
      2 * cylinderEnlargementFactor s ^ ((d : ℝ) + 2 * s + β) / V ≤ C₁ := by
    dsimp [C₁, κ]
    exact le_rfl
  have hηcap : η ≤ (r₀ / cylinderEnlargementFactor s) ^ β := by
    dsimp [η, κ]
    exact le_rfl
  have hDconst : 0 < Dconst := by
    dsimp [Dconst]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (by norm_num) hDconst
  have hA₀open : IsOpen A₀ := by
    exact isOpen_Ioo.prod isOpen_ball
  have hA₀meas : MeasurableSet A₀ := by
    exact measurableSet_Ioo.prod measurableSet_ball
  have hA₀fin : (volume : Measure (SpaceTime d)) A₀ ≠ ∞ := by
    simpa [A₀] using boundedSpatial_rect_finite (-(1 / 4 : ℝ)) (1 / 4 : ℝ) (1 / 4 : ℝ)
  have hNnonneg : 0 ≤ N := by
    dsimp [N]
    exact measureReal_nonneg
  have hNsetfinite : (volume : Measure (SpaceTime d)) Nset ≠ ∞ := by
    simpa [Nset] using boundedSpatial_rect_finite (-1 : ℝ) 1 1
  obtain ⟨hTlo, hTfuture, hspace, hA₀time₁, hA₀time₂, hA₀space, hA₀domain, hA₀A, hcommon,
    hLgeom, hθdensitypos, hθdensityfin, hden⟩ := boundedSpatial_campanato_geometry hd hr₀le
  refine ⟨C, hC, ?_⟩
  intro f hf _hfint M hM hbound hosc
  let B : Set (Space d) := ball (0 : Space d) 1
  let F : Space d → ℝ := B.indicator f
  let U : SpaceTime d → ℝ := fun z => F z.2
  have hF : Measurable F := hf.indicator measurableSet_ball
  have hU : Measurable U := hF.comp measurable_snd
  have hboundB : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ B → |f x| ≤ 1 := by
    exact (ae_restrict_iff' measurableSet_ball).1 hbound
  have hFbound : ∀ᵐ x ∂(volume : Measure (Space d)), |F x| ≤ 1 := by
    filter_upwards [hboundB] with x hx
    by_cases hxb : x ∈ B
    · simpa [F, B, Set.indicator_of_mem hxb] using hx hxb
    · simp [F, B, Set.indicator_of_notMem hxb]
  have hUbound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)), |U z| ≤ 1 := by
    rw [spacetime_volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hFbound
  have hLintegrable : IntegrableOn U Nset volume ∧
      (∫ z in Nset, |U z| ∂volume) ≤ N := by
    have h := boundedSpatial_integrable_bound U hU hUbound Nset hNsetfinite
    simpa [N, Nset] using h
  have hRectfinite :
      (volume : Measure (SpaceTime d))
        (Ioo (-2 : ℝ) 2 ×ˢ ball (0 : Space d) 1) ≠ ∞ :=
    boundedSpatial_rect_finite (-2 : ℝ) 2 1
  have hRectintegrable : IntegrableOn U
      (Ioo (-2 : ℝ) 2 ×ˢ ball (0 : Space d) 1) volume :=
    (boundedSpatial_integrable_bound U hU hUbound
      (Ioo (-2 : ℝ) 2 ×ˢ ball (0 : Space d) 1) hRectfinite).1
  have hUrect : IntegrableOn U
      (Ioo (-2 : ℝ) 2 ×ˢ (D ∩ ball (0 : Space d) 1)) volume := by
    simpa [D] using hRectintegrable
  have hlower : ∀ z : A, ∀ r, 0 < r → r ≤ r₀ →
      V * r ^ ((d : ℝ) + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r) := by
    intro z r hr hrr
    have hvol := boundedSpatial_cylinder_real_volume hd z.val.1 z.val.2 hr
    simpa [s, D, V] using hvol.ge
  have hoscCylinder : ∀ z : A, ∀ r, 0 < r → r ≤ r₀ →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |U w - cylinderAverage s D z.val.1 z.val.2 r U| ∂volume) ≤
          M * r ^ ((d : ℝ) + 2 * s + β) := by
    intro z r hr hrr
    have hx : z.val.2 ∈ ball (0 : Space d) (1 / 2 : ℝ) := z.property.2
    have hball : ball z.val.2 r ⊆ ball (0 : Space d) 1 := by
      apply ball_subset_ball'
      have hx0 : dist z.val.2 0 < 1 / 2 := hx
      linarith
    have hfg : ∀ y ∈ ball z.val.2 r, F y = f y := by
      intro y hy
      have hyB : y ∈ B := hball hy
      simp [F, B, Set.indicator_of_mem hyB]
    have hoscEq := boundedSpatial_stationary_oscillation
      z.val.1 z.val.2 hr f F hfg
    have hsp := hosc z.val.2 hx r hr hrr
    rw [show centeredCylinder s D z.val.1 z.val.2 r =
        centeredCylinder (1 / 2 : ℝ) (Set.univ : Set (Space d))
          z.val.1 z.val.2 r by rfl]
    rw [show U = (fun w : SpaceTime d => F w.2) by rfl]
    rw [hoscEq]
    calc
      r * (∫ y in ball z.val.2 r,
          |f y - (⨍ w in ball z.val.2 r, f w ∂volume)| ∂volume) ≤
        r * (M * r ^ ((d : ℝ) + β)) :=
          mul_le_mul_of_nonneg_left hsp hr.le
      _ = M * r ^ ((d : ℝ) + 2 * s + β) := by
        have hsimp : (d : ℝ) + 2 * s + β = 1 + ((d : ℝ) + β) := by
          dsimp [s]
          ring
        rw [hsimp, Real.rpow_add hr 1 ((d : ℝ) + β), Real.rpow_one]
        ring
  have hsize : (∫ z in Nset, |U z| ∂volume) ≤ N := hLintegrable.2
  obtain ⟨v, hvrep, _, hvnorm, _⟩ :=
    ParabolicCampanato.full_campanato_representative
      hd s β hs hβ hβone hβs D MeasurableSet.univ
      (-2 : ℝ) 2 (-(1 / 4 : ℝ)) (1 / 4 : ℝ) (1 / 4 : ℝ) 1
      r₀ (0 : Space d) hr₀ hTlo hTfuture hspace
      A₀ A Nset hA₀open hA₀meas hA₀fin hA₀time₁ hA₀time₂ hA₀space
      hA₀domain hA₀A (1 : ℝ≥0∞) hθdensitypos hθdensityfin hden
      θ r₀ V C₀ C₁ η hθ hθ1 hr₀ hV hC₀const hC₁const hη
      hC₀rate hC₁rate hηcap hLgeom hcommon U hU hUrect hLintegrable.1
      M N hM hNnonneg hlower hoscCylinder hsize
  obtain ⟨hvfin, hnormFinal⟩ :=
    boundedSpatial_norm_budget d hr₀ hV hNnonneg hC₀const hC₁const hη hM hvnorm
  exact boundedSpatial_stationary_representative hβ f v hvrep hvfin hnormFinal

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
