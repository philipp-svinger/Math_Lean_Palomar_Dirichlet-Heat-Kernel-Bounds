/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalHardy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare

/-! Geometry and estimates for replacement near the domain boundary. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates

open MeasureTheory Set Metric
open scoped ENNReal

/-- The forcing coefficient is chosen before the replacement cylinder. On the
actual intersection, Poincaré, physical-distance Hardy, and mixed forcing all
apply to zero-exterior data; no regularity of the intersection is assumed. -/
theorem replacement_domain_estimates {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ ∀ (α : ℝ) (Ω : Set (Space d)),
      IsC1AlphaDomain α Ω → 0 < α → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∃ c : ℝ, 0 < c ∧
      let D := Ω ∩ ball x₀ R
      let I := backwardInterval s t₀ R
      let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
      let H : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
      (∀ (v : Space d → ℝ), MemHs s v →
        v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 →
        (∫ x in ball x₀ R, |v x|) ≤
          (((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
            (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * V)) * V) ^ (1 / 2 : ℝ) *
          R ^ ((d : ℝ) / 2 + s) *
          (fractionalEnergy s univ univ v).toReal ^ (1 / 2 : ℝ)) ∧
      ∀ (f w : SpaceTime d → ℝ), Measurable f → Measurable w →
        mixedLpNorm q r I D f < ∞ → mixedLpNorm ∞ 2 I D w < ∞ →
        eLpNorm w 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) < ∞ →
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
        w =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 →
        (∫ z : SpaceTime d in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) ≤
          (V ^ (1 / 2 : ℝ) / H ^ (1 / 2 : ℝ)) * R ^ ((d : ℝ) / 2 + s) *
            (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal ^
              (1 / 2 : ℝ) ∧
        IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume ∧
        |∫ z in I ×ˢ D, f z * w z| ≤
          ε * ((mixedLpNorm ∞ 2 I D w).toReal ^ 2 +
            (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal) +
          F * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  have hdpos : 0 < d := dimension_pos_of_two_mul_s_lt hs.1 hd
  obtain ⟨F, hF, hforce⟩ := parabolic_forcing_pairing s hs hd q q' r r' hforcing ε hε
  refine ⟨F, hF, ?_⟩
  intro α Ω hΩ hα hΩne t₀ x₀ R hR
  obtain ⟨c, hc, hHardy⟩ :=
    hardy_zeroExterior_ball_intersection_time_l1 hΩ hα hdpos hΩne hs.1 t₀ x₀ R hR
  refine ⟨c, hc, ?_⟩
  dsimp only
  have hD : MeasurableSet (Ω ∩ ball x₀ R) := hΩ.1.measurableSet.inter measurableSet_ball
  constructor
  · intro v hv hz
    exact poincare_zeroExterior_subdomain_l1 hdpos hs.1 _ hD x₀ hR
      inter_subset_right v hv hz
  · intro f w hf hw hfN hwN hL2 hE hz
    refine ⟨hHardy w hw hL2 hE hz, ?_⟩
    have hglobal := mixedLpNorm_univ_eq_of_zero_exterior ∞ 2
      (backwardInterval s t₀ R) (Ω ∩ ball x₀ R) hD w hz
    have hwglobal : mixedLpNorm ∞ 2 (backwardInterval s t₀ R) univ w < ∞ := by
      rwa [hglobal]
    have h := hforce R hR t₀ x₀ (Ω ∩ ball x₀ R) inter_subset_right f w
      hf hw hfN hwglobal hE
    simp only [backwardInterval] at hglobal ⊢
    rwa [hglobal] at h

/-- On a fixed compact physical boundary patch the density and Hardy constants
are chosen before the replacement center, radius, time, and data. The only
scale restriction is the proved chart margin; artificial corners need no atlas. -/
theorem uniform_compact_patch_weighted_estimate
    {d : ℕ} {α s : ℝ} {Ω P : Set (Space d)}
    (hd : 0 < d) (hs : 0 < s) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hΩne : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPfront : P ⊆ frontier Ω) :
    ∃ c R₀ : ℝ, 0 < c ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ R₀ →
      frontier Ω ∩ closedBall x₀ R ⊆ P →
      ExteriorMeasureDensityAllScales (Ω ∩ ball x₀ R) c ∧
      ∀ (u : SpaceTime d → ℝ), Measurable u →
      eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict
        (backwardInterval s t₀ R ×ˢ univ)) < ∞ →
      (∫⁻ t in backwardInterval s t₀ R,
        fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (backwardInterval s t₀ R ×ˢ (Ω ∩ ball x₀ R)ᶜ)] 0 →
      let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
      let H : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
      (∫ z : SpaceTime d in backwardInterval s t₀ R ×ˢ (Ω ∩ ball x₀ R),
        |u z| / boundaryDistance Ω z.2 ^ s) ≤
        (V ^ (1 / 2 : ℝ) / H ^ (1 / 2 : ℝ)) * R ^ ((d : ℝ) / 2 + s) *
          (∫⁻ t in backwardInterval s t₀ R,
            fractionalEnergy s univ univ (fun x => u (t, x))).toReal ^ (1 / 2 : ℝ) := by
  obtain ⟨L, δ, hδ, hphysical⟩ :=
    IsC1AlphaDomain.compact_uniform_two_sided_frontier_volume_lower hΩ hα hP hPfront hd
  let c₀ : ℝ := 1 / (32 * (2 + (L : ℝ)))
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hsmall : c₀ ≤ 1 / 4 := by
    dsimp [c₀]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (2 + (L : ℝ)))
      (by norm_num : (0 : ℝ) < 4)).2
    nlinarith [L.coe_nonneg]
  let c : ℝ := min (c₀ / 4) (1 / 8)
  refine ⟨c, δ, lt_min (by positivity) (by norm_num), hδ, ?_⟩
  intro t₀ x₀ R hR hRδ hcover
  have hlocal : ExteriorMeasureDensity (Ω ∩ ball x₀ R) c₀ δ := by
    apply intersection_exteriorMeasureDensity hd x₀ R hR c₀ δ hc₀ hsmall hδ
    intro w hw r hr hrδ
    have h := (hphysical w (hcover hw) r hr hrδ).2
    have heq : r / (32 * (2 + (L : ℝ))) = c₀ * r := by dsimp [c₀]; ring
    rw [ball_volume_eq_radius_pow hd 0 (mul_pos hc₀ hr), ← heq]
    exact h
  have hcancel : c₀ * R / (4 * R) = c₀ / 4 := by field_simp [hR.ne']
  have hden : ExteriorMeasureDensityAllScales (Ω ∩ ball x₀ R) c := by
    simpa only [min_eq_right hRδ, hcancel] using
      ExteriorMeasureDensity.allScales_of_subset_ball hd x₀ R hR inter_subset_right hlocal
  refine ⟨hden, ?_⟩
  intro u hu hL2 hE hzero
  let I := backwardInterval s t₀ R
  let D := Ω ∩ ball x₀ R
  have hDopen : IsOpen D := hΩ.1.inter isOpen_ball
  have hDne : Dᶜ.Nonempty :=
    boundedDomain_compl_nonempty hd (isBounded_ball.subset inter_subset_right)
  have hI : MeasurableSet I := measurableSet_Ioo
  have hIvol : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
    dsimp [I, backwardInterval]
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hball : (volume : Measure (Space d)) D ≤
      (volume : Measure (Space d)) (ball x₀ R) :=
    measure_mono inter_subset_right
  have hprod : (volume : Measure (SpaceTime d)) (I ×ˢ D) =
      (volume : Measure ℝ) I * (volume : Measure (Space d)) D := by
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
  have hμfin : (volume : Measure (SpaceTime d)) (I ×ˢ D) < ⊤ := by
    rw [hprod]
    apply ENNReal.mul_lt_top
    · rw [hIvol]
      exact ENNReal.ofReal_lt_top
    · exact lt_of_le_of_lt hball measure_ball_lt_top
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (pow_pos hden.1 _)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (unit_ball_volume_real_pos hd)
  have hIreal : (volume : Measure ℝ).real I = R ^ (2 * s) := by
    rw [Measure.real_def, hIvol,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hDreal : (volume : Measure (Space d)).real D ≤ R ^ d * V := by
    exact (ENNReal.toReal_mono measure_ball_lt_top.ne hball).trans_eq
      (ball_volume_real_eq_radius_pow hd x₀ hR)
  have hμreal : (volume : Measure (SpaceTime d)).real (I ×ˢ D) ≤
      R ^ (2 * s) * R ^ d * V := by
    rw [Measure.real_def, hprod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, hIreal]
    exact (mul_le_mul_of_nonneg_left hDreal
      (Real.rpow_nonneg hR.le _)).trans_eq (by ring)
  have hbase := hardy_zeroExterior_time_l1 hd hs hDopen hDne hΩne
    inter_subset_left hden I hI u hu hL2 hE hzero hμfin
  have hE0 : 0 ≤ (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal :=
    ENNReal.toReal_nonneg
  have hvolsqrt : ((volume : Measure (SpaceTime d)).real (I ×ˢ D)) ^
      (1 / 2 : ℝ) ≤ (R ^ (2 * s) * R ^ d * V) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hμreal (by norm_num)
  have hscale : (R ^ (2 * s) * R ^ d * V) ^ (1 / 2 : ℝ) =
      R ^ ((d : ℝ) / 2 + s) * V ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hR.le _)
      (pow_nonneg hR.le _)) (le_of_lt (unit_ball_volume_real_pos hd))]
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR,
      ← Real.rpow_mul hR.le]
    congr 1
    ring_nf
  have hquot : ((∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal / K) ^
      (1 / 2 : ℝ) *
      (R ^ ((d : ℝ) / 2 + s) * V ^ (1 / 2 : ℝ)) =
      (V ^ (1 / 2 : ℝ) / K ^ (1 / 2 : ℝ)) *
        R ^ ((d : ℝ) / 2 + s) *
        (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal ^
            (1 / 2 : ℝ) := by
    rw [Real.div_rpow hE0 hK.le]
    ring
  dsimp only [V, K] at hquot ⊢
  have hfirst := hbase.trans (mul_le_mul_of_nonneg_left hvolsqrt
    (Real.rpow_nonneg (div_nonneg hE0 hK.le) _))
  rw [hscale, hquot] at hfirst
  simpa only [I, D] using hfirst


end MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates
