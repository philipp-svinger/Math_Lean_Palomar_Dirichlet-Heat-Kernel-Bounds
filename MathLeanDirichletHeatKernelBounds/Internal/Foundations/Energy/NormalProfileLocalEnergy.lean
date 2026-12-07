/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentReferenceProjection
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local fractional energy of a literal normal profile. The ambient ball is
transported by the canonical tangent-normal isometry, bounded by a product
box, and estimated by actual one-dimensional regional fractional energy. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal NNReal InnerProductSpace

private def normalProfile_scalarLine_isometry : ℝ ≃ₗᵢ[ℝ] Space 1 := by
  classical
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  refine { toLinearEquiv := e.symm.toLinearEquiv, norm_map' := ?_ }
  intro t
  have heval : (e.symm t) 0 = t := e.apply_symm_apply t
  have hsingle : e.symm t = PiLp.single 2 (0 : Fin 1) t := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simpa only [PiLp.single_eq_same] using heval
  change ‖e.symm t‖ = ‖t‖
  rw [hsingle, PiLp.norm_single]

private theorem normalProfile_scalarLine_apply (t : ℝ) :
    normalProfile_scalarLine_isometry t = PiLp.single 2 (0 : Fin 1) t := by
  classical
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rw [PiLp.single_eq_same]
  exact (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).apply_symm_apply t

private theorem normalProfile_energyInteraction_self {d : ℕ} (B : Set (Space d)) :
    energyInteraction B B = B ×ˢ B := by
  apply Set.Subset.antisymm
  · intro z hz
    exact hz.1
  · rintro z ⟨hx, hy⟩
    exact ⟨⟨hx, hy⟩, fun hn => hn.1 hx⟩

private theorem normalProfile_tangent_norm_le {d : ℕ}
    (ν : Space d) (hν : ‖ν‖ = 1) (z : TangentPlane ν) (t : ℝ) :
    ‖z‖ ≤ ‖(z : Space d) + t • ν‖ := by
  have hperp : ⟪(z : Space d), ν⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  have hsq : ‖(z : Space d) + t • ν‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [real_inner_smul_right, hperp, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs, Submodule.norm_coe]
  nlinarith only [hsq, sq_nonneg t, norm_nonneg z,
    norm_nonneg ((z : Space d) + t • ν)]

private theorem normalProfile_scalar_energy_coordinates
    (s R : ℝ) (b : Space 1 → ℝ) (hb : Continuous b) :
    let g : ℝ → Space 1 := normalProfile_scalarLine_isometry
    let A : ℝ × ℝ → ℝ≥0∞ := fun q => fractionalEnergyIntegrand s b (g q.1, g q.2)
    let τ : Measure ℝ := volume.restrict (Ioo (-R) R)
    Measurable A ∧
      (∫⁻ q : ℝ × ℝ, A q ∂(τ.prod τ)) =
        fractionalEnergy s (ball (0 : Space 1) R) (ball (0 : Space 1) R) b := by
  let g : ℝ → Space 1 := normalProfile_scalarLine_isometry
  let A : ℝ × ℝ → ℝ≥0∞ := fun q => fractionalEnergyIntegrand s b (g q.1, g q.2)
  let I : Set ℝ := Ioo (-R) R
  let τ : Measure ℝ := volume.restrict I
  have hscalarMP : MeasurePreserving g (volume : Measure ℝ) (volume : Measure (Space 1)) :=
    normalProfile_scalarLine_isometry.measurePreserving
  have hscalarPairMP : MeasurePreserving (fun q : ℝ × ℝ => (g q.1, g q.2))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (Space 1 × Space 1)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, space_pair_volume_eq_prod]
    exact hscalarMP.prod hscalarMP
  have hscalarBall (t : ℝ) : g t ∈ ball (0 : Space 1) R ↔ t ∈ I := by
    change dist (g t) 0 < R ↔ -R < t ∧ t < R
    rw [dist_zero_right, show ‖g t‖ = ‖t‖ from normalProfile_scalarLine_isometry.norm_map t,
      Real.norm_eq_abs]
    exact abs_lt
  have hscalarPairSet : (fun q : ℝ × ℝ => (g q.1, g q.2)) ⁻¹'
      (ball (0 : Space 1) R ×ˢ ball (0 : Space 1) R) = I ×ˢ I := by
    ext q
    exact and_congr (hscalarBall q.1) (hscalarBall q.2)
  have hscalarEnergy : (∫⁻ q in I ×ˢ I, A q ∂(volume : Measure (ℝ × ℝ))) =
      fractionalEnergy s (ball (0 : Space 1) R) (ball (0 : Space 1) R) b := by
    have hB1meas : MeasurableSet (ball (0 : Space 1) R) := measurableSet_ball
    have h := hscalarPairMP.setLIntegral_comp_preimage
      (hB1meas.prod hB1meas) (measurable_fractionalEnergyIntegrand s hb.measurable)
    rw [hscalarPairSet] at h
    change (∫⁻ q in I ×ˢ I, fractionalEnergyIntegrand s b (g q.1, g q.2)) =
      ∫⁻ q in energyInteraction (ball (0 : Space 1) R) (ball (0 : Space 1) R),
        fractionalEnergyIntegrand s b q
    rw [normalProfile_energyInteraction_self]
    exact h
  have hAmeas : Measurable A :=
    (measurable_fractionalEnergyIntegrand s hb.measurable).comp
      ((normalProfile_scalarLine_isometry.continuous.measurable.comp measurable_fst).prodMk
        (normalProfile_scalarLine_isometry.continuous.measurable.comp measurable_snd))
  exact ⟨hAmeas, by
    simpa only [τ, I, Measure.prod_restrict, Measure.volume_eq_prod] using hscalarEnergy⟩

private theorem normalProfile_coord_mem_box {d : ℕ} {ν : Space d} (hν : ‖ν‖ = 1)
    {R : ℝ} {p : TangentPlane ν × ℝ} (hp : tangentNormalMap ν p ∈ ball 0 R) :
    p ∈ ball 0 R ×ˢ Ioo (-R) R := by
  have hpn : ‖tangentNormalMap ν p‖ < R := by
    simpa only [mem_ball, dist_zero_right] using hp
  have ht : ‖p.1‖ ≤ ‖tangentNormalMap ν p‖ := by
    simpa only [tangentNormalMap_apply] using
      normalProfile_tangent_norm_le ν hν p.1 p.2
  have hn : |p.2| ≤ ‖tangentNormalMap ν p‖ := by
    calc
      |p.2| = |inner ℝ (tangentNormalMap ν p) ν| :=
        congrArg abs (tangentNormalMap_inner_normal ν hν p).symm
      _ ≤ ‖tangentNormalMap ν p‖ * ‖ν‖ := abs_real_inner_le_norm (tangentNormalMap ν p) ν
      _ = ‖tangentNormalMap ν p‖ := by rw [hν, mul_one]
  refine ⟨?_, (abs_lt.mp (hn.trans_lt hpn)).1, (abs_lt.mp (hn.trans_lt hpn)).2⟩
  simpa only [mem_ball, dist_zero_right] using ht.trans_lt hpn

/-- A one-dimensional regional fractional-energy profile lifts to finite
regional energy on every bounded ball in every positive dimension. -/
theorem normal_profile_lift_memLocalEnergy
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    (ν : Space d) (hν : ‖ν‖ = 1) (b : Space 1 → ℝ)
    (hb : Continuous b)
    (hlocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space 1) L) (ball (0 : Space 1) L) b) :
    ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R)
        (fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))) := by
  classical
  intro R hR
  let v : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  let B : Set (Space d) := ball 0 R
  let P : Type := TangentPlane ν × ℝ
  let μP : Measure P := (volume : Measure (TangentPlane ν)).prod volume
  let phi : P → Space d := fun p => tangentNormalMap ν p
  let J : P × P → ℝ≥0∞ := fun q =>
    fractionalEnergyIntegrand s v (phi q.1, phi q.2)
  let BT : Set (TangentPlane ν) := ball 0 R
  let I : Set ℝ := Ioo (-R) R
  let H : Set P := BT ×ˢ I
  let η : Measure (TangentPlane ν) := volume.restrict BT
  let τ : Measure ℝ := volume.restrict I
  let g : ℝ → Space 1 := normalProfile_scalarLine_isometry
  let A : ℝ × ℝ → ℝ≥0∞ := fun q =>
    fractionalEnergyIntegrand s b (g q.1, g q.2)
  have hlocalEnergy : fractionalEnergy s (ball (0 : Space 1) R)
      (ball (0 : Space 1) R) b < ∞ := (hlocal R hR).2.2
  obtain ⟨c₀, hc₀pos, _hc₀formula, hprojection⟩ :=
    exists_tangent_reference_projection_constant hd hs0
  have hvcont : Continuous v := by
    have hnormal : Continuous (fun x : Space d => inner ℝ x ν) :=
      continuous_id.inner continuous_const
    have hline : Continuous (fun x : Space d =>
        normalProfile_scalarLine_isometry (inner ℝ x ν)) :=
      normalProfile_scalarLine_isometry.continuous.comp hnormal
    have hc : Continuous (fun x : Space d =>
        b (normalProfile_scalarLine_isometry (inner ℝ x ν))) := hb.comp hline
    simpa only [Function.comp_def, normalProfile_scalarLine_apply] using hc
  have hFmeas : Measurable (fractionalEnergyIntegrand s v) :=
    measurable_fractionalEnergyIntegrand s hvcont.measurable
  have hphicont : Continuous phi := (tangentNormalMap ν).continuous
  have hJmeas : Measurable J :=
    hFmeas.comp ((hphicont.measurable.comp measurable_fst).prodMk
      (hphicont.measurable.comp measurable_snd))
  have hphiMP : MeasurePreserving phi μP (volume : Measure (Space d)) := by
    have h := (tangentNormalIsometry ν hν).measurePreserving.comp
      (WithLp.volume_preserving_toLp (TangentPlane ν) ℝ)
    simpa only [Function.comp_def, tangentNormalIsometry_apply, Measure.volume_eq_prod] using h
  have hpairMP : MeasurePreserving (fun q : P × P => (phi q.1, phi q.2))
      (μP.prod μP) (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact hphiMP.prod hphiMP
  have hBmeas : MeasurableSet B := measurableSet_ball
  have henergyCoords : fractionalEnergy s B B v =
      ∫⁻ q in (fun q : P × P => (phi q.1, phi q.2)) ⁻¹' (B ×ˢ B),
        J q ∂(μP.prod μP) := by
    have h := hpairMP.setLIntegral_comp_preimage (hBmeas.prod hBmeas) hFmeas
    change (∫⁻ q in energyInteraction B B, fractionalEnergyIntegrand s v q) = _
    rw [normalProfile_energyInteraction_self]
    exact h.symm
  have hsetbox : (fun q : P × P => (phi q.1, phi q.2)) ⁻¹' (B ×ˢ B) ⊆ H ×ˢ H := by
    intro q hq
    exact ⟨normalProfile_coord_mem_box hν hq.1, normalProfile_coord_mem_box hν hq.2⟩
  obtain ⟨hAmeas, hAprodEnergy⟩ := normalProfile_scalar_energy_coordinates s R b hb
  have hlineNorm (t u : ℝ) : ‖g t - g u‖ = |t - u| := by
    simpa only [map_sub, Real.norm_eq_abs] using normalProfile_scalarLine_isometry.norm_map (t - u)
  have hAform (t u : ℝ) : A (t, u) =
      ENNReal.ofReal ((b (g t) - b (g u)) ^ 2 / |t - u| ^ (1 + 2 * s)) := by
    simp only [A, fractionalEnergyIntegrand, hlineNorm, Nat.cast_one]
  have hvcoord (p : P) : v (phi p) = b (g p.2) := by
    change b (PiLp.single 2 (0 : Fin 1) (inner ℝ (tangentNormalMap ν p) ν)) = b (g p.2)
    rw [tangentNormalMap_inner_normal ν hν p]
    exact congrArg b (normalProfile_scalarLine_apply p.2).symm
  have hJform (z w : TangentPlane ν) (t u : ℝ) :
      J ((z, t), (w, u)) =
        ENNReal.ofReal ((b (g t) - b (g u)) ^ 2 /
          ‖(z : Space d) - (w : Space d) + (t - u) • ν‖ ^ ((d : ℝ) + 2 * s)) := by
    change ENNReal.ofReal ((v (phi (z, t)) - v (phi (w, u))) ^ 2 /
      ‖phi (z, t) - phi (w, u)‖ ^ ((d : ℝ) + 2 * s)) = _
    rw [hvcoord (z, t), hvcoord (w, u)]
    have hvector : phi (z, t) - phi (w, u) =
        (z : Space d) - (w : Space d) + (t - u) • ν := by
      simp only [phi, tangentNormalMap_apply]
      rw [sub_smul]
      abel
    rw [hvector]
  have hprofileSection (z : TangentPlane ν) (t u : ℝ) :
      (∫⁻ w : TangentPlane ν, J ((z, t), (w, u))) = ENNReal.ofReal c₀ * A (t, u) := by
    by_cases htu : t = u
    · subst u
      simp only [hJform, hAform, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_div, ENNReal.ofReal_zero, lintegral_zero, mul_zero]
    · have hdiff : t - u ≠ 0 := sub_ne_zero.mpr htu
      obtain ⟨_hint, _hintvalue, hkernel, _hfinite⟩ := hprojection ν hν (t - u) hdiff
      let k : TangentPlane ν → ℝ≥0∞ := fun q =>
        ENNReal.ofReal (‖(q : Space d) + (t - u) • ν‖ ^ (-((d : ℝ) + 2 * s)))
      have hfactor (w : TangentPlane ν) : J ((z, t), (w, u)) =
          ENNReal.ofReal ((b (g t) - b (g u)) ^ 2) * k (z - w) := by
        rw [hJform]
        change ENNReal.ofReal ((b (g t) - b (g u)) ^ 2 /
          ‖(z : Space d) - (w : Space d) + (t - u) • ν‖ ^ ((d : ℝ) + 2 * s)) =
          ENNReal.ofReal ((b (g t) - b (g u)) ^ 2) *
            ENNReal.ofReal (‖(z : Space d) - (w : Space d) + (t - u) • ν‖ ^ (-((d : ℝ) + 2 * s)))
        rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
      have hkernelMass : (∫⁻ w : TangentPlane ν, k (z - w)) =
          ENNReal.ofReal (c₀ / |t - u| ^ (1 + 2 * s)) := by
        rw [lintegral_sub_left_eq_self k z]
        exact hkernel
      calc
        _ = ∫⁻ w : TangentPlane ν, ENNReal.ofReal ((b (g t) - b (g u)) ^ 2) * k (z - w) :=
          lintegral_congr hfactor
        _ = ENNReal.ofReal ((b (g t) - b (g u)) ^ 2) *
            ∫⁻ w : TangentPlane ν, k (z - w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal c₀ * A (t, u) := by
          rw [hkernelMass, hAform, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul hc₀pos.le]
          congr 1
          ring
  have hμH : μP.restrict H = η.prod τ := by
    exact (Measure.prod_restrict BT I).symm
  have hboxToSections : (∫⁻ q in H ×ˢ H, J q ∂(μP.prod μP)) ≤
      ∫⁻ (z : TangentPlane ν), ∫⁻ (t : ℝ),
        ∫⁻ (w : TangentPlane ν), ∫⁻ (u : ℝ), J ((z, t), (w, u)) ∂τ ∂η ∂τ ∂η := by
    rw [← Measure.prod_restrict]
    simp_rw [hμH]
    calc
      _ ≤ ∫⁻ (p : P), ∫⁻ (q : P), J (p, q) ∂(η.prod τ) ∂(η.prod τ) := lintegral_prod_le _
      _ ≤ ∫⁻ (z : TangentPlane ν), ∫⁻ (t : ℝ),
          ∫⁻ (q : P), J ((z, t), q) ∂(η.prod τ) ∂τ ∂η := lintegral_prod_le _
      _ ≤ _ := by
        apply lintegral_mono
        intro z
        apply lintegral_mono
        intro t
        exact lintegral_prod_le _
  have hswapSection (z : TangentPlane ν) (t : ℝ) :
      (∫⁻ (w : TangentPlane ν), ∫⁻ (u : ℝ), J ((z, t), (w, u)) ∂τ ∂η) ≤
        ∫⁻ (u : ℝ), ENNReal.ofReal c₀ * A (t, u) ∂τ := by
    have hsect : Measurable (fun q : P => J ((z, t), q)) :=
      hJmeas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_lintegral_swap (μ := η) (ν := τ)
      (f := fun (w : TangentPlane ν) (u : ℝ) => J ((z, t), (w, u))) hsect.aemeasurable]
    apply lintegral_mono
    intro u
    calc
      (∫⁻ (w : TangentPlane ν), J ((z, t), (w, u)) ∂η) ≤
          ∫⁻ w : TangentPlane ν, J ((z, t), (w, u)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := hprofileSection z t u
  change Measurable A at hAmeas
  change (∫⁻ q : ℝ × ℝ, A q ∂(τ.prod τ)) = _ at hAprodEnergy
  have hnormalEq : (∫⁻ (t : ℝ), ∫⁻ (u : ℝ), ENNReal.ofReal c₀ * A (t, u) ∂τ ∂τ) =
      ENNReal.ofReal c₀ * fractionalEnergy s (ball (0 : Space 1) R) (ball (0 : Space 1) R) b := by
    calc
      _ = ENNReal.ofReal c₀ * (∫⁻ (t : ℝ), ∫⁻ (u : ℝ), A (t, u) ∂τ ∂τ) := by
        simp_rw [lintegral_const_mul' (ENNReal.ofReal c₀) _ ENNReal.ofReal_ne_top]
      _ = _ := by rw [← lintegral_prod (μ := τ) (ν := τ) A hAmeas.aemeasurable, hAprodEnergy]
  have hnormalFinite : (∫⁻ (t : ℝ), ∫⁻ (u : ℝ), ENNReal.ofReal c₀ * A (t, u) ∂τ ∂τ) < ⊤ := by
    rw [hnormalEq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlocalEnergy
  have hηfinite : η univ < ⊤ := by
    simpa only [η, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : (volume : Measure (TangentPlane ν)) (ball 0 R) < ⊤)
  have hbox : (∫⁻ q in H ×ˢ H, J q ∂(μP.prod μP)) < ∞ := by
    have hbound : (∫⁻ q in H ×ˢ H, J q ∂(μP.prod μP)) ≤
        ∫⁻ (_z : TangentPlane ν),
          ∫⁻ (t : ℝ), ∫⁻ (u : ℝ), ENNReal.ofReal c₀ * A (t, u) ∂τ ∂τ ∂η := by
      apply hboxToSections.trans
      apply lintegral_mono
      intro z
      apply lintegral_mono
      intro t
      exact hswapSection z t
    apply hbound.trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hnormalFinite hηfinite
  have henergyFinite : fractionalEnergy s B B v < ∞ := by
    rw [henergyCoords]
    exact (lintegral_mono_set hsetbox).trans_lt hbox
  have hfiniteBall : (volume : Measure (Space d)) B < ⊤ := measure_ball_lt_top
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfiniteBall⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
    hvcont.continuousOn
  have hvLp : MemLp v 2 ((volume : Measure (Space d)).restrict B) := by
    apply MemLp.of_bound hvcont.measurable.aestronglyMeasurable.restrict C
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  change MemLocalEnergy s B B v
  exact ⟨hvcont.aemeasurable.restrict, hvLp, henergyFinite⟩

end MathLeanDirichletHeatKernelBounds.Internal
