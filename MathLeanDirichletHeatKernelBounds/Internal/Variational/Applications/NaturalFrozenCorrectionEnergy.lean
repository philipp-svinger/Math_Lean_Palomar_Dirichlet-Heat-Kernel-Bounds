/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenKernelFullError
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelFormError
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UnweightedMixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ZeroInitialEnergyAbsorption
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

/-! Quantitative freezing absorption from an endpoint identity, a local bound on the unit ball,
and a finite time-essential-supremum tail. See `DirichletHeatKernelBounds.tex`, lines 1122–1179,
and `Byun2023-main.tex`, lines 1750–1830. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

/-- Reassociate only the outer scalar forcing term, keeping its chosen
constant opaque. Simplifying the whole consumer could rewrite its predicate. -/
private theorem naturalCorrection_forcing_reassociate {L T C P N : ℝ}
    (h : L ≤ T + C * P * N) : L ≤ T + C * (P * N) := by
  calc
    L ≤ T + C * P * N := h
    _ = T + C * (P * N) := by ring

/-- Pure scalar assembly, keeping the physical norm and radius expressions
opaque to arithmetic normalization. The factor one half is the energy-form
normalization of the full kernel-pair error. -/
private theorem naturalCorrection_endpoint_scalar
    (epsilon X Y A B D S N F G H : ℝ)
    (hepsilon : 0 ≤ epsilon) (hX : 0 ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hbalance : (1 / 2 : ℝ) * N + F = G + H)
    (hforcing : |G| ≤ (epsilon / 2) * (2 * X + Y) + B * S)
    (herror : |H| ≤ (1 / 2 : ℝ) * (epsilon * Y + A * D)) :
    N / 2 + F ≤ epsilon * (2 * X + Y) + (A + B) * (D + S) := by
  have hdata : (A / 2) * D + B * S ≤ (A + B) * (D + S) := by
    nlinarith only [mul_nonneg hA hD, mul_nonneg hA hS, mul_nonneg hB hD]
  have hfx := le_abs_self G
  have hkx := le_abs_self H
  nlinarith only [hbalance, hforcing, herror, hdata, hfx, hkx,
    mul_nonneg hepsilon hX]

/-- Absorb the full kernel error and strict mixed forcing for the same path
and continuous trace. This is conditional infrastructure: the endpoint identity
and the correction's zero exterior values are supplied here. -/
theorem frozenCorrection_energy_bound_of_endpoint_identity_of_tail
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R M : ℝ),
        t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ Metric.ball (0 : Space d) (1 / 2) →
        0 < R → R ≤ 1 / 8 → 0 ≤ M →
      ∀ (E : Set (Space d)), IsOpen E → E ⊆ Metric.ball x₀ R →
      let a := t₀ - R ^ (2 * s)
      let I := Ioo a t₀
      let K₀ := frozenKernel K t₀ x₀
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∀ (u f w : SpaceTime d → ℝ) (U : ParabolicEnergy d s E I),
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        (∀ᵐ t ∂volume.restrict I, MemLocalEnergy s (Metric.ball x₀ (2 * R))
          (Metric.ball x₀ (2 * R)) (fun x => u (t, x))) →
        (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
          (Metric.ball x₀ (2 * R)) (fun x => u (t, x))) < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ Metric.ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ I s 1 (0 : Space d) u < ∞ →
        AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) →
        mixedLpNorm q r I E f < ∞ →
        ParabolicEnergy.Represents U w →
        (∀ t x, x ∉ E → w (t, x) = 0) →
      ∀ (h : ℝ → Lp ℝ 2 (volume.restrict E)), ContinuousOn h (Icc a t₀) →
        (∀ᵐ t ∂volume.restrict I, HsZero.toL2Domain s E (U.val.1 t) = h t) →
        (∀ᵐ t ∂volume.restrict I,
          Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
          Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume) →
        (∀ e ∈ Icc a t₀,
          (1 / 2 : ℝ) * ‖h e‖ ^ 2 +
            (∫ t in a..e, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) =
          (∫ z in Ioo a e ×ˢ E, f z * w z) +
            (∫ t in a..e, energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
              energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) →
        2 * traceWeightedSup a t₀ (fun _ => 1) h +
            (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
          C * (R ^ (2 * alpha) *
              (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
                (Metric.ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
            R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
              (∫ t in I, (modifiedTail s alpha (Metric.ball (0 : Space d) 1) R x₀
                (fun z => u z - (⨍ y in Metric.ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
            R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal) ^ 2 +
            R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * (mixedLpNorm q r I E f).toReal ^ 2) := by
  let epsilon : ℝ := min 1 lambda / 16
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hepsilon1 : epsilon ≤ 1 / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hepsilonLambda : epsilon ≤ lambda / 16 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have kernelExists :=
    frozenKernel_fullError_time_integrable_young_of_tail hd hs0 hs1 halpha halpha2s
  let Ckernel : ℝ := Classical.choose kernelExists
  have hCkernel : 0 < Ckernel := (Classical.choose_spec kernelExists).1
  have hkernel := (Classical.choose_spec kernelExists).2
  let q' := q.conjExponent
  let r' := r.conjExponent
  let : ENNReal.HolderConjugate q q' := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r' := ENNReal.HolderConjugate.conjExponent hr
  have forceExists :=
    mixedForcing_unweightedTraceWeightedTestRepresentative_scaled_bound
      ⟨hs0, hs1⟩ hds q q' r r' hgap (epsilon / 2) (by positivity)
  let Cforce : ℝ := Classical.choose forceExists
  have hCforce : 0 < Cforce := (Classical.choose_spec forceExists).1
  have hforce := (Classical.choose_spec forceExists).2
  let A := Ckernel * Lambda ^ 2 / epsilon
  let Cbase := A + Cforce
  let C := (8 + 8 / lambda) * Cbase
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCbase : 0 < Cbase := add_pos_of_nonneg_of_pos hA hCforce
  have hC : 0 < C := mul_pos (by positivity) hCbase
  refine ⟨C, hC, ?_⟩
  intro K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM E hE hEB a I K₀
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  intro u f w U hu huLocal huEnergy huBound huTail hf hfN hw hwzero h hh htrace hpair hbalance
  have hab : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hK₀ : IsEllipticKernel s lambda Lambda K₀ := frozenKernel_isElliptic hK t₀ x₀
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset hEB
  have energyData :=
    parabolicEnergy_weighted_energy_data hd hs0 hs1 hE hbE hK₀ hlambda hLambda
      U w hw (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have henergy : (∫⁻ t in I,
      fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ :=
    energyData.2.2.1
  have hlower : ∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * (fractionalEnergy s univ univ
        (fun x => w (t, x))).toReal ≤
          energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)) :=
    energyData.2.2.2.2.2.2.2.2
  have hwHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => w (t, x)) := by
    filter_upwards [hw.2] with t ht
    have hm := Hs.memHs_rep s (U.val.1 t : Hs d s)
    refine ⟨(memLp_congr_ae ht).mp hm.1, ?_⟩
    rw [← fractionalEnergy_congr_ae s univ univ ht]
    exact hm.2
  have hwBallZero : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume.restrict (Metric.ball x₀ R)ᶜ] (fun _ => 0) := by
    filter_upwards [] with t
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    exact hwzero t x (fun hxE => hx (hEB hxE))
  have kernelData := hkernel lambda Lambda K hlambda hLambda hK hHolder
    t₀ x₀ R M epsilon ht₀ hx₀ hR hRsmall hM hepsilon u w hu hw.1
    huLocal huEnergy hwHs hwBallZero henergy huBound huTail
  have hdelta := kernelData.2.2.2.1
  have herror := kernelData.2.2.2.2
  have hformError := (frozenKernel_energyForm_difference_pair_integrable_endpoint_bound
    hab.le K₀ K u w (hpair.mono fun _ ht => ht.1)
      (hpair.mono fun _ ht => ht.2) hdelta).2.2.2
  have hforcing := (hforce R hR t₀ x₀ E hE.measurableSet hEB f hf hfN U w hw h hh htrace).2
  let X := traceWeightedSup a t₀ (fun _ => 1) h
  let Y := (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  let D := R ^ (2 * alpha) *
      (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
        (Metric.ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
    R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
      (∫ t in I, (modifiedTail s alpha (Metric.ball (0 : Space d) 1) R x₀
        (fun z => u z - (⨍ y in Metric.ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
    R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal) ^ 2
  let S := R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
    4 * s * invExponent q) * (mixedLpNorm q r I E f).toReal ^ 2
  have hX : 0 ≤ X := (traceWeightedSup_spec hab.le (fun _ : ℝ => (1 : ℝ))
    continuous_const h hh).1
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hR.le _) (integral_nonneg (fun _ => sq_nonneg _))))
      (by positivity)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hform0 : ∀ᵐ t ∂volume.restrict I,
      0 ≤ energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)) := by
    filter_upwards [hlower] with t ht
    exact (mul_nonneg (div_nonneg hlambda.le (by norm_num : (0 : ℝ) ≤ 2))
      ENNReal.toReal_nonneg).trans ht
  have hcoercive : (lambda / 2) * Y ≤
      ∫ t in I, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)) := by
    simpa only [Y, ENNReal.ofReal_one, one_mul] using
      (parabolicEnergy_weighted_energy_coercivity hd hs0 hs1 hE hbE hK₀ hlambda hLambda
        U w hw (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl))
  have hendpoint (e : ℝ) (he : e ∈ Icc a t₀) :
      ‖h e‖ ^ 2 / 2 +
          (∫ t in a..e, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) ≤
        epsilon * (2 * X + Y) + Cbase * (D + S) := by
    have hb := hbalance e he
    have hforcingBound : |∫ z in Ioo a e ×ˢ E, f z * w z| ≤
        (epsilon / 2) * (2 * X + Y) + Cforce * S := by
      exact naturalCorrection_forcing_reassociate (hforcing e he).2
    have herr := (hformError e he).trans (mul_le_mul_of_nonneg_left herror (by norm_num : (0 : ℝ)
      ≤ 1 / 2))
    change |∫ t in a..e, energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
      energyForm K t (fun x => u (t, x)) (fun x => w (t, x))| ≤
        (1 / 2 : ℝ) * (epsilon * Y + A * D) at herr
    exact naturalCorrection_endpoint_scalar epsilon X Y A Cforce D S (‖h e‖ ^ 2)
      (∫ t in a..e, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)))
      (∫ z in Ioo a e ×ˢ E, f z * w z)
      (∫ t in a..e, energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))
      hepsilon.le hX hA hCforce.le hD hS hb hforcingBound herr
  have habsorb := zeroInitial_energy_absorption hab.le hlambda hepsilon1 hepsilonLambda
    hY h hh (fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)))
    hform0 hcoercive hendpoint
  change 2 * X + Y ≤ C * (D + S)
  calc
    _ ≤ (8 + 8 / lambda) * (Cbase * (D + S)) := habsorb
    _ = C * (D + S) := by dsimp only [C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
