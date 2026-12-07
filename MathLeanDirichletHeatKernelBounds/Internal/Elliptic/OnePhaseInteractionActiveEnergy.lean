/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Active one-phase kernel energy for genuine interaction lifts. This file
keeps the self-energy on the literal pairs touching the domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

variable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}

private theorem onePhaseInteraction_difference_product_identity (s : ℝ) (v w : Space d → ℝ)
    (z : Space d × Space d) :
    (v z.1 - v z.2) * (w z.1 - w z.2) =
      gagliardoDifference s v z * gagliardoDifference s w z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
  by_cases h : z.1 = z.2
  · simp [h, gagliardoDifference]
  · have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hp : 0 < ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s) :=
      Real.rpow_pos_of_pos hn _
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn)]; congr 1; ring]
    simp only [gagliardoDifference]
    field_simp

private theorem onePhaseInteraction_realKernel_weight_le (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (z : Space d × Space d) :
    realKernel K t z.1 z.2 * ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤ Λ := by
  by_cases h : z.1 = z.2
  · have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
    simpa [h, realKernel] using hΛ
  · have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
    have hu := (realKernel_bounds hK hlambda hLambda t h).2
    exact (mul_le_mul_of_nonneg_right hu hp.le).trans_eq (div_mul_cancel₀ Λ hp.ne')

private theorem onePhaseInteraction_realKernel_integrand_bound (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (v w : Space d → ℝ) (z : Space d × Space d) :
    |(v z.1 - v z.2) * (w z.1 - w z.2) * realKernel K t z.1 z.2| ≤
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
  rw [onePhaseInteraction_difference_product_identity s v w z]
  have hn := realKernel_nonneg (K := K) t z.1 z.2
  have hp : 0 ≤ ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ = (|gagliardoDifference s v z| * |gagliardoDifference s w z|) *
        (realKernel K t z.1 z.2 * ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hp]
      ring
    _ ≤ (|gagliardoDifference s v z| * |gagliardoDifference s w z|) * Λ :=
      mul_le_mul_of_nonneg_left (onePhaseInteraction_realKernel_weight_le hK hlambda hLambda t z)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring


/-- The actual real pair integrand of an interaction lift is integrable on
the active pairs, using only its local interaction energy. -/
theorem interactionLift_activeEnergy_integrable
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D : Set (Space d)) (_hD : MeasurableSet D)
    (g : InteractionLift d s D) :
    Integrable (energyIntegrand K t g g)
      ((volume : Measure (Space d × Space d)).restrict
        ((Dᶜ ×ˢ Dᶜ)ᶜ)) := by
  let A : Set (Space d × Space d) := energyInteraction D Set.univ
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict A
  have hA : A = (Dᶜ ×ˢ Dᶜ)ᶜ := by
    ext z
    simp [A, energyInteraction]
  have hG : MemLp (gagliardoDifference s g) 2 μ :=
    memLp_gagliardo_localInteraction s D Set.univ
      g.localEnergy.1 g.localEnergy.2.2
  have hprod : Integrable
      (fun z : Space d × Space d =>
        gagliardoDifference s g z * gagliardoDifference s g z) μ :=
    hG.integrable_mul hG
  have hmajor : Integrable
      (fun z : Space d × Space d =>
        upper * |gagliardoDifference s g z| * |gagliardoDifference s g z|) μ := by
    convert hprod.abs.const_mul upper using 1
    ext z
    rw [abs_mul]
    ring
  let g' : Space d → ℝ := g.localEnergy.1.mk g
  have hpair : ∀ᵐ z ∂μ, g z.1 = g' z.1 ∧ g z.2 = g' z.2 := by
    have h := ae_pair_of_ae_restrict
      g.localEnergy.1.ae_eq_mk g.localEnergy.1.ae_eq_mk
    exact ae_restrict_of_ae_restrict_of_subset
      (show energyInteraction D Set.univ ⊆ Set.univ ×ˢ Set.univ
        from fun _ hz => hz.1) h
  have heq : energyIntegrand K t g g =ᵐ[μ] energyIntegrand K t g' g' := by
    filter_upwards [hpair] with z hz
    simp [energyIntegrand, hz.1, hz.2]
  have hmeasRep : Measurable (energyIntegrand K t g' g') := by
    unfold energyIntegrand
    exact (((g.localEnergy.1.measurable_mk.comp measurable_fst).sub
      (g.localEnergy.1.measurable_mk.comp measurable_snd)).mul
      ((g.localEnergy.1.measurable_mk.comp measurable_fst).sub
        (g.localEnergy.1.measurable_mk.comp measurable_snd))).mul
      (kernel_toReal_measurable_fixedTime hK t)
  have hmeas : AEStronglyMeasurable (energyIntegrand K t g g) μ :=
    hmeasRep.aestronglyMeasurable.congr heq.symm
  have hpoint : ∀ᵐ z ∂μ,
      ‖energyIntegrand K t g g z‖ ≤
        upper * |gagliardoDifference s g z| *
          |gagliardoDifference s g z| := by
    filter_upwards [ae_restrict_of_ae
      (realKernel_ae_eq (K := K) hd t)] with z hz
    change ‖(g z.1 - g z.2) * (g z.1 - g z.2) *
      (K t z.1 z.2).toReal‖ ≤ _
    rw [← hz, Real.norm_eq_abs]
    exact onePhaseInteraction_realKernel_integrand_bound hK hlower hupper t g g z
  have hI : Integrable (energyIntegrand K t g g) μ := by
    exact Integrable.mono' hmajor hmeas hpoint
  simpa only [μ, hA] using hI

/-- The literal ENNReal kernel self-energy of an interaction lift is finite,
and its real value is the active integral of the actual pair integrand. -/
theorem interactionLift_activeKernelEnergy_eq_integral
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D : Set (Space d)) (_hD : MeasurableSet D)
    (g : InteractionLift d s D) :
    (∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      ENNReal.ofReal ((g z.1 - g z.2) ^ 2) * K t z.1 z.2) < ⊤ ∧
    ((∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      ENNReal.ofReal ((g z.1 - g z.2) ^ 2) * K t z.1 z.2).toReal =
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t g g z) := by
  let A : Set (Space d × Space d) := (Dᶜ ×ˢ Dᶜ)ᶜ
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict A
  have hI : Integrable (energyIntegrand K t g g) μ :=
    interactionLift_activeEnergy_integrable hd hK hlower hupper t D _hD g
  have hnonneg : 0 ≤ᵐ[μ] energyIntegrand K t g g := by
    filter_upwards with z
    change 0 ≤ (g z.1 - g z.2) * (g z.1 - g z.2) *
      (K t z.1 z.2).toReal
    rw [show (g z.1 - g z.2) * (g z.1 - g z.2) =
      (g z.1 - g z.2) ^ 2 by ring]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hdiag : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa [diagonal] using volume_diagonal_eq_zero hd
  have hpair :
      (fun z : Space d × Space d =>
        ENNReal.ofReal ((g z.1 - g z.2) ^ 2) * K t z.1 z.2) =ᵐ[μ]
      (fun z => ENNReal.ofReal (energyIntegrand K t g g z)) := by
    filter_upwards [ae_restrict_of_ae hdiag] with z hxy
    have hfinite := kernel_ne_top_offDiagonal hK t hxy
    have hsource : energyIntegrand K t g g z =
        (g z.1 - g z.2) ^ 2 * (K t z.1 z.2).toReal := by
      simp only [energyIntegrand]
      ring
    rw [hsource, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal hfinite]
  have hbridge :
      (∫⁻ z in A,
        ENNReal.ofReal ((g z.1 - g z.2) ^ 2) * K t z.1 z.2) =
        ENNReal.ofReal (∫ z in A, energyIntegrand K t g g z) := by
    calc
      _ = ∫⁻ z in A, ENNReal.ofReal (energyIntegrand K t g g z) :=
        lintegral_congr_ae hpair
      _ = ENNReal.ofReal (∫ z in A, energyIntegrand K t g g z) :=
        (ofReal_integral_eq_lintegral_ofReal hI hnonneg).symm
  have hJ :
      (∫⁻ z in A, ENNReal.ofReal ((g z.1 - g z.2) ^ 2) *
          K t z.1 z.2) =
        ENNReal.ofReal (∫ z in A, energyIntegrand K t g g z) := by
    simpa only [A] using hbridge
  constructor
  · rw [hJ]
    exact ENNReal.ofReal_lt_top
  · rw [hJ, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Expanding the active energy of an interaction lift plus a zero-exterior
Hs correction gives the exact quadratic identity, with the public half-form
normalization retained. -/
theorem interactionLift_activeEnergy_affine
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (g : InteractionLift d s D) (w : HsZero d s D) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t
        (fun x => g x + Hs.toL2 s (w : Hs d s) x)
        (fun x => g x + Hs.toL2 s (w : Hs d s) x) z) =
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t g g z) +
      2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) +
      4 * energyForm K t g (Hs.toL2 s (w : Hs d s)) := by
  let A : Set (Space d × Space d) := (Dᶜ ×ˢ Dᶜ)ᶜ
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict A
  let v : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have hAeq : energyInteraction D Set.univ = A := by
    ext z
    simp [A, energyInteraction]
  have hggI : Integrable (energyIntegrand K t g g) μ :=
    interactionLift_activeEnergy_integrable hd hK hlower hupper t D hD g
  have hgwAll :
      Integrable (energyIntegrand K t g
        (Hs.toL2 s (w : Hs d s)))
        (volume : Measure (Space d × Space d)) :=
    interactionLift_pair_integrable hd hK hlower hupper t g w
  have hgwI : Integrable (energyIntegrand K t g v) μ :=
    hgwAll.mono_measure Measure.restrict_le_self
  have hwMem : MemHs s v := Hs.memHs_rep s (w : Hs d s)
  have hwwAll : Integrable (energyIntegrand K t v v)
      (volume : Measure (Space d × Space d)) :=
    energyIntegrand_integrable hd hK hlower hupper t v v hwMem hwMem
  have hwwI : Integrable (energyIntegrand K t v v) μ :=
    hwwAll.mono_measure Measure.restrict_le_self
  have h2gwI : Integrable
      (fun z : Space d × Space d => (2 : ℝ) * energyIntegrand K t g v z) μ :=
    hgwI.const_mul 2
  have hsplit (z : Space d × Space d) :
      energyIntegrand K t (fun x => g x + v x) (fun x => g x + v x) z =
        energyIntegrand K t g g z +
          ((2 : ℝ) * energyIntegrand K t g v z +
            energyIntegrand K t v v z) := by
    simp only [energyIntegrand]
    ring
  have hIntegral :
      (∫ z in A,
        energyIntegrand K t (fun x => g x + v x) (fun x => g x + v x) z) =
      (∫ z in A, energyIntegrand K t g g z) +
        ((2 : ℝ) * (∫ z in A, energyIntegrand K t g v z) +
          (∫ z in A, energyIntegrand K t v v z)) := by
    calc
      _ = ∫ z in A,
          (energyIntegrand K t g g z +
            ((2 : ℝ) * energyIntegrand K t g v z +
              energyIntegrand K t v v z)) := by
        apply integral_congr_ae
        filter_upwards with z
        exact hsplit z
      _ = _ := by
        change (∫ z, energyIntegrand K t g g z +
            (2 * energyIntegrand K t g v z + energyIntegrand K t v v z) ∂μ) = _
        have hi := integral_add hggI (h2gwI.add hwwI)
        have hi2 := integral_add h2gwI hwwI
        simp only [Pi.add_apply] at hi hi2
        rw [hi, hi2, integral_const_mul]
  have hgwFormFull :
      energyForm K t g v =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand K t g v z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hgwAll]
    rfl
  have hgwAmbient := localEnergy_near_ambient_eq_interaction K t D Set.univ
    g v (HsZero.exterior_ae_zero s D w)
  have hgwAmbient' :
      (∫ z : Space d × Space d, energyIntegrand K t g v z) =
        ∫ z in A, energyIntegrand K t g v z := by
    calc
      _ = ∫ z in energyInteraction D Set.univ,
          energyIntegrand K t g v z := by
        simpa only [Set.univ_prod_univ, Measure.restrict_univ] using hgwAmbient
      _ = _ := by rw [hAeq]
  have hgwActive :
      (∫ z in A, energyIntegrand K t g v z) =
        2 * energyForm K t g v := by
    calc
      _ = ∫ z : Space d × Space d, energyIntegrand K t g v z :=
        hgwAmbient'.symm
      _ = 2 * energyForm K t g v := by
        rw [hgwFormFull]
        ring
  have hwwFormFull :
      hsEnergyForm K t (w : Hs d s) (w : Hs d s) =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand K t v v z := by
    unfold hsEnergyForm
    exact energyForm_eq_productIntegral hd hK hlower hupper t v v hwMem hwMem
  have hwwAmbient := localEnergy_near_ambient_eq_interaction K t D Set.univ
    v v (HsZero.exterior_ae_zero s D w)
  have hwwAmbient' :
      (∫ z : Space d × Space d, energyIntegrand K t v v z) =
        ∫ z in A, energyIntegrand K t v v z := by
    calc
      _ = ∫ z in energyInteraction D Set.univ,
          energyIntegrand K t v v z := by
        simpa only [Set.univ_prod_univ, Measure.restrict_univ] using hwwAmbient
      _ = _ := by rw [hAeq]
  have hwwActive :
      (∫ z in A, energyIntegrand K t v v z) =
        2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) := by
    calc
      _ = ∫ z : Space d × Space d, energyIntegrand K t v v z :=
        hwwAmbient'.symm
      _ = 2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) := by
        rw [hwwFormFull]
        ring
  change
    (∫ z in A,
      energyIntegrand K t (fun x => g x + v x) (fun x => g x + v x) z) = _
  rw [hIntegral, hgwActive, hwwActive]
  ring

end MathLeanDirichletHeatKernelBounds.Internal

