/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedAffineExistence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTensorPublic
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceSubtraction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedLiftPairing

/-! Exterior evolution when the genuine interior lift derivative has a strict
mixed scalar component. The forcing and that component use the same admissible
exponents. Separately admissible exponent pairs remain outside this result. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem mixedLift_residual_pair
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g φ : X → ℝ)
    (hr : Integrable (fun z => (f z - g z) * φ z) μ)
    (hg : Integrable (fun z => g z * φ z) μ) :
    Integrable (fun z => f z * φ z) μ ∧
      (∫ z, (f z - g z) * φ z ∂μ) + (∫ z, g z * φ z ∂μ) =
        ∫ z, f z * φ z ∂μ := by
  have he : (fun z => (f z - g z) * φ z + g z * φ z) =
      (fun z => f z * φ z) := by
    funext z
    ring
  have hi : Integrable (fun z => (f z - g z) * φ z + g z * φ z) μ := hr.add hg
  have hv := integral_add hr hg
  rw [he] at hi hv
  exact ⟨hi, hv.symm⟩

private theorem mixedLift_total_source_pair
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (f fg : SpaceTime d → ℝ)
    (P_res Pg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
    (hPpair : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => (f z - fg z) * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      P_res Z = ∫ z in Ioo a b ×ˢ D, (f z - fg z) * φ z)
    (hPgPair : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => fg z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      Pg Z = ∫ z in Ioo a b ×ˢ D, fg z * φ z) :
    ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (P_res + Pg) Z = ∫ z in Ioo a b ×ˢ D, f z * φ z := by
  intro Z φ hZ
  have hrp := hPpair Z φ hZ
  have hgp := hPgPair Z φ hZ
  have hadd := mixedLift_residual_pair (volume.restrict (Ioo a b ×ˢ D))
    f fg φ hrp.1 hgp.1
  refine ⟨hadd.1, ?_⟩
  change P_res Z + Pg Z = _
  exact (congrArg₂ (fun x y : ℝ => x + y) hrp.2 hgp.2).trans hadd.2

/-- Exterior weak solvability when the scalar lift derivative and source share an admissible mixed
exponent pair, including infinity. The correction is driven by their difference, and the solution
preserves the exterior and initial values. -/
theorem mixedSource_mixedLift_exterior_representedCommon_exists_interval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source C_lift : ℝ, 0 < C_source ∧ 0 < C_lift ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      IsOpen D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (K : Kernel d) (lambda Lambda : ℝ)
        (_hK : IsEllipticKernel s lambda Lambda K)
        (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda),
      ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (k : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hk : Integrable k (volume.restrict (Ioo a b)))
          (f₀ : SpaceTime d → ℝ)
          (_hf₀ : AEStronglyMeasurable f₀ (volume.restrict (Ioo a b ×ˢ D)))
          (_hcommon : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents Z φ →
            Integrable (fun z => f₀ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
              (∫ t in Ioo a b, ⟪k t, HsZero.toL2Domain s D (Z.val.1 t)⟫_ℝ) =
                ∫ z in Ioo a b ×ˢ D, f₀ z * φ z)
          (h₀ : Lp ℝ 2 (volume.restrict D))
          (originalg : SpaceTime d → ℝ)
          (_hgm : AEStronglyMeasurable originalg
            (volume.restrict (Ioo a b ×ˢ univ)))
          (_hgL2 : MemLp originalg 2 (volume.restrict (Ioo a b ×ˢ D)))
          (_hgE : (∫⁻ t in Ioo a b,
            fractionalEnergy s D univ (fun x => originalg (t, x))) < ∞)
          (_hgtail : (∫⁻ t in Ioo a b,
            weightedTailNorm s (fun x => originalg (t, x))) < ∞)
          (hg : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hgc : ContinuousOn hg (Icc a b))
          (_hgsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
            (hg t : Space d → ℝ) =ᵐ[volume.restrict D]
              (fun x => originalg (t, x)))
          (gD : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (gK : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hgK : Integrable gK (volume.restrict (Ioo a b)))
          (fg : SpaceTime d → ℝ)
          (_hfg : AEStronglyMeasurable fg (volume.restrict (Ioo a b ×ˢ D)))
          (_hNg : mixedLpNorm q r (Ioo a b) D fg < ∞)
          (_hgd : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
            HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
            -(∫ t in Ioo a b,
                deriv η t * ⟪hg t, HsZero.toL2Domain s D v⟫_ℝ) =
              (∫ t in Ioo a b, η t *
                (gD t v + ⟪gK t, HsZero.toL2Domain s D v⟫_ℝ)) +
              (∫ z in Ioo a b ×ˢ D,
                fg z * (η z.1 * HsZero.toL2Domain s D v z.2))),
        ∃ (Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
          (hw : ℝ → Lp ℝ 2 (volume.restrict D))
          (P_res Pg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
          (u : SpaceTime d → ℝ),
          (∀ᵐ t ∂volume.restrict (Ioo a b),
            (∀ v : HsZero d s D, Ag t v =
              energyForm K t (fun x => originalg (t, x))
                (Hs.toL2 s (v : Hs d s))) ∧
            (∀ v : HsZero d s D, Integrable
              (energyIntegrand K t (fun x => originalg (t, x))
                (Hs.toL2 s (v : Hs d s))) volume) ∧
            ‖Ag t‖ ≤ (Lambda / 2) *
              (fractionalEnergy s D univ (fun x => originalg (t, x))).toReal ^
                (1 / 2 : ℝ)) ∧
          ‖Ag‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (Lambda / 2) ^ (2 : ℕ) *
            (∫⁻ t in Ioo a b, fractionalEnergy s D univ
              (fun x => originalg (t, x))) ∧
          (‖W‖ ^ 2 ≤ C_energy * (‖h₀ - hg a‖ ^ 2 + ‖F₀ - gD - Ag‖ ^ 2 +
            (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D (fun z => f z - fg z)).toReal) ^ 2) ∧
            ∀ t ∈ Icc a b, ‖hw t‖ ^ 2 ≤ C_energy *
              (‖h₀ - hg a‖ ^ 2 + ‖F₀ - gD - Ag‖ ^ 2 +
                (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
                (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                  (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                    (mixedLpNorm q r (Ioo a b) D (fun z => f z - fg z)).toReal) ^ 2)) ∧
          mixedLpNorm q r (Ioo a b) D (fun z => f z - fg z) ≤
            mixedLpNorm q r (Ioo a b) D f + mixedLpNorm q r (Ioo a b) D fg ∧
          ‖P_res‖ ≤ C_source * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D (fun z => f z - fg z)).toReal ∧
          ‖Pg‖ ≤ C_lift * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D fg).toReal ∧
          (∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents Z φ →
            Integrable (fun z => (f z - fg z) * φ z)
              (volume.restrict (Ioo a b ×ˢ D)) ∧
            P_res Z = ∫ z in Ioo a b ×ˢ D, (f z - fg z) * φ z) ∧
          (∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents Z φ →
            Integrable (fun z => fg z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            Pg Z = ∫ z in Ioo a b ×ˢ D, fg z * φ z) ∧
          (∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents Z φ →
            Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            (P_res + Pg) Z = ∫ z in Ioo a b ×ˢ D, f z * φ z) ∧
          ContinuousOn hw (Icc a b) ∧
          hw =ᵐ[volume.restrict (Ioo a b)]
            (fun t => HsZero.toL2Domain s D (W t)) ∧
          ContinuousOn (fun t => hw t + hg t) (Icc a b) ∧
          hw a + hg a = h₀ ∧
          IsWeakSolution s K (Ioo a b) D u (fun z => f₀ z + f z) ∧
          (∀ t x, x ∉ D → u (t, x) = originalg (t, x)) ∧
          (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
            hm.toLp (fun x => u (t, x)) = hw t + hg t) ∧
          (∀ᵐ t ∂volume.restrict (Ioo a b),
            (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
              (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) ∧
          (∀ g₀ : Space d → ℝ, ∀ hg₀ : MemLp g₀ 2 (volume.restrict D),
            hg₀.toLp g₀ = h₀ → ∀ E : Set (Space d), E ⊆ D →
            Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x)
              2 (volume.restrict E)) (𝓝[>] a) (𝓝 0)) := by
  have hd0 : 0 < d := by exact_mod_cast (mul_pos zero_lt_two hs.1).trans hd
  obtain ⟨C_source, hC_source, hgeometry⟩ :=
    mixedSource_affine_functional_lift_correction_exists_interval hs hd q r hq hr hgap
  obtain ⟨C_lift, hC_lift, hliftData⟩ :=
    mixedSource_interval_energyFunctional_approximation hs hd q r hq hr hgap
  refine ⟨C_source, C_lift, hC_source, hC_lift, ?_⟩
  intro a b hab D hD hbD
  have hRdata := hgeometry a b hab D hD.measurableSet hbD
  let R : ℝ := Classical.choose hRdata
  have hR : 0 < R := (Classical.choose_spec hRdata).1
  have hDB : D ⊆ Metric.ball 0 R := (Classical.choose_spec hRdata).2.1
  have htime : b - a < R ^ (2 * s) := (Classical.choose_spec hRdata).2.2.1
  have hform := (Classical.choose_spec hRdata).2.2.2
  have hsubset : Ioo a b ⊆ Ioo (b - R ^ (2 * s)) b :=
    Ioo_subset_Ioo (by linarith only [htime]) le_rfl
  refine ⟨R, hR, hDB, htime, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro K lambda Lambda hK hlambda hLambda
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd0 s hs.1 hs.2 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd0 hs.1 hs.2 D hD hbD hK hlambda hLambda
  have hA : ∀ t v w, A.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
    kernelEnergyForm_apply hd0 hs.1 hs.2 D hD hbD hK hlambda hLambda
  have henergy := hform T A hT
  let C_energy : ℝ := Classical.choose henergy
  have hC_energy : 0 < C_energy := (Classical.choose_spec henergy).1
  have hdata := (Classical.choose_spec henergy).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN F₀ k hk f₀ hf₀ hcommon h₀ originalg hgm hgL2 hgE hgtail
    hg hgc hgsections gD gK hgK fg hfg hNg hgd
  obtain ⟨Pg, _, hPgBound, _, hPgPair, _, _⟩ :=
    hliftData R hR b (0 : Space d) D hDB (Ioo a b) measurableSet_Ioo hsubset fg hfg hNg
  have hresMeas := hf.sub hfg
  have hresBound := mixedLpNorm_sub_le q r hq hr (Ioo a b) D hf hfg
  have hresFinite := mixedLpNorm_sub_lt_top q r hq hr (Ioo a b) D hf hfg hN hNg
  obtain ⟨Ag, _, _, _, hAgRaw, hAgNorm⟩ := interactionLift_timeFunctional
    hd0 hK hlambda hLambda (Ioo a b) D originalg hgm hgL2 hgE
  have hAg := hAgRaw.mono fun _ ht => And.intro ht.1 ht.2.1
  have hgdT := mixedLift_tensor_derivative_pair hD.measurableSet T hT
    hg gK gD Pg fg hPgPair hgd
  have hexW := hdata (fun z => f z - fg z) hresMeas hresFinite
    F₀ k hk h₀ hg hgc gD Ag gK hgK Pg hgdT
  let W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hexW
  have hhwdata := Classical.choose_spec hexW
  let hw : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hhwdata
  have hPdata := Classical.choose_spec hhwdata
  let P_res : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hPdata
  have props := Classical.choose_spec hPdata
  have hbounds := props.1
  have hPbound := props.2.1
  have hwc : ContinuousOn hw (Icc a b) := props.2.2.1
  have hwae : hw =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (W t)) := props.2.2.2.1
  have hcont : ContinuousOn (fun t => hw t + hg t) (Icc a b) :=
    props.2.2.2.2.1
  have hinit : hw a + hg a = h₀ := props.2.2.2.2.2.1
  have hPpair := props.2.2.2.2.2.2.1
  have heq := props.2.2.2.2.2.2.2
  have htotalPair := mixedLift_total_source_pair f fg P_res Pg hPpair hPgPair
  have hsource := mixedLift_common_source_pair T hT F₀ k (P_res + Pg) f₀ f hcommon htotalPair
  have hexu := affineTensor_exists_public_representative hd0 hs.1 hs.2 hab
    D hD hbD K hK hlambda hLambda T hT A hA W hw hwc hwae
    originalg hgm hgE hgtail hg hgc hgsections Ag F₀ hAg k hk (P_res + Pg)
    (fun z => f₀ z + f z) (hf₀.add hf) hsource heq
  let u : SpaceTime d → ℝ := Classical.choose hexu
  have pu := Classical.choose_spec hexu
  refine ⟨Ag, W, hw, P_res, Pg, u, hAgRaw, hAgNorm, hbounds, hresBound,
    hPbound, hPgBound, hPpair, hPgPair, htotalPair, hwc,
    (by simpa only [hT, HsZero.toL2DomainCLM_apply] using hwae), hcont, hinit,
    pu.1, pu.2.1, pu.2.2.1, pu.2.2.2.1, ?_⟩
  intro g₀ hg₀ hg₀init E hED
  exact pu.2.2.2.2 g₀ hg₀ (hg₀init.trans hinit.symm) E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
