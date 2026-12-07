/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AffineTensorEquation

/-! Existence for the affine correction equation with an arbitrary strict
mixed source on a bounded spatial domain and finite time interval. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

private theorem mixedAffine_append_zero_functional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (a b : ℝ) (hab : a = b) : a = b + (0 : E →L[ℝ] ℝ) v := by
  simpa only [zero_apply, add_zero] using hab

/-- Solve the correction equation for a prescribed continuous interior lift and a strict mixed
source. Adding the lift's weak equation gives the total tensor equation with the supplied lift
functional. -/
theorem mixedSource_affine_functional_lift_correction_exists_interval {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      MeasurableSet D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T)
        (_hT : T.inclusion = HsZero.toL2DomainCLM s D),
        ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (k : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hk : Integrable k (volume.restrict (Ioo a b)))
          (h₀ : Lp ℝ 2 (volume.restrict D))
          (hg : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hg_cont : ContinuousOn hg (Icc a b))
          (gD Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (gK : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hgK : Integrable gK (volume.restrict (Ioo a b)))
          (Pg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
          (_hgd : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
            (hc : HasCompactSupport η) (_hηI : tsupport η ⊆ Ioo a b),
            ∀ v : HsZero d s D,
              -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
                (∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) +
                  Pg (EnergyIntersection.smoothTensor (V := HsZero d s D)
                    (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v)),
        ∃ (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
          (hw : ℝ → Lp ℝ 2 (volume.restrict D))
          (P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
          (‖W‖ ^ 2 ≤ C_energy * (‖h₀ - hg a‖ ^ 2 +
            ‖F₀ - gD - Ag‖ ^ 2 +
            (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) ∧
            ∀ t ∈ Icc a b, ‖hw t‖ ^ 2 ≤ C_energy * (‖h₀ - hg a‖ ^ 2 +
              ‖F₀ - gD - Ag‖ ^ 2 +
              (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
              (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          ‖P‖ ≤ C_source * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal ∧
          ContinuousOn hw (Icc a b) ∧
          hw =ᵐ[volume.restrict (Ioo a b)]
            (fun t => T.inclusion ((W : ℝ → HsZero d s D) t)) ∧
          ContinuousOn (fun t => hw t + hg t) (Icc a b) ∧
          hw a + hg a = h₀ ∧
          (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
            ParabolicEnergy.Represents U w →
            Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            P U = ∫ z in Ioo a b ×ˢ D, f z * w z) ∧
          (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
            (hc : HasCompactSupport η)
            (_hηI : tsupport η ⊆ Ioo a b),
            ∀ v : HsZero d s D,
              -(∫ t in Ioo a b,
                  deriv η t * T.pivot (hw t + hg t) v) =
                (∫ t in Ioo a b,
                  η t * (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
                (∫ t in Ioo a b, η t * T.pivot (k t) v) +
                (P + Pg) (EnergyIntersection.smoothTensor (V := HsZero d s D)
                  (parabolicEnergyInclusion d s D) (Ioo a b) η
                  hη.continuous hc v)) := by
  have hconstruction :=
    mixedSource_exists_bounded_tensor_solution_interval hs hd q r hq hr hgap
  let C_source : ℝ := Classical.choose hconstruction
  have hC_source : 0 < C_source := (Classical.choose_spec hconstruction).1
  have hsource := (Classical.choose_spec hconstruction).2
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab D hD hbD
  have hgeometry := hsource a b hab D hD hbD
  let R : ℝ := Classical.choose hgeometry
  have hR : 0 < R := (Classical.choose_spec hgeometry).1
  have hDB : D ⊆ Metric.ball 0 R := (Classical.choose_spec hgeometry).2.1
  have htime : b - a < R ^ (2 * s) := (Classical.choose_spec hgeometry).2.2.1
  have hform := (Classical.choose_spec hgeometry).2.2.2
  refine ⟨R, hR, hDB, htime, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT
  have henergy := hform T A hT
  let C_energy : ℝ := Classical.choose henergy
  have hC_energy : 0 < C_energy := (Classical.choose_spec henergy).1
  have hdata := (Classical.choose_spec henergy).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN F₀ k hk h₀ hg hg_cont gD Ag gK hgK Pg hgd
  have hsolution := hdata f hf hN (F₀ - gD - Ag) (fun t => k t - gK t)
    (hk.sub hgK) (h₀ - hg a)
  let W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hsolution
  have hwdata := Classical.choose_spec hsolution
  let hw : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hwdata
  have hPdata := Classical.choose_spec hwdata
  let P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hPdata
  have props := Classical.choose_spec hPdata
  have hbounds := props.1
  have hPbound := props.2.1
  have hw_cont : ContinuousOn hw (Icc a b) := props.2.2.1
  have hw_ae : hw =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (W t)) := props.2.2.2.1
  have hW_init : hw a = h₀ - hg a := props.2.2.2.2.1
  have hPpair := props.2.2.2.2.2.1
  have hcorr := props.2.2.2.2.2.2
  have htotal := affine_tensor_equation_of_correction_and_functional_lift
    (T := T) (A := A) (Q := parabolicEnergyInclusion d s D)
    a b W hw hg hw_cont hw_ae hg_cont F₀ gD Ag k gK hk hgK P Pg hcorr hgd
  refine ⟨W, hw, P, hbounds, hPbound, hw_cont, hw_ae, ?_, ?_, hPpair,
    htotal⟩
  · exact hw_cont.add hg_cont
  · rw [hW_init]
    abel

/-- Specialization to a lift derivative in L² V* + L¹ H, preserving the
original mixed-source estimate and the exact common-source correction. -/
theorem mixedSource_affine_correction_exists_interval {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      MeasurableSet D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T)
        (_hT : T.inclusion = HsZero.toL2DomainCLM s D),
        ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (k : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hk : Integrable k (volume.restrict (Ioo a b)))
          (h₀ : Lp ℝ 2 (volume.restrict D))
          (hg : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hg_cont : ContinuousOn hg (Icc a b))
          (gD Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (gK : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hgK : Integrable gK (volume.restrict (Ioo a b)))
          (_hgd : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
            (_hc : HasCompactSupport η) (_hηI : tsupport η ⊆ Ioo a b),
            ∀ v : HsZero d s D,
              -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
                ∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v),
        ∃ (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
          (hw : ℝ → Lp ℝ 2 (volume.restrict D))
          (P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
          (‖W‖ ^ 2 ≤ C_energy * (‖h₀ - hg a‖ ^ 2 +
            ‖F₀ - gD - Ag‖ ^ 2 +
            (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) ∧
            ∀ t ∈ Icc a b, ‖hw t‖ ^ 2 ≤ C_energy * (‖h₀ - hg a‖ ^ 2 +
              ‖F₀ - gD - Ag‖ ^ 2 +
              (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
              (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          ‖P‖ ≤ C_source * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal ∧
          ContinuousOn hw (Icc a b) ∧
          hw =ᵐ[volume.restrict (Ioo a b)]
            (fun t => T.inclusion ((W : ℝ → HsZero d s D) t)) ∧
          ContinuousOn (fun t => hw t + hg t) (Icc a b) ∧
          hw a + hg a = h₀ ∧
          (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
            ParabolicEnergy.Represents U w →
            Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            P U = ∫ z in Ioo a b ×ˢ D, f z * w z) ∧
          (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
            (hc : HasCompactSupport η)
            (_hηI : tsupport η ⊆ Ioo a b),
            ∀ v : HsZero d s D,
              -(∫ t in Ioo a b,
                  deriv η t * T.pivot (hw t + hg t) v) =
                (∫ t in Ioo a b,
                  η t * (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
                (∫ t in Ioo a b, η t * T.pivot (k t) v) +
                P (EnergyIntersection.smoothTensor (V := HsZero d s D)
                  (parabolicEnergyInclusion d s D) (Ioo a b) η
                  hη.continuous hc v)) := by
  have hconstruction := mixedSource_affine_functional_lift_correction_exists_interval
    hs hd q r hq hr hgap
  let C_source : ℝ := Classical.choose hconstruction
  have hC_source : 0 < C_source := (Classical.choose_spec hconstruction).1
  have hsource := (Classical.choose_spec hconstruction).2
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab D hD hbD
  have hgeometry := hsource a b hab D hD hbD
  let R : ℝ := Classical.choose hgeometry
  have hR : 0 < R := (Classical.choose_spec hgeometry).1
  have hDB : D ⊆ Metric.ball 0 R := (Classical.choose_spec hgeometry).2.1
  have htime : b - a < R ^ (2 * s) := (Classical.choose_spec hgeometry).2.2.1
  have hform := (Classical.choose_spec hgeometry).2.2.2
  refine ⟨R, hR, hDB, htime, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT
  have henergy := hform T A hT
  let C_energy : ℝ := Classical.choose henergy
  have hC_energy : 0 < C_energy := (Classical.choose_spec henergy).1
  have hdata := (Classical.choose_spec henergy).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN F₀ k hk h₀ hg hg_cont gD Ag gK hgK hgd
  have hgd0 : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (hi : tsupport η ⊆ Ioo a b), ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        (∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) +
          (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
            (EnergyIntersection.smoothTensor (V := HsZero d s D)
              (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) := by
    intro η hη hc hi v
    exact mixedAffine_append_zero_functional
      (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) _ _
      (hgd η hη hc hi v)
  have hsolution := hdata f hf hN F₀ k hk h₀ hg hg_cont gD Ag gK hgK 0 hgd0
  let W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hsolution
  have hwdata := Classical.choose_spec hsolution
  let hw : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hwdata
  have hPdata := Classical.choose_spec hwdata
  let P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hPdata
  have props := Classical.choose_spec hPdata
  refine ⟨W, hw, P, props.1, props.2.1, props.2.2.1, props.2.2.2.1,
    props.2.2.2.2.1, props.2.2.2.2.2.1, props.2.2.2.2.2.2.1, ?_⟩
  intro η hη hc hi v
  have heq := props.2.2.2.2.2.2.2 η hη hc hi v
  exact heq.trans (congrArg
    (fun L : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ =>
      (∫ t in Ioo a b, η t *
        (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
      (∫ t in Ioo a b, η t * T.pivot (k t) v) +
      L (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v))
    (add_zero P))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
