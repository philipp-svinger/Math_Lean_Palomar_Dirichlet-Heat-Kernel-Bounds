/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RepresentedEnergyBounds

/-! Public construction for mixed forcing and a represented common dual source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem mixedRepresented_product_add
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (c f φ : X → ℝ)
    (hc : Integrable (fun z => c z * φ z) μ)
    (hf : Integrable (fun z => f z * φ z) μ) :
    Integrable (fun z => (c z + f z) * φ z) μ ∧
      (∫ z, (c z + f z) * φ z ∂μ) =
        (∫ z, c z * φ z ∂μ) + (∫ z, f z * φ z ∂μ) := by
  have he : (fun z => (c z + f z) * φ z) =
      (fun z => c z * φ z + f z * φ z) :=
    funext (fun z => add_mul (c z) (f z) (φ z))
  rw [he]
  exact ⟨hc.add hf, integral_add hc hf⟩

/-- Construct a bounded public solution for strict mixed forcing plus an
arbitrary common L²V* and L¹H source represented by an actual function.
The representation premise characterizes the source on all energy tests,
independently of any solution. The returned energy path and public sections
share the same continuous trace and the original mixed-norm bounds. -/
theorem mixedSource_representedCommon_bounded_publicSolution_exists_interval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      IsOpen D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
        (K : Kernel d) (Λ : ℝ) (_hΛ : 0 ≤ Λ)
        (_hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
        (_hK : ∀ t x y, x ≠ y →
          K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
        (_hA : ∀ t v w, A.formOperator t v w =
          energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s))),
      ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (k : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hk : Integrable k (volume.restrict (Ioo a b)))
          (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (c : SpaceTime d → ℝ)
          (_hc : AEStronglyMeasurable c (volume.restrict (Ioo a b ×ˢ D)))
          (_hcommon : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents W φ →
            Integrable (fun z => c z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
              (∫ t in Ioo a b, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
              ∫ z in Ioo a b ×ˢ D, c z * φ z)
          (g₀ : Space d → ℝ) (hg₀ : MemLp g₀ 2 (volume.restrict D)),
        ∃ (v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
          (h : ℝ → Lp ℝ 2 (volume.restrict D)) (u : SpaceTime d → ℝ),
          h =ᵐ[volume.restrict (Ioo a b)]
            (fun t => T.inclusion ((v : ℝ → HsZero d s D) t)) ∧
          (‖v‖ ^ 2 ≤ C_energy * (‖hg₀.toLp g₀‖ ^ 2 + ‖F₀‖ ^ 2 +
            (∫ τ in Ioo a b, ‖k τ‖) ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) ∧
            ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C_energy * (‖hg₀.toLp g₀‖ ^ 2 + ‖F₀‖ ^ 2 +
              (∫ τ in Ioo a b, ‖k τ‖) ^ 2 +
              (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                  (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          IsWeakSolution s K (Ioo a b) D u (fun z => c z + f z) ∧
          (∀ t x, x ∉ D → u (t, x) = 0) ∧
          ContinuousOn h (Icc a b) ∧ h a = hg₀.toLp g₀ ∧
          (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
            hm.toLp (fun x => u (t, x)) = h t) ∧
          (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) ≤
            ENNReal.ofReal (C_energy * (‖hg₀.toLp g₀‖ ^ 2 + ‖F₀‖ ^ 2 +
              (∫ τ in Ioo a b, ‖k τ‖) ^ 2 +
              (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                  (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          (∀ E : Set (Space d), E ⊆ D →
            Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2 (volume.restrict E))
              (𝓝[>] a) (𝓝 (0 : ℝ≥0∞))) := by
  have hd0 : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs.1) hd)
  have hconstruction := mixedSource_exists_bounded_tensor_solution_interval
    hs hd q r hq hr hgap
  let C_source : ℝ := Classical.choose hconstruction
  have hC_source : 0 < C_source := (Classical.choose_spec hconstruction).1
  have hgeometry := (Classical.choose_spec hconstruction).2
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab D hD hbD
  have hRdata := hgeometry a b hab D hD.measurableSet hbD
  let R : ℝ := Classical.choose hRdata
  have hR : 0 < R := (Classical.choose_spec hRdata).1
  have hDB : D ⊆ Metric.ball 0 R := (Classical.choose_spec hRdata).2.1
  have htime : b - a < R ^ (2 * s) := (Classical.choose_spec hRdata).2.2.1
  have hcoefficientData := (Classical.choose_spec hRdata).2.2.2
  refine ⟨R, hR, hDB, htime, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT K Λ hΛ hKm hK hA
  have henergyData := hcoefficientData T A hT
  let C_energy : ℝ := Classical.choose henergyData
  have hC_energy : 0 < C_energy := (Classical.choose_spec henergyData).1
  have hforData := (Classical.choose_spec henergyData).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro F₀ k hk f hf hN c hc hcommon g₀ hg₀
  have hsolution := hforData f hf hN F₀ k hk (hg₀.toLp g₀)
  let v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hsolution
  have hv := Classical.choose_spec hsolution
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hv
  have hh := Classical.choose_spec hv
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hh
  have hp := Classical.choose_spec hh
  have hcont : ContinuousOn h (Icc a b) := hp.2.2.1
  have hcompat : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((v : ℝ → HsZero d s D) t)) := hp.2.2.2.1
  have hinit : h a = hg₀.toLp g₀ := hp.2.2.2.2.1
  have hpair := hp.2.2.2.2.2.1
  have heq := hp.2.2.2.2.2.2
  have htotal : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => (c z + f z) * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (W.val.1 t)) +
        (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) + F W =
          ∫ z in Ioo a b ×ˢ D, (c z + f z) * φ z := by
    intro W φ hW
    have hC := hcommon W φ hW
    have hF := hpair W φ hW
    have hsum := mixedRepresented_product_add (volume.restrict (Ioo a b ×ˢ D))
      c f φ hC.1 hF.1
    refine ⟨hsum.1, ?_⟩
    exact (congrArg₂ (fun x y : ℝ => x + y) hC.2 hF.2).trans hsum.2.symm
  have hmeas : AEStronglyMeasurable (fun z => c z + f z)
      (volume.restrict (Ioo a b ×ˢ D)) := hc.add hf
  have hpublic := mixedTensor_isWeakSolution_of_represented_source hd0 hs.1 hs.2
    hab D hD hbD T hT A K hΛ hKm hK hA
    v h hcont hcompat F₀ k hk F (fun z => c z + f z) hmeas htotal heq
  let u : SpaceTime d → ℝ := Classical.choose hpublic
  have hu := Classical.choose_spec hpublic
  have hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t := hu.2.2
  have hphysical := (representedEnergy_fractionalEnergy_le D hD.measurableSet
    v T hT u h hcompat hu.2.1 hsections).trans (ENNReal.ofReal_le_ofReal hp.1.1)
  refine ⟨v, h, u, hcompat, hp.1, hu.1, hu.2.1, hcont, hinit, hsections, hphysical, ?_⟩
  intro E hED
  exact energyRepresentative_shiftedInitialTrace D hab u h hcont hsections g₀ hg₀
    hinit.symm E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
