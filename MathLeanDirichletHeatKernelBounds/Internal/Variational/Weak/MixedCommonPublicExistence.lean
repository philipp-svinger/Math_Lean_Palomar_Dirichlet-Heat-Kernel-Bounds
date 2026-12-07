/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CommonSourcePairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! Public existence for a concrete sum of an L² space-time source, an
L¹-time L²-space source, and a strict mixed source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

/-- On every finite interval and bounded open domain, a concrete source
`(f₀ + g) + f` with `f₀ ∈ L²`, `g ∈ L¹_t L²_x`, and strict mixed `f` has a
public weak solution with the prescribed actual H datum. The common L² plus
L¹H part is represented by its produced energy pairings, while the strict
mixed part uses the arbitrary-interval tensor construction. -/
theorem mixedCommonSource_publicSolution_exists_interval {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      IsOpen D → Bornology.IsBounded D →
      ∀ («λ» Λ : ℝ) (K : Kernel d), IsEllipticKernel s «λ» Λ K →
        0 < «λ» → «λ» ≤ Λ →
        ∀ (f₀ : SpaceTime d → ℝ)
          (_hf₀ : MemLp f₀ 2 (volume.restrict (Ioo a b ×ˢ D)))
          (g : SpaceTime d → ℝ)
          (_hg : AEStronglyMeasurable g (volume.restrict (Ioo a b ×ˢ D)))
          (_hgN : mixedLpNorm 1 2 (Ioo a b) D g < ∞)
          (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (g₀ : Space d → ℝ) (hg₀ : MemLp g₀ 2 (volume.restrict D)),
          ∃ (u : SpaceTime d → ℝ)
            (h : ℝ → Lp ℝ 2 (volume.restrict D)),
            IsWeakSolution s K (Ioo a b) D u (fun z => (f₀ z + g z) + f z) ∧
            (∀ t x, x ∉ D → u (t, x) = 0) ∧
            ContinuousOn h (Icc a b) ∧
            h a = hg₀.toLp g₀ ∧
            (∀ t ∈ Icc a b,
              ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
                hm.toLp (fun x => u (t, x)) = h t) ∧
            (∀ E : Set (Space d), E ⊆ D →
              Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2
                (volume.restrict E)) (𝓝[>] a) (𝓝 (0 : ℝ≥0∞))) := by
  have hd₀ : 0 < d := by
    exact_mod_cast (lt_trans
      (mul_pos (by norm_num : (0 : ℝ) < 2) hs.1) hd)
  have hconstruction := mixedSource_exists_tensor_solution_interval
    hs hd q r hq hr hgap
  have hgeometry := (Classical.choose_spec hconstruction).2
  intro a b hab D hD hbD
  have hRdata := hgeometry a b hab D hD.measurableSet hbD
  have hkernelData := (Classical.choose_spec hRdata).2.2.2
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd₀ s hs.1 hs.2 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  intro «λ» Λ K hK hlambda hΛ f₀ hf₀ g hg hgN f hf hN g₀ hg₀
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd₀ hs.1 hs.2 D hD hbD hK hlambda hΛ
  have hA : ∀ t v w, A.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
    intro t v w
    change (kernelEnergyForm hd₀ hs.1 hs.2 D hD hbD hK hlambda hΛ).formOperator t v w = _
    exact kernelEnergyForm_apply hd₀ hs.1 hs.2 D hD hbD hK hlambda hΛ t v w
  have hCommonData := commonSource_L2_L1_energy_pairing
    (d := d) hd₀ (s := s) (a := a) (b := b) hs.1 hs.2 hab
    (D := D) hD hbD (f₀ := f₀) (g := g) hf₀ hg hgN
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hCommonData
  have hCommonKdata := Classical.choose_spec hCommonData
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hCommonKdata
  have hCommonProps := Classical.choose_spec hCommonKdata
  have hk : Integrable k (volume.restrict (Ioo a b)) := hCommonProps.1
  have hCommonPair := hCommonProps.2.2.2
  have hTensorData := hkernelData T A hT f hf hN F₀ k hk (hg₀.toLp g₀)
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hTensorData
  have hTensorRest := Classical.choose_spec hTensorData
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hTensorRest
  have hTensorFdata := Classical.choose_spec hTensorRest
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hTensorFdata
  have hTensorProps := Classical.choose_spec hTensorFdata
  have hcont : ContinuousOn h (Icc a b) := hTensorProps.2.1
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)) :=
    hTensorProps.2.2.1
  have hinit : h a = hg₀.toLp g₀ := hTensorProps.2.2.2.1
  have hFpair := hTensorProps.2.2.2.2.1
  have heq := hTensorProps.2.2.2.2.2
  let ftotal : SpaceTime d → ℝ := fun z => (f₀ z + g z) + f z
  have hftotal : AEStronglyMeasurable ftotal
      (volume.restrict (Ioo a b ×ˢ D)) := by
    exact (hf₀.aestronglyMeasurable.add hg).add hf
  have hF : ∀ (W : ParabolicEnergy d s D (Ioo a b))
      (φ : SpaceTime d → ℝ), ParabolicEnergy.Represents W φ →
      Integrable (fun z => ftotal z * φ z)
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (W.val.1 t)) +
          (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) + F W =
        ∫ z in Ioo a b ×ˢ D, ftotal z * φ z := by
    intro W φ hW
    have hcommon := hCommonPair W φ hW
    have hmixed := hFpair W φ hW
    refine ⟨?_, ?_⟩
    · have hsum := hcommon.1.add hmixed.1
      apply hsum.congr
      filter_upwards [] with z
      exact (add_mul (f₀ z + g z) (f z) (φ z)).symm
    · calc
        _ = (∫ z in Ioo a b ×ˢ D, (f₀ z + g z) * φ z) + F W := by
          rw [hcommon.2.2.2]
        _ = (∫ z in Ioo a b ×ˢ D, (f₀ z + g z) * φ z) +
            (∫ z in Ioo a b ×ˢ D, f z * φ z) := by rw [hmixed.2]
        _ = ∫ z in Ioo a b ×ˢ D, ftotal z * φ z := by
          rw [← integral_add hcommon.1 hmixed.1]
          apply integral_congr_ae
          filter_upwards [] with z
          exact (add_mul (f₀ z + g z) (f z) (φ z)).symm
  have hpublic := mixedTensor_isWeakSolution_of_represented_source
    hd₀ hs.1 hs.2 hab D hD hbD T hT A K (le_trans hlambda.le hΛ) hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2) hA
    w h hcont hae F₀ k hk F ftotal hftotal hF heq
  let u : SpaceTime d → ℝ := Classical.choose hpublic
  have hu := Classical.choose_spec hpublic
  have hzero := hu.2.1
  have hsections := hu.2.2
  refine ⟨u, h, hu.1, hzero, hcont, hinit, hsections, ?_⟩
  intro E hED
  exact energyRepresentative_shiftedInitialTrace D hab u h hcont hsections
    g₀ hg₀ hinit.symm E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
