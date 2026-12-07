/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicSolutions

/-! Bounded public solutions for an actual source in the full strict mixed class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem mixedPublic_zero_dual_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) (v : ℝ → V) :
    (∫ t, (0 : Lp (V →L[ℝ] ℝ) 2 μ) t (v t) ∂μ) = 0 := by
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2) (μ := μ)] with t ht
      rw [ht]
      rfl
    _ = 0 := integral_zero _ _

private theorem mixedPublic_zero_extra_pairing
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (μ : Measure ℝ) (v : ℝ → V) (c : ℝ) :
    (∫ t, (0 : Lp (V →L[ℝ] ℝ) 2 μ) t (v t) ∂μ) +
      (∫ t, T.pivot (0 : H) (v t) ∂μ) + c = c := by
  rw [mixedPublic_zero_dual_integral μ v]
  simp only [HilbertTriple.pivot_apply, inner_zero_left, integral_zero, zero_add]

/-- Construct a public weak solution for pure actual mixed forcing on any
finite interval. The source constant precedes geometry, the enclosing radius
precedes kernel and data, and the energy constant precedes forcing and initial
data. The actual sections attain the prescribed datum from the right on every
subset of the domain. No derivative of the limiting solution is assumed. -/
theorem mixedSource_bounded_publicSolution_exists_interval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      IsOpen D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      ∀ («λ» Λ : ℝ) (K : Kernel d), IsEllipticKernel s «λ» Λ K →
        0 < «λ» → «λ» ≤ Λ →
      ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict D)),
        ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)),
          IsWeakSolution s K (Ioo a b) D u f ∧
          (∀ t x, x ∉ D → u (t, x) = 0) ∧
          ContinuousOn h (Icc a b) ∧ h a = hg.toLp g ∧
          (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
            hm.toLp (fun x => u (t, x)) = h t) ∧
          (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C_energy * (‖hg.toLp g‖ ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          (∀ E : Set (Space d), E ⊆ D →
            Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E))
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
  have hkernelData := (Classical.choose_spec hRdata).2.2.2
  refine ⟨R, hR, hDB, htime, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  generalize hTeq : energyTriple hd0 s hs.1 hs.2 D hD = T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := by
    rw [← hTeq]
    rfl
  intro «λ» Λ K hK hlambda hΛ
  let A : MeasurableEnergyForm T :=
    hTeq ▸ kernelEnergyForm hd0 hs.1 hs.2 D hD hbD hK hlambda hΛ
  have hA : ∀ t v w, A.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
    subst T
    exact kernelEnergyForm_apply hd0 hs.1 hs.2 D hD hbD hK hlambda hΛ
  have henergyData := hkernelData T A hT
  let C_energy : ℝ := Classical.choose henergyData
  have hC_energy : 0 < C_energy := (Classical.choose_spec henergyData).1
  have hforData := (Classical.choose_spec henergyData).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN g hg
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) := 0
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hk : Integrable k (volume.restrict (Ioo a b)) :=
    integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) (volume.restrict (Ioo a b))
  have hsolution := hforData f hf hN F₀ k hk (hg.toLp g)
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hsolution
  have hw := Classical.choose_spec hsolution
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hw
  have hh := Classical.choose_spec hw
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hh
  have hp := Classical.choose_spec hh
  have hcont : ContinuousOn h (Icc a b) := hp.2.2.1
  have hcompat : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)) := hp.2.2.2.1
  have hinit : h a = hg.toLp g := hp.2.2.2.2.1
  have hpair := hp.2.2.2.2.2.1
  have heq := hp.2.2.2.2.2.2
  have hF : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (W.val.1 t)) +
        (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) + F W =
          ∫ z in Ioo a b ×ˢ D, f z * φ z := by
    intro W φ hW
    have hactual := hpair W φ hW
    refine ⟨hactual.1, ?_⟩
    calc
      _ = F W := mixedPublic_zero_extra_pairing T (volume.restrict (Ioo a b))
        (W.val.1 : ℝ → HsZero d s D) (F W)
      _ = _ := hactual.2
  have hpublic := mixedTensor_isWeakSolution_of_represented_source hd0 hs.1 hs.2
    hab D hD hbD T hT A K (le_trans hlambda.le hΛ) hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2) hA
    w h hcont hcompat F₀ k hk F f hf hF heq
  let u : SpaceTime d → ℝ := Classical.choose hpublic
  have hu := Classical.choose_spec hpublic
  have hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t := hu.2.2
  have hbound : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C_energy * (‖hg.toLp g‖ ^ 2 +
      (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
        (d : ℝ) * invExponent r - 2 * s * invExponent q) *
          (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) := by
    intro t ht
    simpa only [F₀, k, norm_zero, integral_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero] using hp.1.2 t ht
  refine ⟨u, h, hu.1, hu.2.1, hcont, hinit, hsections, hbound, ?_⟩
  intro E hED
  exact energyRepresentative_shiftedInitialTrace D hab u h hcont hsections g hg
    hinit.symm E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
