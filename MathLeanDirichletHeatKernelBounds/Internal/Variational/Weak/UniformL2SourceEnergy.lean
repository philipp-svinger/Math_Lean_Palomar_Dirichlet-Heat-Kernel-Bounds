/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelBallCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpacetimeSourceNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! A ball-uniform quantitative energy estimate for actual product-L² sources. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private instance uniformL2_normedSpaceZero (d : ℕ) (s : ℝ) (D : Set (Space d)) :
    NormedSpace ℝ (HsZero d s D) := inferInstance

private instance uniformL2_normedSpaceDual (d : ℕ) (s : ℝ) (D : Set (Space d)) :
    NormedSpace ℝ (HsZero d s D →L[ℝ] ℝ) := inferInstance

open scoped ContDiff in
private theorem coercive_zero_initial_exists_open_energy
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (hω : A.ω = 0) :
    ∃ (U : Lp V 2 (volume.restrict (Ioo a b)))
      (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h : ℝ → H),
      HasEnergyTimeDerivative T (Ioo a b) U G ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
        G t v + A.form t (U t) v = F t v) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (U t)) ∧
      h a = 0 ∧
      (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ A.α⁻¹ * ‖F‖ ^ 2) ∧
      A.α * ‖U‖ ^ 2 ≤ A.α⁻¹ * ‖F‖ ^ 2 := by
  have hex : ∀ F₀ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
      ∃ U : Lp V 2 (timeAverageMeasure a b),
        ∃ G : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b), ∃ h : ℝ → H,
          (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
            tsupport η ⊆ Ioo a b → ∀ v : V,
              -(∫ t, deriv η t * T.pivot (T.inclusion (U t)) v
                ∂timeAverageMeasure a b) =
                ∫ t, η t * G t v ∂timeAverageMeasure a b) ∧
          (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V,
            G t v + A.form t (U t) v = F₀ t v) ∧
          ContinuousOn h (Icc a b) ∧
          h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (U t)) ∧ h a = 0 ∧
          (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ A.α⁻¹ * ‖F₀‖ ^ 2) ∧
          A.α * ‖U‖ ^ 2 ≤ A.α⁻¹ * ‖F₀‖ ^ 2 := by
    intro F₀
    obtain ⟨U, G, h, hsol⟩ := coercive_parabolic_exists T A hab F₀ (0 : H) hω
    have henergy := parabolic_energy_bound hab hω hsol
    refine ⟨U, G, h, hsol.1, hsol.equation_ae, hsol.2.2.1,
      hsol.2.2.2.1, hsol.2.2.2.2, ?_, ?_⟩
    · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using henergy.1
    · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using henergy.2
  rw [timeAverageMeasure_eq_open a b] at hex
  exact hex F

/-- Keep the form opaque while constructing the public representative of its
actual zero-initial energy path. The instance binders follow PublicBridge's
canonical order, before the triple and all dependent paths. -/
private theorem coercive_kernel_source_public_energy
    {d : ℕ} (hd : 0 < d) {s upper a b : ℝ}
    (hs0 : 0 < s) (_hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (K : Kernel d) (_hupper : 0 ≤ upper)
      (_hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
      (_hK : ∀ t x y, x ≠ y →
        K t x y ≤ ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
      (A : MeasurableEnergyForm T) (_hω : A.ω = 0)
      (_hA : ∀ t (v z : HsZero d s D), A.form t v z =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (f : SpaceTime d → ℝ)
      (_hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)))
      (_hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        F t v = ∫ x in D, f (t, x) * (T.inclusion v) x),
      ∃ (w : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
        IsWeakSolution s K (Ioo a b) D w f ∧
        (∀ t x, x ∉ D → w (t, x) = 0) ∧
        ContinuousOn H (Icc a b) ∧ H a = 0 ∧
        (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => w (t, x)) = H t) ∧
        (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        (∀ t ∈ Icc a b, ‖H t‖ ^ 2 ≤ A.α⁻¹ * ‖F‖ ^ 2) ∧
        (∫⁻ t in Ioo a b,
          fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
            (A.α⁻¹ * A.α⁻¹) * ‖F‖ ^ 2 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT K hupper hKm hK A hω hA F f hf hF
  have solutionExists := coercive_zero_initial_exists_open_energy T A hab F hω
  refine solutionExists.elim ?_
  intro U derivativeExists
  refine derivativeExists.elim ?_
  intro G traceExists
  refine traceExists.elim ?_
  intro H solutionData
  have hderiv := solutionData.1
  have heq := solutionData.2.1
  have hcont := solutionData.2.2.1
  have hae := solutionData.2.2.2.1
  have hinit := solutionData.2.2.2.2.1
  have htraceBound := solutionData.2.2.2.2.2.1
  have henergyBound := solutionData.2.2.2.2.2.2
  -- This packaging is used only by the public bridge. Quantitative estimates
  -- below retain the fresh raw path U rather than projections of this subtype.
  let p : energyTimeSubmodule T a b := ⟨(U, G), hderiv⟩
  have heq' := heq.mono fun τ hτ v =>
    (congrArg (fun y : ℝ => G τ v + y)
      (hA τ (U τ) v).symm).trans (hτ v)
  have publicExists := energySolution_isWeakSolution (by positivity) hab D hD hbD
    T hT K hupper hKm hK p F f hf hF heq' H hcont hae
  refine publicExists.elim ?_
  intro w publicData
  have hwzero := publicData.2.1
  have hsections := publicData.2.2
  have hcompat : H =ᵐ[volume.restrict (Ioo a b)]
      (fun τ => HsZero.toL2Domain s D (U τ)) := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hae
  have hrepresentative := energyRepresentative_ae_energySections
    D hD.measurableSet (fun τ => (U : ℝ → HsZero d s D) τ)
    w H hcompat hwzero hsections
  have hpathEnergy := energyPath_integratedEnergy_le
    (fun τ => (U : ℝ → HsZero d s D) τ) (Lp.memLp U) w
    (hrepresentative.mono fun _ ht => ht.symm)
  have hfullEnergy :
      (∫⁻ τ in Ioo a b, fractionalEnergy s univ univ (fun x => w (τ, x))) ≤
        ENNReal.ofReal (‖U‖ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal
          (∫ τ in Ioo a b, ‖(U : ℝ → HsZero d s D) τ‖ ^ 2) := hpathEnergy
      _ = ENNReal.ofReal (‖U‖ ^ 2) :=
        congrArg ENNReal.ofReal (energyLp_integral_norm_sq (V := HsZero d s D) U)
  have hfinite := lt_of_le_of_lt hfullEnergy ENNReal.ofReal_lt_top
  have hfullEnergyReal :
      (∫⁻ τ in Ioo a b,
        fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤ ‖U‖ ^ 2 := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfullEnergy).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  have hPathBound : ‖U‖ ^ 2 ≤ (A.α⁻¹ * A.α⁻¹) * ‖F‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left henergyBound
      (inv_nonneg.mpr A.α_pos.le)
    calc
      ‖U‖ ^ 2 = A.α⁻¹ * (A.α * ‖U‖ ^ 2) := by
        exact (inv_mul_cancel_left₀ (ne_of_gt A.α_pos) (‖U‖ ^ 2)).symm
      _ ≤ A.α⁻¹ * (A.α⁻¹ * ‖F‖ ^ 2) := hmul
      _ = (A.α⁻¹ * A.α⁻¹) * ‖F‖ ^ 2 := (mul_assoc _ _ _).symm
  exact ⟨w, H, publicData.1, hwzero, hcont, hinit, hsections,
    hfinite, htraceBound, hfullEnergyReal.trans hPathBound⟩

/-- A product-L² source on a bounded zero-exterior domain has an actual public
weak solution whose trace and full fractional energy obey one constant chosen
before the center, domain, kernel upper bound, time interval, and source. -/
theorem uniform_l2_source_weak_solution_energy_bound {d : ℕ}
    (hd : 0 < d) {s R lower : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hR : 0 < R) (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (D : Set (Space d)), IsOpen D →
        D ⊆ Metric.ball x₀ R →
        ∀ (upper : ℝ) (K : Kernel d), lower ≤ upper →
          IsEllipticKernel s lower upper K →
          ∀ (a b : ℝ), a < b →
            ∀ (f : SpaceTime d → ℝ),
              MemLp f 2 ((volume : Measure (SpaceTime d)).restrict
                (Ioo a b ×ˢ D)) →
              ∃ (w : SpaceTime d → ℝ)
                (h : ℝ → Lp ℝ 2 (volume.restrict D)),
                  IsWeakSolution s K (Ioo a b) D w f ∧
                  (∀ t x, x ∉ D → w (t, x) = 0) ∧
                  ContinuousOn h (Icc a b) ∧
                  h a = 0 ∧
                  (∀ t ∈ Icc a b,
                    ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
                      hm.toLp (fun x => w (t, x)) = h t) ∧
                  (∫⁻ t in Ioo a b,
                    fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
                  ∀ t ∈ Icc a b,
                    ‖h t‖ ^ 2 +
                      (∫⁻ τ in Ioo a b,
                        fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤
                      C * (eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict
                        (Ioo a b ×ˢ D))).toReal ^ 2 := by
  obtain ⟨c, hc, hcoercive⟩ :=
    kernel_uniform_coercivity_on_ball hd hs hR hlower
  refine ⟨c⁻¹ + c⁻¹ * c⁻¹, by positivity, ?_⟩
  intro x₀ D hD hDB upper K hupper hK a b hab f hf
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset hDB
  generalize hTeq : energyTriple hd s hs hs1 D hD = T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := by
    rw [← hTeq]
    rfl
  let A : MeasurableEnergyForm T := {
    form := fun τ => kernelBilin hd hK hlower hupper D τ
    M := upper / 2
    α := c
    ω := 0
    M_nonneg := div_nonneg (le_trans hlower.le hupper) (by norm_num)
    α_pos := hc
    ω_nonneg := le_rfl
    bound := by
      intro τ v z
      simpa only [kernelBilin_apply, hsEnergyForm, Submodule.norm_coe] using
        hsEnergyForm_norm_bound hd hK hlower hupper τ (v : Hs d s) (z : Hs d s)
    measurable := measurable_kernelBilin_time hd hK hlower hupper D
    garding := by
      intro τ v
      simpa only [zero_mul, sub_zero] using
        hcoercive x₀ D hD hDB upper K hupper hK τ v
  }
  have hA : ∀ τ (v z : HsZero d s D),
      A.form τ v z =
        energyForm K τ (Hs.toL2 s (v : Hs d s))
          (Hs.toL2 s (z : Hs d s)) := by
    intro τ v z
    exact kernelBilin_apply hd hK hlower hupper D τ v z
  have hInclusionNorm : ‖T.inclusion‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simpa only [hT, HsZero.toL2DomainCLM_apply, one_mul] using
      HsZero.norm_toL2Domain_le s D v
  have hPivotNorm : ‖T.pivotCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    calc
      ‖T.pivotCLM z‖ ≤ ‖T.inclusion‖ * ‖z‖ := T.norm_pivotCLM_apply_le z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hInclusionNorm (norm_nonneg _)
  obtain ⟨F, hFrep, hFbound⟩ :=
    spacetimeL2_pivotForcing_norm T hD.measurableSet hf
  let N : ℝ := (eLpNorm f 2
    ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D))).toReal
  have hN : 0 ≤ N := by
    dsimp [N]
    exact ENNReal.toReal_nonneg
  have hFnorm : ‖F‖ ≤ N := by
    calc
      ‖F‖ ≤ ‖T.pivotCLM‖ *
          (eLpNorm f 2
            ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D))).toReal := hFbound
      _ ≤ 1 * N := by
        exact mul_le_mul_of_nonneg_right hPivotNorm hN
      _ = N := one_mul _
  have hFsq : ‖F‖ ^ 2 ≤ N ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg F) hN).2 hFnorm
  have publicEnergyExists := coercive_kernel_source_public_energy hd hs hs1 hab D hD hbD
    T hT K (hlower.le.trans hupper) hK.1
    (fun τ x y hxy => (hK.2.2 τ x y hxy).2) A rfl hA F f hf hFrep
  refine publicEnergyExists.elim ?_
  intro w afterW
  refine afterW.elim ?_
  intro H data
  have hw := data.1
  have hwzero := data.2.1
  have hcont := data.2.2.1
  have hinit := data.2.2.2.1
  have hsections := data.2.2.2.2.1
  have hfinite := data.2.2.2.2.2.1
  have htraceBound := data.2.2.2.2.2.2.1
  have henergyBound := data.2.2.2.2.2.2.2
  have hPathBoundSource :
      (∫⁻ τ in Ioo a b,
        fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤
          (c⁻¹ * c⁻¹) * N ^ 2 :=
    henergyBound.trans (mul_le_mul_of_nonneg_left hFsq
      (mul_nonneg (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hc.le)))
  have htraceSource (t : ℝ) (ht : t ∈ Icc a b) :
      ‖H t‖ ^ 2 ≤ c⁻¹ * N ^ 2 := by
    exact (htraceBound t ht).trans
      (mul_le_mul_of_nonneg_left hFsq (inv_nonneg.mpr hc.le))
  refine ⟨w, H, hw, hwzero, hcont, hinit, hsections, hfinite, ?_⟩
  intro t ht
  calc
    ‖H t‖ ^ 2 +
        (∫⁻ τ in Ioo a b,
          fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤
        c⁻¹ * N ^ 2 + (c⁻¹ * c⁻¹) * N ^ 2 :=
      add_le_add (htraceSource t ht) hPathBoundSource
    _ = (c⁻¹ + c⁻¹ * c⁻¹) * N ^ 2 := by ring
    _ = (c⁻¹ + c⁻¹ * c⁻¹) *
        (eLpNorm f 2
          ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D))).toReal ^ 2 := by
      rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational
