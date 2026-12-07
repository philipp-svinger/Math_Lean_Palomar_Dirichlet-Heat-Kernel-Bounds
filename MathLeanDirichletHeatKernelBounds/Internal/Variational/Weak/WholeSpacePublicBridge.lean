/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Local
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperExteriorTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpacetimeSourceNorm

/-! Physical public testing of a whole-space energy evolution, using only an
upper kernel bound. The continuous global trace fixes the literal sections. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private instance wholePublic_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance wholePublic_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance wholePublic_normedHsZero (d : ℕ) (s : ℝ) (D : Set (Space d)) :
    NormedAddCommGroup (HsZero d s D) := inferInstance

private instance wholePublic_innerHsZero (d : ℕ) (s : ℝ) (D : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s D) := inferInstance

private theorem wholeSpace_add_zeros (x y : ℝ) (hy : y = 0) : x = x + y + 0 := by
  linarith only [hy]

private theorem wholeSpace_mixedNorms {d : ℕ} {a b : ℝ}
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume : Measure (Space d)))
    (hh : ContinuousOn h (Icc a b))
    (hsections : ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
      hm.toLp (fun x => u (t, x)) = h t) :
    mixedLpNorm ∞ 2 (Ioo a b) univ u < ∞ ∧
      mixedLpNorm 2 2 (Ioo a b) univ u < ∞ := by
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hh.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hh).isBounded.exists_norm_le
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht))
  have he (q : ℝ≥0∞) : mixedLpNorm q 2 (Ioo a b) univ u =
      eLpNorm (fun t => ‖h t‖ₑ) q (volume.restrict (Ioo a b)) := by
    apply eLpNorm_congr_ae
    filter_upwards [] with t
    obtain ⟨hmt, heqt⟩ := hsections t
    rw [Measure.restrict_univ, ← heqt, Lp.eNorm_def,
      eLpNorm_congr_ae hmt.coeFn_toLp]
  have hmem (q : ℝ≥0∞) : MemLp h q (volume.restrict (Ioo a b)) :=
    MemLp.of_bound hm C hbnd
  have hn (q : ℝ≥0∞) : eLpNorm (fun t => ‖h t‖ₑ) q (volume.restrict (Ioo a b)) =
      eLpNorm h q (volume.restrict (Ioo a b)) := eLpNorm_eNorm h hm
  rw [he ∞, hn ∞, he 2, hn 2]
  exact ⟨(hmem ∞).eLpNorm_lt_top, (hmem 2).eLpNorm_lt_top⟩

private theorem wholeSpace_restricted_inner {d : ℕ} {s : ℝ}
    (D : Set (Space d)) (hD : MeasurableSet D)
    (z : Lp ℝ 2 (volume : Measure (Space d)))
    (zD : Lp ℝ 2 (volume.restrict D))
    (hz : (zD : Space d → ℝ) =ᵐ[volume.restrict D] z)
    (v : HsZero d s D) :
    ⟪zD, HsZero.toL2Domain s D v⟫_ℝ = ⟪z, Hs.toL2 s (v : Hs d s)⟫_ℝ := by
  have hv := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have hv0 : ∀ᵐ x ∂(volume : Measure (Space d)), x ∉ D →
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x = 0 :=
    (ae_restrict_iff' hD.compl).mp (HsZero.exterior_ae_zero s D v)
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
  calc
    _ = ∫ x in D, (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x * z x := by
      apply integral_congr_ae
      filter_upwards [hz, hv] with x hx hvx
      change (HsZero.toL2Domain s D v : Space d → ℝ) x * zD x = _
      rw [hx]
      exact congrArg (fun r : ℝ => r * z x) hvx
    _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [hv0] with x hx
      intro hxc
      rw [hx hxc, zero_mul])

/-- Global all-time sections of a continuous L² trace attain the prescribed
initial datum on every spatial subset from the right. -/
theorem wholeSpace_initialTrace_of_sections {d : ℕ} {a b : ℝ} (hab : a < b)
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume : Measure (Space d)))
    (hh : ContinuousOn h (Icc a b))
    (hsections : ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
      hm.toLp (fun x => u (t, x)) = h t)
    (g : Space d → ℝ) (hg : MemLp g 2 volume) (hinit : hg.toLp g = h a)
    (E : Set (Space d)) :
    Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E))
      (𝓝[>] a) (𝓝 0) := by
  have principle {μ : Measure (Space d)} (hμ : μ = volume.restrict univ) :
      ∀ (q : ℝ → Lp ℝ 2 μ), ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 μ,
          hm.toLp (fun x => u (t, x)) = q t) →
        ∀ (hg' : MemLp g 2 μ), hg'.toLp g = q a →
          Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
            (volume.restrict E)) (𝓝[>] a) (𝓝 0) := by
    subst μ
    intro q hq hsec hg' hi
    exact energyRepresentative_shiftedInitialTrace univ hab u q hq hsec
      g hg' hi E (subset_univ E)
  exact principle (μ := volume) Measure.restrict_univ.symm h hh
    (fun t _ => hsections t) hg hinit

/-- A global energy path satisfying the actual homogeneous kernel equation
has a literal local weak representative with the same continuous global L²
trace. Neither a lower kernel bound nor zero exterior data is required. -/
theorem wholeSpace_energyPath_with_public_pieces
    {d : ℕ} (hd : 0 < d) {s Λ a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (K : Kernel d) (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (U : Lp (Hs d s) 2 (volume.restrict (Ioo a b)))
    (G : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 (volume : Measure (Space d)))
    (hh : ContinuousOn h (Icc a b))
    (hcompat : h =ᵐ[volume.restrict (Ioo a b)] (fun t => Hs.toL2 s (U t)))
    (hderiv : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : Hs d s,
      -(∫ t in Ioo a b, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s v⟫_ℝ) =
        ∫ t in Ioo a b, η t * G t v)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : Hs d s,
      G t v + energyForm K t (Hs.toL2 s (U t)) (Hs.toL2 s v) = 0) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
        IsWeakSolution s K (Ioo a b) D u 0) ∧
      IsLocalWeakSolution s K (Ioo a b) univ u 0 := by
  have repExists := continuousL2_spacetime_representative
    (volume : Measure (Space d)) h hh
  let um : SpaceTime d → ℝ := Classical.choose repExists
  have repAfter := Classical.choose_spec repExists
  let u : SpaceTime d → ℝ := Classical.choose repAfter
  have repData := Classical.choose_spec repAfter
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) := by
    simpa only [spacetime_restrict_eq_prod, Measure.restrict_univ] using repData.2.2.1
  have hsections : ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
      hm.toLp (fun x => u (t, x)) = h t := repData.2.2.2
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x)) =ᵐ[volume] (Hs.toL2 s (U t)) := by
    filter_upwards [hcompat] with t ht
    obtain ⟨hm, hmEq⟩ := hsections t
    have hc := hm.coeFn_toLp
    rw [hmEq, ht] at hc
    exact hc.symm
  have henergy := energyRepresentative_integratedEnergy
    (fun t => (U : ℝ → Hs d s) t) (Lp.memLp U) u hum hrep
  have huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 henergy.1
  have hnorms := wholeSpace_mixedNorms u h hh hsections
  have tailExists := weightedTailNorm_spacetime_lintegral_bound_exists hd hs0
  have hutail := ((Classical.choose_spec tailExists).2
    (Ioo a b) measure_Ioo_lt_top u huL2).2
  have hpieces (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
      IsWeakSolution s K (Ioo a b) D u 0 := by
    let : NormedAddCommGroup (HsZero d s D) := inferInstance
    let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd s hs0 hs1 D hD
    have hL2D := huL2.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
    have hED : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ :=
      (lintegral_mono fun t => fractionalEnergy_mono s (fun x => u (t, x))
        (subset_univ D) Subset.rfl).trans_lt henergy.2
    have pieceNorm (q : ℝ≥0∞) (hq : mixedLpNorm q 2 (Ioo a b) univ u < ∞) :
        mixedLpNorm q 2 (Ioo a b) D u < ∞ := by
      have he := hum.ae_eq_mk
      have heD := ae_restrict_of_ae_restrict_of_subset
        (prod_mono_right (subset_univ D)) he
      calc
        _ = mixedLpNorm q 2 (Ioo a b) D (hum.mk u) :=
          mixedLpNorm_congr_ae q 2 (Ioo a b) D heD
        _ ≤ mixedLpNorm q 2 (Ioo a b) univ (hum.mk u) :=
          mixedLpNorm_mono_space_two q (Ioo a b) (subset_univ D) _ hum.measurable_mk
        _ = mixedLpNorm q 2 (Ioo a b) univ u :=
          mixedLpNorm_congr_ae q 2 (Ioo a b) univ he.symm
        _ < ∞ := hq
    have sectionExists := spacetimeL2_domainSections_norm hD.measurableSet hL2D
    let UD : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) :=
      Classical.choose sectionExists
    have hUD := (Classical.choose_spec sectionExists).1
    have actionExists := interactionLift_timeFunctional_upper hΛ hKm hK
      (Ioo a b) D hD.measurableSet u hum hL2D hED
    let B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
      Classical.choose actionExists
    have actionAfter := Classical.choose_spec actionExists
    have actionData := Classical.choose_spec actionAfter
    have hB := actionData.2.2.1.mono (fun _ ht => ht.1)
    refine pivotTensor_isWeakSolution_of_represented_source hd hs0 hs1 hab D hD hbD
      T rfl K hΛ hKm hK UD B 0 (fun _ => 0)
      (integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) (volume.restrict (Ioo a b)))
      0 u 0 hum aestronglyMeasurable_zero (pieceNorm ∞ hnorms.1)
      (pieceNorm 2 hnorms.2) hED hutail hUD hB ?_ ?_
    · intro W φ hW
      have hz : (∫ t in Ioo a b,
          (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t
            (W.val.1 t)) = 0 := by
        calc
          _ = ∫ t in Ioo a b, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ)
              (p := 2) (μ := volume.restrict (Ioo a b))] with t ht
            exact congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L (W.val.1 t)) ht
          _ = 0 := integral_zero _ _
      constructor
      · simp only [Pi.zero_apply, zero_mul, integrable_fun_zero]
      · simp only [hz, HilbertTriple.pivot_apply, inner_zero_left,
          _root_.zero_apply, Pi.zero_apply, zero_mul, integral_zero,
          add_zero]
    · intro η hη hc hsupport v
      have hleft : (∫ t in Ioo a b, deriv η t * T.pivot (UD t) v) =
          ∫ t in Ioo a b, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s (v : Hs d s)⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hUD, hrep] with t hdt hrt
        have hz := hdt.trans (ae_restrict_of_ae hrt)
        exact congrArg (fun r : ℝ => deriv η t * r)
          (wholeSpace_restricted_inner D hD.measurableSet (Hs.toL2 s (U t)) (UD t) hz v)
      have hright : (∫ t in Ioo a b, η t * G t (v : Hs d s)) =
          ∫ t in Ioo a b, η t *
            ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) - B) t v := by
        apply integral_congr_ae
        filter_upwards [heq, hB, hrep, Lp.coeFn_sub
          (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) B,
          Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
            (μ := volume.restrict (Ioo a b))] with t het hbt hrt hsub hz
        have hp := energyForm_congr_ae K t hrt (EventuallyEq.rfl
          : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] _)
        have he : G t (v : Hs d s) + B t v = 0 := by
          calc
            _ = G t (v : Hs d s) + energyForm K t (fun x => u (t, x))
                (Hs.toL2 s (v : Hs d s)) :=
              congrArg (fun r : ℝ => G t (v : Hs d s) + r) (hbt v)
            _ = G t (v : Hs d s) + energyForm K t (Hs.toL2 s (U t))
                (Hs.toL2 s (v : Hs d s)) :=
              congrArg (fun r : ℝ => G t (v : Hs d s) + r) hp
            _ = 0 := het (v : Hs d s)
        have hzv :
            (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t v = 0 :=
          congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hz
        have hfun :
            (((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) - B) t) v =
              -(B t v) := by
          calc
            _ = ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
                (volume.restrict (Ioo a b))) t - B t) v :=
              congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hsub
            _ = (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
                (volume.restrict (Ioo a b))) t v - B t v := rfl
            _ = -(B t v) :=
              (congrArg (fun r : ℝ => r - B t v) hzv).trans (zero_sub _)
        exact (congrArg (fun r : ℝ => η t * r) (by linarith only [he])).trans
          (congrArg (fun r : ℝ => η t * r) hfun.symm)
      have hzero : (∫ t in Ioo a b, η t * T.pivot (0 : Lp ℝ 2
          (volume.restrict D)) v) = 0 := by
        simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
      calc
        _ = -(∫ t in Ioo a b, deriv η t *
            ⟪Hs.toL2 s (U t), Hs.toL2 s (v : Hs d s)⟫_ℝ) :=
          congrArg (fun r : ℝ => -r) hleft
        _ = ∫ t in Ioo a b, η t * G t (v : Hs d s) :=
          hderiv η hη hc hsupport (v : Hs d s)
        _ = ∫ t in Ioo a b, η t *
            ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
              (volume.restrict (Ioo a b))) - B) t v := hright
        _ = _ := wholeSpace_add_zeros _ _ hzero
  refine ⟨u, hum, hsections, henergy.2, hpieces, isOpen_Ioo, isOpen_univ, ?_⟩
  intro c e hce hinterval D hD hbD hDU
  have hsub : Ioo c e ⊆ Ioo a b := Ioo_subset_Icc_self.trans hinterval
  exact IsWeakSolution.restrict s K (Ioo a b) (Ioo c e) D D u 0
    (hpieces D hD hbD) isOpen_Ioo hsub hD Subset.rfl

/-- A whole-space energy path supplies the local weak solution on all
proper time subintervals and bounded spatial pieces. -/
theorem wholeSpace_energyPath_localWeak_representative
    {d : ℕ} (hd : 0 < d) {s Λ a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (K : Kernel d) (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (U : Lp (Hs d s) 2 (volume.restrict (Ioo a b)))
    (G : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 (volume : Measure (Space d)))
    (hh : ContinuousOn h (Icc a b))
    (hcompat : h =ᵐ[volume.restrict (Ioo a b)] (fun t => Hs.toL2 s (U t)))
    (hderiv : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : Hs d s,
      -(∫ t in Ioo a b, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s v⟫_ℝ) =
        ∫ t in Ioo a b, η t * G t v)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : Hs d s,
      G t v + energyForm K t (Hs.toL2 s (U t)) (Hs.toL2 s v) = 0) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      IsLocalWeakSolution s K (Ioo a b) univ u 0 := by
  obtain ⟨u, hum, hSec, hEnergy, _, hLocal⟩ := wholeSpace_energyPath_with_public_pieces
    hd hs0 hs1 hab K hΛ hKm hK U G h hh hcompat hderiv heq
  exact ⟨u, hum, hSec, hEnergy, hLocal⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
