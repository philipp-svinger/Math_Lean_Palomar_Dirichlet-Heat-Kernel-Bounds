/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTranslation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Topology.MetricSpace.Thickening

/-! Mollification of the Gagliardo graph by compactly supported smooth kernels. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Metric Set
open ContinuousLinearMap
open scoped Convolution ContDiff Pointwise Topology

variable {d : ℕ}

/-- Continuous first projection of the Gagliardo graph. -/
def Hs.toL2L (s : ℝ) : Hs d s →L[ℝ]
    Lp ℝ 2 (volume : MeasureTheory.Measure (Space d)) :=
  (WithLp.fstL 2 ℝ _ _).comp (hsGraph d s).subtypeL

theorem Hs.toL2L_apply (s : ℝ) (u : Hs d s) :
    Hs.toL2L s u = Hs.toL2 s u := rfl

/-- Continuous second projection of the Gagliardo graph. -/
def Hs.toDifferenceL (s : ℝ) : Hs d s →L[ℝ]
    Lp ℝ 2 (volume : MeasureTheory.Measure (Space d × Space d)) :=
  (WithLp.sndL 2 ℝ _ _).comp (hsGraph d s).subtypeL

theorem Hs.toDifferenceL_apply (s : ℝ) (u : Hs d s) :
    Hs.toDifferenceL s u = u.val.snd := rfl

/-- A nonnegative smooth bump of unit mass, supported in the radius `ε` ball. -/
def hsMollifier (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Space d) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- The concrete convolution kernel. -/
def hsMollifierKernel (ε : ℝ) (hε : 0 < ε) : Space d → ℝ :=
  (hsMollifier (d := d) ε hε).normed (volume : MeasureTheory.Measure (Space d))

theorem hsMollifierKernel_nonneg (ε : ℝ) (hε : 0 < ε) (x : Space d) :
    0 ≤ hsMollifierKernel (d := d) ε hε x :=
  (hsMollifier (d := d) ε hε).nonneg_normed x

theorem hsMollifierKernel_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable (hsMollifierKernel (d := d) ε hε) volume :=
  (hsMollifier (d := d) ε hε).integrable_normed

theorem hsMollifierKernel_integral (ε : ℝ) (hε : 0 < ε) :
    ∫ x : Space d, hsMollifierKernel ε hε x = 1 :=
  (hsMollifier (d := d) ε hε).integral_normed

theorem hsMollifierKernel_support (ε : ℝ) (hε : 0 < ε) :
    Function.support (hsMollifierKernel (d := d) ε hε) = ball 0 ε :=
  (hsMollifier (d := d) ε hε).support_normed_eq

theorem hsMollifierKernel_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (hsMollifierKernel (d := d) ε hε) :=
  (hsMollifier (d := d) ε hε).contDiff_normed

theorem hsMollifierKernel_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (hsMollifierKernel (d := d) ε hε) :=
  (hsMollifier (d := d) ε hε).hasCompactSupport_normed

/-- The pointwise convolution, with the scale carried by a proof of positivity. -/
def hsMollify (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ) : Space d → ℝ :=
  hsMollifierKernel ε hε ⋆[lsmul ℝ ℝ, volume] v

/-- Convolution depends only on the almost-everywhere class of the input. -/
theorem hsMollify_congr_ae (ε : ℝ) (hε : 0 < ε)
    {v w : Space d → ℝ} (hvw : v =ᵐ[volume] w) :
    hsMollify ε hε v = hsMollify ε hε w := by
  exact convolution_congr (lsmul ℝ ℝ)
    (ae_eq_refl (hsMollifierKernel ε hε)) hvw

theorem hsMollify_smooth (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ)
    (hv : MemHs s v) : ContDiff ℝ ∞ (hsMollify ε hε v) := by
  exact (hsMollifierKernel_compact ε hε).contDiff_convolution_left
    (lsmul ℝ ℝ) (hsMollifierKernel_smooth ε hε)
    (hv.1.locallyIntegrable (by norm_num))

theorem hsMollify_support (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ) :
    Function.support (hsMollify ε hε v) ⊆ ball 0 ε + Function.support v := by
  simpa only [hsMollify, hsMollifierKernel_support] using
    (support_convolution_subset (lsmul ℝ ℝ)
      (f := hsMollifierKernel ε hε) (g := v)
      (μ := (volume : MeasureTheory.Measure (Space d))))

/-- Compactly supported data have compactly supported smooth convolutions. -/
theorem hsMollify_compact (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ)
    (hv : HasCompactSupport v) : HasCompactSupport (hsMollify ε hε v) := by
  exact (hsMollifierKernel_compact ε hε).convolution (lsmul ℝ ℝ) hv

/-- Smooth compact convolution has finite Gagliardo energy for the intended range of `s`. -/
theorem hsMollify_memHs_of_compact (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v) :
    MemHs s (hsMollify ε hε v) :=
  memHs_of_contDiff_compact hd hs hs1 _
    (hsMollify_smooth ε hε v hv) (hsMollify_compact ε hε v hvc)

/-- Compactly supported finite-energy data are integrable on the whole space. -/
theorem MemHs.integrable_of_compact (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v) : Integrable v volume := by
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport v)).mp
  exact (hv.1.locallyIntegrable (by norm_num)).integrableOn_isCompact hvc

/-- The scalar kernel used in compact-data convolution is integrable on the product space. -/
theorem hsMollify_integrable_prod (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    Integrable (fun p : Space d × Space d =>
      hsMollifierKernel ε hε p.2 * v (p.1 - p.2))
      ((volume : Measure (Space d)).prod volume) := by
  simpa only [lsmul_apply, smul_eq_mul] using
    (hsMollifierKernel_integrable ε hε).convolution_integrand
      (lsmul ℝ ℝ) (hv.integrable_of_compact s v hvc)

/-- Compact-data convolution is integrable, with Fubini available in either order. -/
theorem hsMollify_integrable (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    Integrable (hsMollify ε hε v) volume := by
  convert (hsMollify_integrable_prod s ε hε v hv hvc).integral_prod_left using 1
  ext x
  simp only [hsMollify, convolution_def, lsmul_apply, smul_eq_mul]

theorem hsMollify_integral_swap (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    ∫ x : Space d, hsMollify ε hε v x =
      ∫ h : Space d, ∫ x : Space d,
        hsMollifierKernel ε hε h * v (x - h) := by
  let F : Space d × Space d → ℝ := fun p =>
    hsMollifierKernel ε hε p.2 * v (p.1 - p.2)
  have hF : Integrable F ((volume : Measure (Space d)).prod volume) :=
    hsMollify_integrable_prod s ε hε v hv hvc
  calc
    ∫ x : Space d, hsMollify ε hε v x =
        ∫ x : Space d, ∫ h : Space d, F (x, h) := by
          simp only [F, hsMollify, convolution_def, lsmul_apply, smul_eq_mul]
    _ = ∫ p : Space d × Space d, F p ∂(volume : Measure (Space d)).prod volume :=
      (integral_prod F hF).symm
    _ = ∫ h : Space d, ∫ x : Space d, F (x, h) := integral_prod_symm F hF
    _ = _ := rfl

/-- The concrete convolution preserves the mass of compact finite-energy data. -/
theorem hsMollify_integral_eq (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    ∫ x : Space d, hsMollify ε hε v x = ∫ x : Space d, v x := by
  rw [hsMollify_integral_swap s ε hε v hv hvc]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  rw [integral_mul_const, hsMollifierKernel_integral, one_mul]

/-- The support stays inside any prescribed enlargement containing the radius buffer. -/
theorem hsMollify_support_buffer (ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (K U : Set (Space d))
    (hv : Function.support v ⊆ K)
    (hbuffer : ball 0 ε + K ⊆ U) :
    Function.support (hsMollify ε hε v) ⊆ U := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hsMollify_support ε hε v hx
  exact hbuffer ⟨a, ha, b, hv hb, rfl⟩

/-- A compact input support admits a uniform range of mollifier radii inside
    any prescribed open enlargement. -/
theorem hsMollify_support_in_open (v : Space d → ℝ)
    (hvc : HasCompactSupport v) (U : Set (Space d)) (hU : IsOpen U)
    (hsubset : tsupport v ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < δ →
      Function.support (hsMollify ε hε v) ⊆ U := by
  obtain ⟨δ, hδ, hthick⟩ :=
    hvc.exists_thickening_subset_open hU hsubset
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ
  apply (hsMollify_support ε hε v).trans
  rintro x ⟨a, ha, b, hb, rfl⟩
  apply hthick
  apply (ball_subset_thickening (subset_tsupport v hb) δ)
  have hanorm : ‖a‖ < ε := by simpa only [mem_ball_zero_iff] using ha
  have hdist : dist (a + b) b = ‖a‖ := by
    rw [dist_eq_norm]
    congr 1
    abel
  exact (Metric.mem_ball.mpr (by rw [hdist]; exact hanorm.trans hεδ))

/-- The concrete convolution at positive radius, extended by the identity elsewhere. -/
def hsMollifyAt (ε : ℝ) (v : Space d → ℝ) : Space d → ℝ :=
  if hε : 0 < ε then hsMollify ε hε v else v

/-- Concrete mollification converges pointwise almost everywhere as the radius shrinks. -/
theorem hsMollifyAt_tendsto_ae (v : Space d → ℝ) (hv : MemHs s v) :
    ∀ᵐ x : Space d ∂volume,
      Tendsto (fun ε : ℝ => hsMollifyAt ε v x) (𝓝[>] 0) (𝓝 (v x)) := by
  let φ : ℝ → ContDiffBump (0 : Space d) :=
    fun ε => if hε : 0 < ε then hsMollifier ε hε else hsMollifier 1 one_pos
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hrout : Tendsto (fun ε => (φ ε).rOut) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : (fun ε => (φ ε).rOut) =ᶠ[𝓝[>] (0 : ℝ)] id := by
      filter_upwards [hpos] with ε hε
      simp [φ, hsMollifier, hε]
    exact ((tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0)).mono_right inf_le_left).congr' heq.symm
  have hratio : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (φ ε).rOut ≤ 2 * (φ ε).rIn := by
    filter_upwards [hpos] with ε hε
    simp [φ, hsMollifier, hε]
    ring_nf
    exact le_refl ε
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : MeasureTheory.Measure (Space d))) (φ := φ)
    (K := 2) hrout hratio (hv.1.locallyIntegrable (by norm_num))
  filter_upwards [hae] with x hx
  apply hx.congr' ?_
  filter_upwards [hpos] with ε hε
  simp [φ, hsMollifyAt, hsMollify, hsMollifierKernel, hε]

/-- The graph-valued translation average is Bochner integrable. -/
theorem hsMollifyGraph_integrable (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) :
    Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • Hs.translate s (-h) u) volume := by
  have hcont : Continuous (fun h : Space d => Hs.translate s (-h) u) :=
    (Hs.continuous_translate s u).comp continuous_neg
  apply (hsMollifierKernel_integrable ε hε).smul_bdd ‖u‖
    hcont.aestronglyMeasurable
  filter_upwards with h
  simpa only [Hs.norm_translate] using
    (le_refl ‖u‖)

/-- A normalized Hˢ translation average, defined after Bochner integrability is proved. -/
def hsMollifyGraph (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) : Hs d s :=
  ∫ h : Space d, hsMollifierKernel ε hε h • Hs.translate s (-h) u

theorem hsMollifyGraph_toL2 (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) :
    Hs.toL2 s (hsMollifyGraph s ε hε u) =
      ∫ h : Space d,
        hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u) := by
  calc
    Hs.toL2 s (hsMollifyGraph s ε hε u) =
        Hs.toL2L s (∫ h : Space d,
          hsMollifierKernel ε hε h • Hs.translate s (-h) u) := rfl
    _ = ∫ h : Space d,
        Hs.toL2L s (hsMollifierKernel ε hε h • Hs.translate s (-h) u) :=
      ((Hs.toL2L s).integral_comp_comm (hsMollifyGraph_integrable s ε hε u)).symm
    _ = _ := rfl

/-- On a finite-measure test set, the first component of the graph average
    can be evaluated by integrating the scalar pairings of its translates. -/
theorem hsMollifyGraph_setIntegral (s ε : ℝ) (hε : 0 < ε) (u : Hs d s)
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hAfin : (volume : Measure (Space d)) A ≠ (⊤ : ENNReal)) :
    ∫ x in A, (Hs.toL2 s (hsMollifyGraph s ε hε u) : Space d → ℝ) x =
      ∫ h : Space d, hsMollifierKernel ε hε h *
        ∫ x in A, (Hs.toL2 s (Hs.translate s (-h) u) : Space d → ℝ) x := by
  let e : Lp ℝ 2 (volume : Measure (Space d)) :=
    indicatorConstLp 2 hA hAfin (1 : ℝ)
  have hInt : Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u)) volume := by
    have ht := (Hs.toL2L s).integrable_comp (hsMollifyGraph_integrable s ε hε u)
    simpa only [map_smul, Hs.toL2L_apply] using ht
  calc
    _ = inner ℝ e (Hs.toL2 s (hsMollifyGraph s ε hε u)) :=
      (L2.inner_indicatorConstLp_one hA hAfin _).symm
    _ = ∫ h : Space d, inner ℝ e
          (hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u)) := by
      rw [hsMollifyGraph_toL2]
      exact ((innerSL ℝ e).integral_comp_comm hInt).symm
    _ = _ := by
      congr 1
      funext h
      rw [real_inner_smul_right, L2.inner_indicatorConstLp_one]

/-- Fubini identifies the local integrals of compact-data convolution with
    those of its translated inputs. -/
theorem hsMollify_setIntegral_swap (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v)
    (A : Set (Space d)) :
    ∫ x in A, hsMollify ε hε v x =
      ∫ h : Space d, hsMollifierKernel ε hε h *
        ∫ x in A, v (x - h) := by
  let F : Space d × Space d → ℝ := fun p =>
    hsMollifierKernel ε hε p.2 * v (p.1 - p.2)
  have hF : Integrable F ((volume : Measure (Space d)).prod volume) :=
    hsMollify_integrable_prod s ε hε v hv hvc
  have hFA : Integrable F (((volume : Measure (Space d)).restrict A).prod volume) :=
    hF.mono_measure (Measure.prod_mono (Measure.restrict_le_self) le_rfl)
  calc
    ∫ x in A, hsMollify ε hε v x =
        ∫ x in A, ∫ h : Space d, F (x, h) := by
          simp only [F, hsMollify, convolution_def, lsmul_apply, smul_eq_mul]
    _ = ∫ h : Space d, ∫ x in A, F (x, h) :=
      (integral_prod F hFA).symm.trans (integral_prod_symm F hFA)
    _ = _ := by simp only [F, ← integral_const_mul]

/-- The scalar Fubini formula only needs L¹ input. -/
theorem hsMollify_setIntegral_swap_of_integrable (ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : Integrable v volume) (A : Set (Space d)) :
    ∫ x in A, hsMollify ε hε v x =
      ∫ h : Space d, hsMollifierKernel ε hε h *
        ∫ x in A, v (x - h) := by
  let F : Space d × Space d → ℝ := fun p =>
    hsMollifierKernel ε hε p.2 * v (p.1 - p.2)
  have hF : Integrable F ((volume : Measure (Space d)).prod volume) := by
    simpa only [F, lsmul_apply, smul_eq_mul] using
      (hsMollifierKernel_integrable ε hε).convolution_integrand (lsmul ℝ ℝ) hv
  have hFA : Integrable F (((volume : Measure (Space d)).restrict A).prod volume) :=
    hF.mono_measure (Measure.prod_mono (Measure.restrict_le_self) le_rfl)
  calc
    ∫ x in A, hsMollify ε hε v x =
        ∫ x in A, ∫ h : Space d, F (x, h) := by
          simp only [F, hsMollify, convolution_def, lsmul_apply, smul_eq_mul]
    _ = ∫ h : Space d, ∫ x in A, F (x, h) :=
      (integral_prod F hFA).symm.trans (integral_prod_symm F hFA)
    _ = _ := by simp only [F, ← integral_const_mul]

/-- On a compact test set, the convolution only samples the input in one
    finite ball, so the L¹ Fubini formula applies to any Hˢ input. -/
theorem hsMollify_setIntegral_swap_of_memHs (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v)
    (A : Set (Space d)) (hA : IsCompact A) :
    ∫ x in A, hsMollify ε hε v x =
      ∫ h : Space d, hsMollifierKernel ε hε h *
        ∫ x in A, v (x - h) := by
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall (0 : Space d)
  let M : ℝ := r + ε + 1
  let w : Space d → ℝ := (closedBall 0 M).indicator v
  have hw : Integrable w volume := by
    apply IntegrableOn.integrable_indicator
      ((hv.1.locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall (0 : Space d) M))
    exact isClosed_closedBall.measurableSet
  have hsame (x : Space d) (hx : x ∈ A) (h : Space d)
      (hh : h ∈ ball 0 ε) : w (x - h) = v (x - h) := by
    have hxnorm : ‖x‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hr hx
    have hhnorm : ‖h‖ < ε := by simpa only [mem_ball_zero_iff] using hh
    have hmem : x - h ∈ closedBall (0 : Space d) M := by
      rw [mem_closedBall_zero_iff]
      calc
        ‖x - h‖ ≤ ‖x‖ + ‖h‖ := norm_sub_le x h
        _ ≤ M := by dsimp [M]; linarith
    simp [w, hmem]
  have hlocal (x : Space d) (hx : x ∈ A) :
      hsMollify ε hε v x = hsMollify ε hε w x := by
    simp only [hsMollify, convolution_def, lsmul_apply, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with h
    by_cases hh : h ∈ ball 0 ε
    · rw [hsame x hx h hh]
    · have hz : hsMollifierKernel ε hε h = 0 := by
        have hnot : h ∉ Function.support (hsMollifierKernel ε hε) := by
          simpa only [hsMollifierKernel_support] using hh
        simpa only [Function.mem_support, not_not] using hnot
      simp [hz]
  calc
    ∫ x in A, hsMollify ε hε v x = ∫ x in A, hsMollify ε hε w x :=
      setIntegral_congr_ae hA.measurableSet
        (Filter.Eventually.of_forall fun x hx => hlocal x hx)
    _ = ∫ h : Space d, hsMollifierKernel ε hε h *
          ∫ x in A, w (x - h) := hsMollify_setIntegral_swap_of_integrable ε hε w hw A
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with h
      by_cases hh : h ∈ ball 0 ε
      · congr 1
        exact setIntegral_congr_ae hA.measurableSet
          (Filter.Eventually.of_forall fun x hx => hsame x hx h hh)
      · have hz : hsMollifierKernel ε hε h = 0 := by
          have hnot : h ∉ Function.support (hsMollifierKernel ε hε) := by
            simpa only [hsMollifierKernel_support] using hh
          simpa only [Function.mem_support, not_not] using hnot
        simp [hz]

/-- At every positive radius, the concrete convolution represents the first
    component of the Hˢ-valued translation average for compact data. -/
theorem hsMollifyGraph_ae_eq_mollify_of_compact (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    (Hs.toL2 s (hsMollifyGraph s ε hε (Hs.ofMemHs s v hv)) : Space d → ℝ)
      =ᵐ[volume] hsMollify ε hε v := by
  let u := Hs.ofMemHs s v hv
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A hA hAfin
    exact integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hAfin.ne
  · intro A hA hAfin
    exact (hsMollify_integrable s ε hε v hv hvc).integrableOn
  · intro A hA hAfin
    rw [hsMollifyGraph_setIntegral s ε hε u A hA hAfin.ne,
      hsMollify_setIntegral_swap s ε hε v hv hvc A]
    apply integral_congr_ae
    filter_upwards with h
    congr 1
    have hrep := Hs.ofMemHs_ae s v hv
    have hshift := ((measurePreserving_vadd (-h)
      (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually hrep)
    have heq := (Hs.translate_toL2_ae s (-h) u).trans (by
      filter_upwards [hshift] with x hx
      simpa only [vadd_eq_add, neg_add_eq_sub] using hx)
    exact setIntegral_congr_ae hA (heq.mono fun _ hx _ => hx)

/-- The graph-valued average and scalar convolution agree at every positive
    radius for arbitrary finite-energy data. -/
theorem hsMollifyGraph_ae_eq_mollify (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) :
    (Hs.toL2 s (hsMollifyGraph s ε hε (Hs.ofMemHs s v hv)) : Space d → ℝ)
      =ᵐ[volume] hsMollify ε hε v := by
  let u := Hs.ofMemHs s v hv
  let f : Space d → ℝ :=
    fun x => (Hs.toL2 s (hsMollifyGraph s ε hε u) : Space d → ℝ) x
  let g : Space d → ℝ := hsMollify ε hε v
  have hf : LocallyIntegrable f volume :=
    (Lp.memLp (Hs.toL2 s (hsMollifyGraph s ε hε u))).locallyIntegrable (by norm_num)
  have hg : LocallyIntegrable g volume :=
    (hsMollify_smooth ε hε v hv).continuous.locallyIntegrable
  have hdiff : LocallyIntegrable (f - g) volume := hf.sub hg
  have hzero : f - g =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hdiff
    intro A hA
    have hAfin : (volume : Measure (Space d)) A ≠ (⊤ : ENNReal) := hA.measure_lt_top.ne
    have hEq : ∫ x in A, f x = ∫ x in A, g x := by
      rw [hsMollifyGraph_setIntegral s ε hε u A hA.measurableSet hAfin,
        hsMollify_setIntegral_swap_of_memHs s ε hε v hv A hA]
      apply integral_congr_ae
      filter_upwards with h
      congr 1
      have hrep := Hs.ofMemHs_ae s v hv
      have hshift := ((measurePreserving_vadd (-h)
        (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually hrep)
      have heq := (Hs.translate_toL2_ae s (-h) u).trans (by
        filter_upwards [hshift] with x hx
        simpa only [vadd_eq_add, neg_add_eq_sub] using hx)
      exact setIntegral_congr_ae hA.measurableSet (heq.mono fun _ hx _ => hx)
    rw [integral_sub' (hf.integrableOn_isCompact hA) (hg.integrableOn_isCompact hA), hEq,
      sub_self]
  exact (sub_ae_eq_zero f g).1 hzero

/-- Concrete convolution preserves the full Hˢ class without a support
    assumption, because it is the first component of the graph average. -/
theorem hsMollify_memHs (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) : MemHs s (hsMollify ε hε v) := by
  exact (Hs.memHs_iff_exists_graph s _).2
    ⟨hsMollifyGraph s ε hε (Hs.ofMemHs s v hv),
      hsMollifyGraph_ae_eq_mollify s ε hε v hv⟩

/-- The concrete and graph mollifiers define the same Hˢ element. -/
theorem hsMollify_ofMemHs_eq_graph (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) :
    Hs.ofMemHs s (hsMollify ε hε v) (hsMollify_memHs s ε hε v hv) =
      hsMollifyGraph s ε hε (Hs.ofMemHs s v hv) := by
  apply (Hs.ofMemHs_eq_iff s _ _ _).2
  exact hsMollifyGraph_ae_eq_mollify s ε hε v hv

/-- Compact-data convolution is exactly the already constructed graph average. -/
theorem hsMollify_ofMemHs_eq_graph_of_compact (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v) :
    Hs.ofMemHs s (hsMollify ε hε v)
      (hsMollify_memHs_of_compact hd hs hs1 ε hε v hv hvc) =
        hsMollifyGraph s ε hε (Hs.ofMemHs s v hv) := by
  apply (Hs.ofMemHs_eq_iff s _ _ _).2
  exact hsMollifyGraph_ae_eq_mollify_of_compact s ε hε v hv hvc

/-- The compact-data concrete convolution, interpreted in Hˢ at every radius. -/
def hsMollifyCompactAtHs (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v)
    (ε : ℝ) : Hs d s :=
  if hε : 0 < ε then
    Hs.ofMemHs s (hsMollify ε hε v)
      (hsMollify_memHs_of_compact hd hs hs1 ε hε v hv hvc)
  else Hs.ofMemHs s v hv

theorem hsMollifyGraph_toDifference (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) :
    (hsMollifyGraph s ε hε u).val.snd =
      ∫ h : Space d,
        hsMollifierKernel ε hε h • (Hs.translate s (-h) u).val.snd := by
  calc
    (hsMollifyGraph s ε hε u).val.snd =
        Hs.toDifferenceL s (∫ h : Space d,
          hsMollifierKernel ε hε h • Hs.translate s (-h) u) := rfl
    _ = ∫ h : Space d,
        Hs.toDifferenceL s (hsMollifierKernel ε hε h • Hs.translate s (-h) u) :=
      ((Hs.toDifferenceL s).integral_comp_comm
        (hsMollifyGraph_integrable s ε hε u)).symm
    _ = _ := rfl

theorem hsMollifyGraph_norm_le (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) :
    ‖hsMollifyGraph s ε hε u‖ ≤ ‖u‖ := by
  have hnorm : ∀ h : Space d,
      ‖hsMollifierKernel ε hε h • Hs.translate s (-h) u‖ =
        hsMollifierKernel ε hε h * ‖u‖ := by
    intro h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsMollifierKernel_nonneg ε hε h),
      Hs.norm_translate]
  calc
    ‖hsMollifyGraph s ε hε u‖ ≤
        ∫ h : Space d, ‖hsMollifierKernel ε hε h • Hs.translate s (-h) u‖ :=
      norm_integral_le_integral_norm _
    _ = ‖u‖ := by
      simp_rw [hnorm]
      rw [integral_mul_const, hsMollifierKernel_integral, one_mul]

/-- Averaging translations cannot increase the graph's Gagliardo energy. -/
theorem hsMollifyGraph_energy_le (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) :
    (fractionalEnergy s Set.univ Set.univ
      (Hs.toL2 s (hsMollifyGraph s ε hε u) : Space d → ℝ)).toReal ≤
      (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s u : Space d → ℝ)).toReal := by
  have htrans : ∀ h : Space d,
      ‖(Hs.translate s (-h) u).val.snd‖ = ‖u.val.snd‖ := by
    intro h
    have he := Hs.energy_translate s (-h) u
    rw [Hs.energy_eq_snd_norm_sq, Hs.energy_eq_snd_norm_sq] at he
    nlinarith [norm_nonneg (Hs.translate s (-h) u).val.snd,
      norm_nonneg u.val.snd]
  have hnorm : ‖(hsMollifyGraph s ε hε u).val.snd‖ ≤ ‖u.val.snd‖ := by
    rw [hsMollifyGraph_toDifference]
    calc
      ‖∫ h : Space d,
        hsMollifierKernel ε hε h • (Hs.translate s (-h) u).val.snd‖ ≤
          ∫ h : Space d,
            ‖hsMollifierKernel ε hε h • (Hs.translate s (-h) u).val.snd‖ :=
        norm_integral_le_integral_norm _
      _ = ‖u.val.snd‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs]
        simp_rw [abs_of_nonneg (hsMollifierKernel_nonneg ε hε _), htrans]
        rw [integral_mul_const, hsMollifierKernel_integral, one_mul]
  rw [Hs.energy_eq_snd_norm_sq, Hs.energy_eq_snd_norm_sq]
  nlinarith [norm_nonneg (hsMollifyGraph s ε hε u).val.snd, norm_nonneg u.val.snd]

/-- Averaging translations cannot increase the L² component norm. -/
theorem hsMollifyGraph_L2_norm_le (s ε : ℝ) (hε : 0 < ε) (u : Hs d s) :
    ‖Hs.toL2 s (hsMollifyGraph s ε hε u)‖ ≤ ‖Hs.toL2 s u‖ := by
  have htrans : ∀ h : Space d,
      ‖Hs.toL2 s (Hs.translate s (-h) u)‖ = ‖Hs.toL2 s u‖ := by
    intro h
    change ‖DomAddAct.mk (-h) +ᵥ Hs.toL2 s u‖ = _
    rw [DomAddAct.norm_vadd_Lp]
  rw [hsMollifyGraph_toL2]
  calc
    ‖∫ h : Space d,
      hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u)‖ ≤
        ∫ h : Space d,
          ‖hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u)‖ :=
      norm_integral_le_integral_norm _
    _ = ‖Hs.toL2 s u‖ := by
      simp_rw [norm_smul, Real.norm_eq_abs]
      simp_rw [abs_of_nonneg (hsMollifierKernel_nonneg ε hε _), htrans]
      rw [integral_mul_const, hsMollifierKernel_integral, one_mul]

/-- A uniform L² translation bound on the support controls the average. -/
theorem hsMollifyGraph_L2_error_le (s ε : ℝ) (hε : 0 < ε) (u : Hs d s)
    (R : ℝ)
    (htrans : ∀ h : Space d, ‖h‖ < ε →
      ‖Hs.toL2 s (Hs.translate s (-h) u) - Hs.toL2 s u‖ ≤ R) :
    ‖Hs.toL2 s (hsMollifyGraph s ε hε u) - Hs.toL2 s u‖ ≤ R := by
  have hconst : Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • Hs.toL2 s u) volume :=
    (hsMollifierKernel_integrable ε hε).smul_const _
  have hmean : (∫ h : Space d,
      hsMollifierKernel ε hε h • Hs.toL2 s u) = Hs.toL2 s u := by
    rw [integral_smul_const, hsMollifierKernel_integral, one_smul]
  have hfirst : Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u)) volume := by
    have ht := (Hs.toL2L s).integrable_comp (hsMollifyGraph_integrable s ε hε u)
    simpa only [map_smul, Hs.toL2L_apply] using ht
  have hdiff : Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h •
        (Hs.toL2 s (Hs.translate s (-h) u) - Hs.toL2 s u)) volume := by
    have ht := hfirst.sub hconst
    change Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u) -
        hsMollifierKernel ε hε h • Hs.toL2 s u) volume at ht
    simpa only [← smul_sub] using ht
  have hbound : ∀ h : Space d,
      ‖hsMollifierKernel ε hε h •
        (Hs.toL2 s (Hs.translate s (-h) u) - Hs.toL2 s u)‖ ≤
          hsMollifierKernel ε hε h * R := by
    intro h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsMollifierKernel_nonneg ε hε h)]
    by_cases hb : h ∈ ball 0 ε
    · exact mul_le_mul_of_nonneg_left (htrans h (by simpa using hb))
        (hsMollifierKernel_nonneg ε hε h)
    · have hz : hsMollifierKernel ε hε h = 0 := by
        have : h ∉ Function.support (hsMollifierKernel ε hε) := by
          simpa only [hsMollifierKernel_support] using hb
        simpa only [Function.mem_support, not_not] using this
      simp [hz]
  have hright : Integrable (fun h : Space d => hsMollifierKernel ε hε h * R) volume :=
    (hsMollifierKernel_integrable ε hε).mul_const R
  calc
    ‖Hs.toL2 s (hsMollifyGraph s ε hε u) - Hs.toL2 s u‖ =
        ‖∫ h : Space d,
          hsMollifierKernel ε hε h •
            (Hs.toL2 s (Hs.translate s (-h) u) - Hs.toL2 s u)‖ := by
      calc
        ‖Hs.toL2 s (hsMollifyGraph s ε hε u) - Hs.toL2 s u‖ =
            ‖(∫ h : Space d,
                hsMollifierKernel ε hε h • Hs.toL2 s (Hs.translate s (-h) u)) -
              (∫ h : Space d,
                hsMollifierKernel ε hε h • Hs.toL2 s u)‖ := by
              rw [hmean, hsMollifyGraph_toL2]
        _ = _ := by
          rw [← integral_sub hfirst hconst]
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun h =>
            (smul_sub _ _ _).symm)
    _ ≤ ∫ h : Space d,
        ‖hsMollifierKernel ε hε h •
          (Hs.toL2 s (Hs.translate s (-h) u) - Hs.toL2 s u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h : Space d, hsMollifierKernel ε hε h * R :=
      integral_mono hdiff.norm hright hbound
    _ = R := by rw [integral_mul_const, hsMollifierKernel_integral, one_mul]

/-- The translation estimate gives a dimension- and order-uniform L² rate for the graph-valued
mollification average. -/
theorem hsMollifyGraph_L2_rate (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ) (hv : MemHs s v)
      (ε : ℝ) (hε : 0 < ε),
      ‖Hs.toL2 s (hsMollifyGraph s ε hε (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2 ≤
        C * ε ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal := by
  obtain ⟨C, hC, hshift⟩ := translation_L2_bound hd hs hs1
  refine ⟨C, hC, ?_⟩
  intro v hv ε hε
  let E := (fractionalEnergy s Set.univ Set.univ v).toReal
  let R := Real.sqrt (C * ε ^ (2 * s) * E)
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hpow : 0 ≤ ε ^ (2 * s) := Real.rpow_nonneg hε.le _
  have hR : 0 ≤ C * ε ^ (2 * s) * E := by positivity
  have hbound : ‖Hs.toL2 s (hsMollifyGraph s ε hε (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ≤ R := by
    apply hsMollifyGraph_L2_error_le s ε hε _ R
    intro h hh
    have hhnorm : ‖-h‖ ≤ ε := by
      simpa only [norm_neg, mem_ball_zero_iff] using (le_of_lt hh)
    have hpower : ‖-h‖ ^ (2 * s) ≤ ε ^ (2 * s) :=
      Real.rpow_le_rpow (norm_nonneg _) hhnorm (by positivity)
    have hsq := hshift v hv (-h)
    have hsqR :
        ‖Hs.toL2 s (Hs.translate s (-h) (Hs.ofMemHs s v hv)) -
          Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2 ≤ R ^ 2 := by
      rw [show R ^ 2 = C * ε ^ (2 * s) * E from Real.sq_sqrt hR]
      calc
        _ ≤ C * ‖-h‖ ^ (2 * s) * E := hsq
        _ ≤ C * ε ^ (2 * s) * E :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpower hC.le) hE
    nlinarith [Real.sqrt_nonneg (C * ε ^ (2 * s) * E),
      norm_nonneg (Hs.toL2 s (Hs.translate s (-h) (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv))]
  have hsq :
      ‖Hs.toL2 s (hsMollifyGraph s ε hε (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2 ≤ R ^ 2 := by
    nlinarith [norm_nonneg (Hs.toL2 s
      (hsMollifyGraph s ε hε (Hs.ofMemHs s v hv)) -
      Hs.toL2 s (Hs.ofMemHs s v hv))]
  simpa only [R, Real.sq_sqrt hR] using hsq

/-- The graph average is close to its input whenever small translations are. -/
theorem hsMollifyGraph_error_le (s ε : ℝ) (hε : 0 < ε) (u : Hs d s)
    (δ : ℝ)
    (htrans : ∀ h : Space d, ‖h‖ < ε →
      ‖Hs.translate s (-h) u - u‖ ≤ δ) :
    ‖hsMollifyGraph s ε hε u - u‖ ≤ δ := by
  have hconst : Integrable (fun h : Space d => hsMollifierKernel ε hε h • u) volume :=
    (hsMollifierKernel_integrable ε hε).smul_const u
  have hmean : (∫ h : Space d, hsMollifierKernel ε hε h • u) = u := by
    rw [integral_smul_const, hsMollifierKernel_integral, one_smul]
  have hdiff : Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • (Hs.translate s (-h) u - u)) volume := by
    have ht := (hsMollifyGraph_integrable s ε hε u).sub hconst
    change Integrable (fun h : Space d =>
      hsMollifierKernel ε hε h • Hs.translate s (-h) u -
        hsMollifierKernel ε hε h • u) volume at ht
    simpa only [← smul_sub] using ht
  have hbound : ∀ h : Space d,
      ‖hsMollifierKernel ε hε h • (Hs.translate s (-h) u - u)‖ ≤
        hsMollifierKernel ε hε h * δ := by
    intro h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsMollifierKernel_nonneg ε hε h)]
    by_cases hb : h ∈ ball 0 ε
    · exact mul_le_mul_of_nonneg_left (htrans h (by simpa using hb))
        (hsMollifierKernel_nonneg ε hε h)
    · have hz : hsMollifierKernel ε hε h = 0 := by
        have : h ∉ Function.support (hsMollifierKernel ε hε) := by
          simpa only [hsMollifierKernel_support] using hb
        simpa only [Function.mem_support, not_not] using this
      simp [hz]
  have hright : Integrable (fun h : Space d => hsMollifierKernel ε hε h * δ) volume :=
    (hsMollifierKernel_integrable ε hε).mul_const δ
  calc
    ‖hsMollifyGraph s ε hε u - u‖ =
        ‖∫ h : Space d,
          hsMollifierKernel ε hε h • (Hs.translate s (-h) u - u)‖ := by
      calc
        ‖hsMollifyGraph s ε hε u - u‖ =
            ‖hsMollifyGraph s ε hε u -
              (∫ h : Space d, hsMollifierKernel ε hε h • u)‖ := by
                rw [hmean]
        _ = _ := by
          rw [hsMollifyGraph]
          rw [← integral_sub (hsMollifyGraph_integrable s ε hε u) hconst]
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun h =>
            (smul_sub _ _ _).symm)
    _ ≤ ∫ h : Space d,
        ‖hsMollifierKernel ε hε h • (Hs.translate s (-h) u - u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h : Space d, hsMollifierKernel ε hε h * δ :=
      integral_mono hdiff.norm hright hbound
    _ = δ := by rw [integral_mul_const, hsMollifierKernel_integral, one_mul]

/-- The graph mollifier with the zero-radius endpoint filled by the identity. -/
def hsMollifyGraphAt (s ε : ℝ) (u : Hs d s) : Hs d s :=
  if hε : 0 < ε then hsMollifyGraph s ε hε u else u

theorem hsMollifyGraphAt_tendsto (s : ℝ) (u : Hs d s) :
    Tendsto (fun ε : ℝ => hsMollifyGraphAt s ε u) (𝓝[>] 0) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η := δ / 2
  have hη : 0 < η := half_pos hδ
  have hshift : Tendsto (fun h : Space d => Hs.translate s (-h) u)
      (𝓝 0) (𝓝 u) := by
    have hneg : Tendsto (fun h : Space d => -h) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : Space d))
    exact (Hs.tendsto_translate_zero s u).comp hneg
  have hnear : {h : Space d | ‖Hs.translate s (-h) u - u‖ < η} ∈ 𝓝 0 := by
    have := hshift.eventually (Metric.ball_mem_nhds u hη)
    simpa only [Metric.mem_ball, dist_eq_norm, Filter.Eventually, Set.mem_ofPred_eq] using this
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r :=
    (eventually_lt_nhds hr).filter_mono inf_le_left
  filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hεr
  have hp : 0 < ε := hε
  have hbound : ‖hsMollifyGraphAt s ε u - u‖ ≤ η := by
    rw [hsMollifyGraphAt, dite_eq_left hp]
    apply hsMollifyGraph_error_le s ε hp u η
    intro h hh
    exact (hball (show h ∈ ball 0 r by
      simpa only [mem_ball_zero_iff] using lt_trans hh hεr)).le
  simpa only [dist_eq_norm] using lt_of_le_of_lt hbound (half_lt_self hδ)

/-- Concrete convolution of compact Hˢ data converges in the full graph norm. -/
theorem hsMollifyCompactAtHs_tendsto (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    Tendsto (hsMollifyCompactAtHs hd hs hs1 v hv hvc)
      (𝓝[>] (0 : ℝ)) (𝓝 (Hs.ofMemHs s v hv)) := by
  have heq : hsMollifyCompactAtHs hd hs hs1 v hv hvc =
      (fun ε => hsMollifyGraphAt s ε (Hs.ofMemHs s v hv)) := by
    funext ε
    by_cases hε : 0 < ε
    · simp only [hsMollifyCompactAtHs, hsMollifyGraphAt, dite_eq_left hε]
      exact hsMollify_ofMemHs_eq_graph_of_compact hd hs hs1 ε hε v hv hvc
    · simp [hsMollifyCompactAtHs, hsMollifyGraphAt, hε]
  rw [heq]
  exact hsMollifyGraphAt_tendsto s _

/-- Smooth compact Hˢ approximants fit inside any open neighborhood of the
    input's closed support and converge in the full Hˢ norm. -/
theorem hsMollify_compact_approximation (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v)
    (U : Set (Space d)) (hU : IsOpen U) (hUvc : tsupport v ⊆ U) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < δ →
      MemHs s (hsMollify ε hε v) ∧
      ContDiff ℝ ∞ (hsMollify ε hε v) ∧
      HasCompactSupport (hsMollify ε hε v) ∧
      Function.support (hsMollify ε hε v) ⊆ U) ∧
    Tendsto (hsMollifyCompactAtHs hd hs hs1 v hv hvc)
      (𝓝[>] (0 : ℝ)) (𝓝 (Hs.ofMemHs s v hv)) := by
  obtain ⟨δ, hδ, hsupport⟩ := hsMollify_support_in_open v hvc U hU hUvc
  exact ⟨⟨δ, hδ, fun ε hε hεδ =>
    ⟨hsMollify_memHs_of_compact hd hs hs1 ε hε v hv hvc,
      hsMollify_smooth ε hε v hv,
      hsMollify_compact ε hε v hvc, hsupport ε hε hεδ⟩⟩,
    hsMollifyCompactAtHs_tendsto hd hs hs1 v hv hvc⟩

/-- The smooth Hˢ approximants fit inside a prescribed compact set whose
    interior contains the closed support of the input. -/
theorem hsMollify_compact_approximation_in_compact
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v)
    (K : Set (Space d)) (hK : IsCompact K)
    (hKvc : tsupport v ⊆ interior K) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < δ →
      MemHs s (hsMollify ε hε v) ∧
      ContDiff ℝ ∞ (hsMollify ε hε v) ∧
      HasCompactSupport (hsMollify ε hε v) ∧
      tsupport (hsMollify ε hε v) ⊆ K) ∧
    Tendsto (hsMollifyCompactAtHs hd hs hs1 v hv hvc)
      (𝓝[>] (0 : ℝ)) (𝓝 (Hs.ofMemHs s v hv)) := by
  obtain ⟨⟨δ, hδ, hsmall⟩, hlim⟩ :=
    hsMollify_compact_approximation hd hs hs1 v hv hvc
      (interior K) isOpen_interior hKvc
  refine ⟨⟨δ, hδ, ?_⟩, hlim⟩
  intro ε hε hεδ
  obtain ⟨hmem, hsmooth, hcompact, hsupport⟩ := hsmall ε hε hεδ
  refine ⟨hmem, hsmooth, hcompact, ?_⟩
  exact closure_minimal (hsupport.trans interior_subset) hK.isClosed

/-- The L² rate for the graph average transfers to the concrete compact-data convolution. -/
theorem hsMollify_compact_L2_rate (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ) (hv : MemHs s v)
      (hvc : HasCompactSupport v) (ε : ℝ) (hε : 0 < ε),
      ‖(hsMollify_memHs_of_compact hd hs hs1 ε hε v hv hvc).1.toLp
          (hsMollify ε hε v) - hv.1.toLp v‖ ^ 2 ≤
        C * ε ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal := by
  obtain ⟨C, hC, hrate⟩ := hsMollifyGraph_L2_rate hd hs hs1
  refine ⟨C, hC, ?_⟩
  intro v hv hvc ε hε
  have heq := hsMollify_ofMemHs_eq_graph_of_compact hd hs hs1 ε hε v hv hvc
  have hbound := hrate v hv ε hε
  rw [← heq] at hbound
  exact hbound

/-- Concrete mollification is contractive in the full Hˢ norm for compact data. -/
theorem hsMollify_compact_norm_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v) :
    ‖Hs.ofMemHs s (hsMollify ε hε v)
      (hsMollify_memHs_of_compact hd hs hs1 ε hε v hv hvc)‖ ≤
      ‖Hs.ofMemHs s v hv‖ := by
  rw [hsMollify_ofMemHs_eq_graph_of_compact hd hs hs1 ε hε v hv hvc]
  exact hsMollifyGraph_norm_le s ε hε _

/-- Concrete mollification is also contractive in L² for compact data. -/
theorem hsMollify_compact_L2_norm_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (ε : ℝ) (hε : 0 < ε) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v) :
    ‖(hsMollify_memHs_of_compact hd hs hs1 ε hε v hv hvc).1.toLp
        (hsMollify ε hε v)‖ ≤ ‖hv.1.toLp v‖ := by
  have hbound := hsMollifyGraph_L2_norm_le s ε hε (Hs.ofMemHs s v hv)
  rw [← hsMollify_ofMemHs_eq_graph_of_compact hd hs hs1 ε hε v hv hvc] at hbound
  exact hbound

/-- Concrete mollification does not increase Gagliardo energy for compact data. -/
theorem hsMollify_compact_energy_le (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v) :
    (fractionalEnergy s Set.univ Set.univ (hsMollify ε hε v)).toReal ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal := by
  have hbound := hsMollifyGraph_energy_le s ε hε (Hs.ofMemHs s v hv)
  have hleft := fractionalEnergy_congr_ae s Set.univ Set.univ
    (hsMollifyGraph_ae_eq_mollify_of_compact s ε hε v hv hvc)
  have hright := fractionalEnergy_congr_ae s Set.univ Set.univ
    (Hs.ofMemHs_ae s v hv)
  rw [hleft, hright] at hbound
  exact hbound

/-- Concrete mollification is contractive in the full Hˢ norm. -/
theorem hsMollify_norm_le (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) :
    ‖Hs.ofMemHs s (hsMollify ε hε v) (hsMollify_memHs s ε hε v hv)‖ ≤
      ‖Hs.ofMemHs s v hv‖ := by
  rw [hsMollify_ofMemHs_eq_graph s ε hε v hv]
  exact hsMollifyGraph_norm_le s ε hε _

/-- Concrete mollification is contractive in L². -/
theorem hsMollify_L2_norm_le (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) :
    ‖(hsMollify_memHs s ε hε v hv).1.toLp (hsMollify ε hε v)‖ ≤
      ‖hv.1.toLp v‖ := by
  have hbound := hsMollifyGraph_L2_norm_le s ε hε (Hs.ofMemHs s v hv)
  rw [← hsMollify_ofMemHs_eq_graph s ε hε v hv] at hbound
  exact hbound

/-- Concrete mollification is contractive in Gagliardo energy. -/
theorem hsMollify_energy_le (s ε : ℝ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv : MemHs s v) :
    (fractionalEnergy s Set.univ Set.univ (hsMollify ε hε v)).toReal ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal := by
  have hbound := hsMollifyGraph_energy_le s ε hε (Hs.ofMemHs s v hv)
  have hleft := fractionalEnergy_congr_ae s Set.univ Set.univ
    (hsMollifyGraph_ae_eq_mollify s ε hε v hv)
  have hright := fractionalEnergy_congr_ae s Set.univ Set.univ
    (Hs.ofMemHs_ae s v hv)
  rw [hleft, hright] at hbound
  exact hbound

/-- The L² mollification rate holds for the concrete convolution of every `Hˢ` input. -/
theorem hsMollify_L2_rate (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ) (hv : MemHs s v)
      (ε : ℝ) (hε : 0 < ε),
      ‖(hsMollify_memHs s ε hε v hv).1.toLp (hsMollify ε hε v) -
          hv.1.toLp v‖ ^ 2 ≤
        C * ε ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal := by
  obtain ⟨C, hC, hrate⟩ := hsMollifyGraph_L2_rate hd hs hs1
  refine ⟨C, hC, ?_⟩
  intro v hv ε hε
  have hbound := hrate v hv ε hε
  rw [← hsMollify_ofMemHs_eq_graph s ε hε v hv] at hbound
  exact hbound

/-- The concrete Hˢ mollifier with the zero-radius endpoint filled by the input. -/
def hsMollifyAtHs (s : ℝ) (v : Space d → ℝ) (hv : MemHs s v)
    (ε : ℝ) : Hs d s :=
  if hε : 0 < ε then
    Hs.ofMemHs s (hsMollify ε hε v) (hsMollify_memHs s ε hε v hv)
  else Hs.ofMemHs s v hv

/-- Concrete mollification converges in the full Hˢ graph norm. -/
theorem hsMollifyAtHs_tendsto (s : ℝ) (v : Space d → ℝ) (hv : MemHs s v) :
    Tendsto (hsMollifyAtHs s v hv) (𝓝[>] (0 : ℝ))
      (𝓝 (Hs.ofMemHs s v hv)) := by
  have heq : hsMollifyAtHs s v hv =
      (fun ε => hsMollifyGraphAt s ε (Hs.ofMemHs s v hv)) := by
    funext ε
    by_cases hε : 0 < ε
    · simp only [hsMollifyAtHs, hsMollifyGraphAt, dite_eq_left hε]
      exact hsMollify_ofMemHs_eq_graph s ε hε v hv
    · simp [hsMollifyAtHs, hsMollifyGraphAt, hε]
  rw [heq]
  exact hsMollifyGraphAt_tendsto s _

/-- Given a compact support buffer and positive error and radius tolerances,
    choose an actual convolution in that buffer within the Hˢ error tolerance. -/
theorem hsMollify_exists_approximation_in_compact
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (v : Space d → ℝ) (hv : MemHs s v) (hvc : HasCompactSupport v)
    (K : Set (Space d)) (hK : IsCompact K) (hKvc : tsupport v ⊆ interior K)
    (η R : ℝ) (hη : 0 < η) (hR : 0 < R) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < R ∧
      ContDiff ℝ ∞ (hsMollify ε hε v) ∧
      HasCompactSupport (hsMollify ε hε v) ∧
      tsupport (hsMollify ε hε v) ⊆ K ∧
      ‖Hs.ofMemHs s (hsMollify ε hε v) (hsMollify_memHs s ε hε v hv) -
          Hs.ofMemHs s v hv‖ < η := by
  obtain ⟨⟨δ, hδ, hsmall⟩, _⟩ :=
    hsMollify_compact_approximation_in_compact hd hs hs1 v hv hvc K hK hKvc
  have herror := (hsMollifyAtHs_tendsto s v hv).eventually
    (Metric.ball_mem_nhds (Hs.ofMemHs s v hv) hη)
  have hδevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ :=
    (eventually_lt_nhds hδ).filter_mono inf_le_left
  have hRevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < R :=
    (eventually_lt_nhds hR).filter_mono inf_le_left
  have hposevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεδ, hεR, herr⟩ :=
    (hposevent.and (hδevent.and (hRevent.and herror))).exists
  have hp : 0 < ε := hε
  obtain ⟨_, hsmooth, hcompact, hsupport⟩ := hsmall ε hp hεδ
  refine ⟨ε, hp, hεR, hsmooth, hcompact, hsupport, ?_⟩
  simpa only [Metric.mem_ball, dist_eq_norm, hsMollifyAtHs, dite_eq_left hp] using herr

end MathLeanDirichletHeatKernelBounds.Internal
