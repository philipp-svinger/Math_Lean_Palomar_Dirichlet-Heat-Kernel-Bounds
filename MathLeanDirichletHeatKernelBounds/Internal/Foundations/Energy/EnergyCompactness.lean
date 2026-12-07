/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Limit properties for spatial L² sequences in the Gagliardo graph. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped InnerProductSpace
open scoped BoundedContinuousFunction
open scoped NNReal
open scoped Convolution ContDiff

variable {d : ℕ}

/-- Sequential precompactness of a metric-space set implies compactness of
its closure. The approximation step handles sequences already in the closure. -/
private theorem compact_closure_of_subseq
    {X : Type*} [MetricSpace X] (S : Set X)
    (hS : ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      ∃ v : X, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => u (k n)) atTop (𝓝 v)) :
    IsCompact (closure S) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  have hnear (n : ℕ) : ∃ y ∈ S, dist (x n) y < ((n + 1 : ℕ) : ℝ)⁻¹ :=
    (Metric.mem_closure_iff.mp (hx n)) _ (by positivity)
  choose y hyS hdist using hnear
  obtain ⟨v, k, hk, hconv⟩ := hS y hyS
  have hsmall : Tendsto (fun n => dist (y (k n)) (x (k n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop)
    simpa [dist_comm, Nat.cast_add, one_div] using (hdist (k n)).le
  have hxconv := tendsto_of_tendsto_of_dist hconv hsmall
  have hv : v ∈ closure S :=
    isClosed_closure.mem_of_tendsto hxconv (Filter.Eventually.of_forall fun n => hx (k n))
  exact ⟨v, hv, k, hk, hxconv⟩

private theorem norm_convolution_L2_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] ℝ →L[ℝ] F) (f : Space d → E)
    (hf : MemLp f 2 (volume : Measure (Space d)))
    (u : Lp ℝ 2 (volume : Measure (Space d))) (x : Space d) :
    ‖(f ⋆[L, volume] (u : Space d → ℝ)) x‖ ≤
      ‖L‖ * (eLpNorm f 2 volume).toReal * ‖u‖ := by
  have h := eNorm_convolution_le (p := 2) (q := 2) L
    hf.aestronglyMeasurable (Lp.aestronglyMeasurable u) x
  have hfinite : ‖L‖ₑ * eLpNorm f 2 volume * eLpNorm (u : Space d → ℝ) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hf.eLpNorm_ne_top)
      (Lp.memLp u).eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] using
    ENNReal.toReal_mono hfinite h

/-- At a fixed positive scale, mollifications of a bounded energy family are
uniformly bounded and uniformly Lipschitz on the whole space. Cauchy--Schwarz
is applied separately to the kernel and its actual derivative. -/
theorem hsMollify_uniform_regular (s ε : ℝ) (hε : 0 < ε) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0, ∀ u : Hs d s, ‖u‖ ≤ B →
      (∀ x, ‖hsMollify ε hε (Hs.toL2 s u) x‖ ≤ M) ∧
      LipschitzWith L (hsMollify ε hε (Hs.toL2 s u)) := by
  let ρ := hsMollifierKernel (d := d) ε hε
  let T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hc : HasCompactSupport ρ := hsMollifierKernel_compact ε hε
  have hρ : ContDiff ℝ ∞ ρ := hsMollifierKernel_smooth ε hε
  have hρLp : MemLp ρ 2 volume := hρ.continuous.memLp_of_hasCompactSupport hc
  have hdLp : MemLp (fderiv ℝ ρ) 2 volume :=
    (hρ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  let M := ‖T‖ * (eLpNorm ρ 2 volume).toReal * max B 0
  let N : ℝ := ‖T‖ * (eLpNorm (fderiv ℝ ρ) 2 volume).toReal * max B 0
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨M, hM, ⟨N, hN⟩, ?_⟩
  intro u hu
  have huL : ‖Hs.toL2 s u‖ ≤ max B 0 := by
    have hn := Hs.norm_sq s u
    have hproj : ‖Hs.toL2 s u‖ ≤ ‖u‖ := by
      nlinarith [sq_nonneg ‖u.val.snd‖, norm_nonneg u, norm_nonneg (Hs.toL2 s u)]
    exact hproj.trans (hu.trans (le_max_left _ _))
  have hbound (x : Space d) := norm_convolution_L2_le T ρ hρLp (Hs.toL2 s u) x
  have hdbound (x : Space d) := norm_convolution_L2_le
    (T.precompL (Space d)) (fderiv ℝ ρ) hdLp (Hs.toL2 s u) x
  constructor
  · intro x
    exact (hbound x).trans (mul_le_mul_of_nonneg_left huL (by positivity))
  · apply lipschitzWith_of_nnNorm_fderiv_le
      ((hsMollify_smooth ε hε _ (Hs.memHs_rep s u)).differentiable (by simp))
    intro x
    have hd := hc.hasFDerivAt_convolution_left T (hρ.of_le (by simp))
      ((Hs.memHs_rep s u).1.locallyIntegrable (by norm_num)) x
    change ‖fderiv ℝ (hsMollify ε hε (Hs.toL2 s u)) x‖₊ ≤ ⟨N, hN⟩
    rw [show fderiv ℝ (hsMollify ε hε (Hs.toL2 s u)) x =
      ((fderiv ℝ ρ) ⋆[T.precompL (Space d), volume] (Hs.toL2 s u)) x from hd.fderiv]
    apply NNReal.coe_le_coe.mp
    have hpre := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_precompL_le (Space d) T)
        (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm (fderiv ℝ ρ) 2 volume).toReal))
      (norm_nonneg (Hs.toL2 s u))
    exact (hdbound x).trans (hpre.trans (mul_le_mul_of_nonneg_left huL (by positivity)))

/-- Finite L² approximation for a uniformly bounded Lipschitz family on a compact
metric space. Applied on a fixed compact spatial set, this is the finite-net
step of the mollification proof of spatial compactness. -/
theorem finite_L2_net_of_bounded_lipschitz
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set (X →ᵇ ℝ)) (M : ℝ) (L : ℝ≥0)
    (hM : ∀ f ∈ A, ∀ x, ‖f x‖ ≤ M)
    (hL : ∀ f ∈ A, LipschitzWith L f) :
    ∀ δ > 0, ∃ T : Set (Lp ℝ 2 μ), T.Finite ∧
      ∀ f ∈ A, ∃ g ∈ T,
        dist (BoundedContinuousFunction.toLp 2 μ ℝ f) g < δ := by
  have heq : Equicontinuous ((↑) : A → X → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t => (L : ℝ) * t)
    · simpa using (tendsto_const_nhds.mul tendsto_id :
        Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝 0) (𝓝 ((L : ℝ) * 0)))
    · intro x y f
      exact (hL f.val f.property).dist_le_mul x y
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) A
      (fun f x hf => by simpa [Metric.mem_closedBall, dist_zero_right] using hM f hf x)
      heq
  have himage := hcompact.image (BoundedContinuousFunction.toLp 2 μ ℝ).continuous
  intro δ hδ
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp himage.totallyBounded δ hδ
  refine ⟨T, hT, ?_⟩
  intro f hf
  have hm := hcover (Set.mem_image_of_mem _ (subset_closure hf))
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hgT, hdist⟩ := Set.mem_iUnion.mp hg
  exact ⟨g, hgT, hdist⟩

/-- Restriction of the concrete smooth mollification to a compact spatial set,
as a bounded continuous function. -/
def hsMollifyOnCompact (s ε : ℝ) (hε : 0 < ε)
    (K : Set (Space d)) (hK : IsCompact K) (u : Hs d s) : K →ᵇ ℝ := by
  letI : CompactSpace K := (isCompact_iff_compactSpace.mp hK)
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => hsMollify ε hε (Hs.toL2 s u) x,
      (hsMollify_smooth ε hε _ (Hs.memHs_rep s u)).continuous.comp continuous_subtypeVal⟩

attribute [local instance] Measure.Subtype.measureSpace

/-- The same compact restriction in spatial L² with the induced volume. -/
def hsMollifyOnCompactL2 (s ε : ℝ) (hε : 0 < ε)
    (K : Set (Space d)) (hK : IsCompact K) (u : Hs d s) :
    Lp ℝ 2 (volume : Measure K) := by
  letI : IsFiniteMeasure (volume : Measure K) :=
    ⟨by rw [Measure.Subtype.volume_univ hK.measurableSet.nullMeasurableSet]
        exact hK.measure_lt_top⟩
  exact BoundedContinuousFunction.toLp 2 volume ℝ (hsMollifyOnCompact s ε hε K hK u)

/-- At each positive scale the actual mollifications of a graph-norm bounded
family have a finite L² net on every fixed compact spatial set. No regularity
bound on the input representatives is assumed. -/
theorem hsMollify_finite_L2_net_on_compact (s ε : ℝ) (hε : 0 < ε)
    (K : Set (Space d)) (hK : IsCompact K) (B δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Set (Lp ℝ 2 (volume : Measure K)), T.Finite ∧
      ∀ u : Hs d s, ‖u‖ ≤ B → ∃ g ∈ T,
        dist (hsMollifyOnCompactL2 s ε hε K hK u) g < δ := by
  let : CompactSpace K := (isCompact_iff_compactSpace.mp hK)
  let : IsFiniteMeasure (volume : Measure K) :=
    ⟨by rw [Measure.Subtype.volume_univ hK.measurableSet.nullMeasurableSet]
        exact hK.measure_lt_top⟩
  obtain ⟨M, hM, L, hreg⟩ := hsMollify_uniform_regular (d := d) s ε hε B
  let A := hsMollifyOnCompact s ε hε K hK '' {u : Hs d s | ‖u‖ ≤ B}
  have hAM : ∀ f ∈ A, ∀ x, ‖f x‖ ≤ M := by
    rintro f ⟨u, hu, rfl⟩ x
    exact (hreg u hu).1 x
  have hAL : ∀ f ∈ A, LipschitzWith L f := by
    rintro f ⟨u, hu, rfl⟩
    exact (hreg u hu).2.comp (LipschitzWith.subtypeVal K) |>.weaken (by simp)
  obtain ⟨T, hT, hnet⟩ := finite_L2_net_of_bounded_lipschitz volume A M L hAM hAL δ hδ
  exact ⟨T, hT, fun u hu => hnet _ ⟨u, hu, rfl⟩⟩

/-- Fixed-scale spatial compactness of the mollified family, as a strongly
convergent L² subsequence on a prescribed compact spatial set. -/
theorem hsMollify_exists_L2_subsequence_on_compact (s ε : ℝ) (hε : 0 < ε)
    (K : Set (Space d)) (hK : IsCompact K) (B : ℝ)
    (u : ℕ → Hs d s) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ v : Lp ℝ 2 (volume : Measure K), ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => hsMollifyOnCompactL2 s ε hε K hK (u (k n))) atTop (𝓝 v) := by
  let f := fun n => hsMollifyOnCompactL2 s ε hε K hK (u n)
  have ht : TotallyBounded (Set.range f) := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨T, hT, hnet⟩ := hsMollify_finite_L2_net_on_compact s ε hε K hK B δ hδ
    refine ⟨T, hT, ?_⟩
    rintro x ⟨n, rfl⟩
    obtain ⟨g, hg, hdist⟩ := hnet (u n) (hu n)
    exact Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨hg, hdist⟩⟩
  obtain ⟨v, _, k, hk, hconv⟩ :=
    (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨v, k, hk, hconv⟩

/-- Restrict a whole-space L² function to the induced volume on a compact set. -/
def compactRestrictL2 (K : Set (Space d)) (hK : IsCompact K)
    (u : Lp ℝ 2 (volume : Measure (Space d))) :
    Lp ℝ 2 (volume : Measure K) := by
  letI : MeasureSpace K := Measure.Subtype.measureSpace
  exact Lp.compMeasurePreserving Subtype.val
    (measurePreserving_subtypeVal hK.measurableSet)
    (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 K u)

/-- The fixed-scale compact restriction is the restriction of the actual graph
mollification. -/
theorem compactRestrictL2_mollify (s ε : ℝ) (hε : 0 < ε)
    (K : Set (Space d)) (hK : IsCompact K) (u : Hs d s) :
    compactRestrictL2 K hK (Hs.toL2 s (hsMollifyGraph s ε hε u)) =
      hsMollifyOnCompactL2 s ε hε K hK u := by
  let : MeasureSpace K := Measure.Subtype.measureSpace
  apply Lp.ext
  have hgraph := hsMollifyGraph_ae_eq_mollify s ε hε
    (Hs.toL2 s u) (Hs.memHs_rep s u)
  have hid : Hs.ofMemHs s (Hs.toL2 s u) (Hs.memHs_rep s u) = u :=
    (Hs.ofMemHs_eq_iff s _ _ u).2 (Filter.EventuallyEq.rfl)
  rw [hid] at hgraph
  have hcompact : (fun x : K =>
      (Hs.toL2 s (hsMollifyGraph s ε hε u) : Space d → ℝ) x) =ᵐ[volume]
      (fun x : K => hsMollify ε hε (Hs.toL2 s u) x) :=
    (ae_restrict_iff_subtype hK.measurableSet).mp
      (ae_restrict_of_ae hgraph)
  have hrestr : (fun x : K =>
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 K
        (Hs.toL2 s (hsMollifyGraph s ε hε u)) : Space d → ℝ) x) =ᵐ[volume]
      (fun x : K =>
        (Hs.toL2 s (hsMollifyGraph s ε hε u) : Space d → ℝ) x) :=
    (ae_restrict_iff_subtype hK.measurableSet).mp
      (LpToLpRestrictCLM_coeFn ℝ K _)
  have hbc : (fun x : K => hsMollify ε hε (Hs.toL2 s u) x) =ᵐ[volume]
      (hsMollifyOnCompactL2 s ε hε K hK u : K → ℝ) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let : IsFiniteMeasure (volume : Measure K) :=
      ⟨by rw [Measure.Subtype.volume_univ hK.measurableSet.nullMeasurableSet]
          exact hK.measure_lt_top⟩
    have h := (BoundedContinuousFunction.coeFn_toLp 2 volume ℝ
      (hsMollifyOnCompact s ε hε K hK u)).symm
    filter_upwards [h] with x hx
    simpa [hsMollifyOnCompactL2, hsMollifyOnCompact] using hx
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    (hrestr.trans (hcompact.trans hbc))

/-- Restriction to a compact set contracts the spatial L² distance. -/
theorem dist_compactRestrictL2_le (K : Set (Space d)) (hK : IsCompact K)
    (u v : Lp ℝ 2 (volume : Measure (Space d))) :
    dist (compactRestrictL2 K hK u) (compactRestrictL2 K hK v) ≤ dist u v := by
  let : MeasureSpace K := Measure.Subtype.measureSpace
  rw [dist_eq_norm, dist_eq_norm]
  change ‖Lp.compMeasurePreserving Subtype.val
    (measurePreserving_subtypeVal hK.measurableSet)
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 K u) -
    Lp.compMeasurePreserving Subtype.val
    (measurePreserving_subtypeVal hK.measurableSet)
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 K v)‖ ≤ ‖u - v‖
  rw [← map_sub, Lp.norm_compMeasurePreserving, ← map_sub]
  exact norm_Lp_toLp_restrict_le K (u - v)

/-- The quantitative mollification error holds uniformly on a graph-norm ball;
the constant depends only on dimension and fractional order. -/
theorem hsMollifyGraph_L2_rate_of_norm_bound {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (u : Hs d s), ‖u‖ ≤ B →
      ∀ (ε : ℝ) (hε : 0 < ε),
      ‖Hs.toL2 s (hsMollifyGraph s ε hε u) - Hs.toL2 s u‖ ^ 2 ≤
        C * ε ^ (2 * s) * B ^ 2 := by
  obtain ⟨C, hC, hrate⟩ := hsMollifyGraph_L2_rate hd hs hs1
  refine ⟨C, hC, ?_⟩
  intro B u hu ε hε
  have hid : Hs.ofMemHs s (Hs.toL2 s u) (Hs.memHs_rep s u) = u :=
    (Hs.ofMemHs_eq_iff s _ _ u).2 (Filter.EventuallyEq.rfl)
  have h := hrate (Hs.toL2 s u) (Hs.memHs_rep s u) ε hε
  rw [hid] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hn := Hs.norm_sq_eq_energy s u
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  nlinarith [sq_nonneg ‖Hs.toL2 s u‖, norm_nonneg u]

/-- One mollification scale approximates every member of a bounded energy
family in L², with an independently prescribed upper bound on the scale. -/
theorem hsMollifyGraph_uniform_L2_approximation {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (B δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < η ∧ ∀ u : Hs d s, ‖u‖ ≤ B →
      ‖Hs.toL2 s (hsMollifyGraph s ε hε u) - Hs.toL2 s u‖ < δ := by
  obtain ⟨C, hC, hrate⟩ := hsMollifyGraph_L2_rate_of_norm_bound hd hs hs1
  have hp : 0 < 2 * s := by positivity
  have hlim : Tendsto (fun ε : ℝ => C * ε ^ (2 * s) * B ^ 2) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (tendsto_const_nhds.mul (Real.continuousAt_rpow_const 0 (2 * s)
        (Or.inr hp.le))).mul_const (B ^ 2)
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, C * ε ^ (2 * s) * B ^ 2 < δ ^ 2 :=
    hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let ε := min r η / 2
  have hε : 0 < ε := half_pos (lt_min hr hη)
  have her : ε < r := (half_lt_self (lt_min hr hη)).trans_le (min_le_left _ _)
  have heη : ε < η := (half_lt_self (lt_min hr hη)).trans_le (min_le_right _ _)
  have hsmall := hball (show dist ε 0 < r by simpa [Real.dist_eq, abs_of_pos hε] using her)
  refine ⟨ε, hε, heη, ?_⟩
  intro u hu
  have h := (hrate B u hu ε hε).trans_lt hsmall
  nlinarith [norm_nonneg (Hs.toL2 s (hsMollifyGraph s ε hε u) - Hs.toL2 s u)]

/-- Finite spatial L² nets for the original bounded graph-norm family on a
compact set, obtained by a common mollification scale. -/
theorem Hs.finite_L2_net_on_compact {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (K : Set (Space d)) (hK : IsCompact K) (B δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Set (Lp ℝ 2 (volume : Measure K)), T.Finite ∧
      ∀ u : Hs d s, ‖u‖ ≤ B →
        ∃ g ∈ T, dist (compactRestrictL2 K hK (Hs.toL2 s u)) g < δ := by
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨ε, hε, _, happrox⟩ :=
    hsMollifyGraph_uniform_L2_approximation hd hs hs1 B (δ / 2) 1 hhalf one_pos
  obtain ⟨T, hT, hnet⟩ :=
    hsMollify_finite_L2_net_on_compact s ε hε K hK B (δ / 2) hhalf
  refine ⟨T, hT, ?_⟩
  intro u hu
  obtain ⟨g, hg, hdist⟩ := hnet u hu
  refine ⟨g, hg, ?_⟩
  have hfirst : dist (compactRestrictL2 K hK (Hs.toL2 s u))
      (hsMollifyOnCompactL2 s ε hε K hK u) < δ / 2 := by
    rw [← compactRestrictL2_mollify]
    exact (dist_compactRestrictL2_le K hK _ _).trans_lt (by
      simpa [dist_eq_norm, norm_sub_rev] using happrox u hu)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- The original bounded graph-norm sequence has an L²-convergent restriction
subsequence on every prescribed compact spatial set. -/
theorem Hs.exists_L2_subsequence_on_compact {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (K : Set (Space d)) (hK : IsCompact K) (B : ℝ)
    (u : ℕ → Hs d s) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ v : Lp ℝ 2 (volume : Measure K), ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => compactRestrictL2 K hK (Hs.toL2 s (u (k n))))
        atTop (𝓝 v) := by
  let f := fun n => compactRestrictL2 K hK (Hs.toL2 s (u n))
  have ht : TotallyBounded (Set.range f) := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨T, hT, hnet⟩ := Hs.finite_L2_net_on_compact hd hs hs1 K hK B δ hδ
    refine ⟨T, hT, ?_⟩
    rintro x ⟨n, rfl⟩
    obtain ⟨g, hg, hdist⟩ := hnet (u n) (hu n)
    exact Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨hg, hdist⟩⟩
  obtain ⟨v, _, k, hk, hconv⟩ :=
    (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨v, k, hk, hconv⟩

/-- A compact container captures the full L² norm of zero-exterior data. -/
theorem HsZero.norm_compactRestrictL2_eq (s : ℝ)
    (D K : Set (Space d)) (hK : IsCompact K) (hDK : D ⊆ K)
    (u : HsZero d s D) :
    ‖compactRestrictL2 K hK (Hs.toL2 s (u : Hs d s))‖ =
      ‖Hs.toL2 s (u : Hs d s)‖ := by
  let : MeasureSpace K := Measure.Subtype.measureSpace
  unfold compactRestrictL2
  rw [Lp.norm_compMeasurePreserving]
  have hz : (Hs.toL2 s (u : Hs d s) : Space d → ℝ) =ᵐ[volume.restrict Kᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr hDK)
      (HsZero.exterior_ae_zero s D u)
  have hi := indicator_ae_eq_of_restrict_compl_ae_eq_zero hK.measurableSet hz
  rw [Lp.norm_def, Lp.norm_def]
  rw [← eLpNorm_congr_ae hi,
    eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_ae
      (LpToLpRestrictCLM_coeFn ℝ K (Hs.toL2 s (u : Hs d s))))

/-- Compact restriction preserves distances between zero-exterior spatial
functions when the compact set contains the domain. -/
theorem HsZero.dist_compactRestrictL2_eq (s : ℝ)
    (D K : Set (Space d)) (hK : IsCompact K) (hDK : D ⊆ K)
    (u v : HsZero d s D) :
    dist (compactRestrictL2 K hK (Hs.toL2 s (u : Hs d s)))
      (compactRestrictL2 K hK (Hs.toL2 s (v : Hs d s))) =
      dist (Hs.toL2 s (u : Hs d s)) (Hs.toL2 s (v : Hs d s)) := by
  let : MeasureSpace K := Measure.Subtype.measureSpace
  rw [dist_eq_norm, dist_eq_norm]
  calc
    _ = ‖compactRestrictL2 K hK
        (Hs.toL2 s ((u - v : HsZero d s D) : Hs d s))‖ := by
          simp [compactRestrictL2, Hs.toL2, map_sub]
    _ = ‖Hs.toL2 s ((u - v : HsZero d s D) : Hs d s)‖ :=
      HsZero.norm_compactRestrictL2_eq s D K hK hDK (u - v)
    _ = _ := by simp [Hs.toL2]

/-- Bounded zero-exterior energy sequences on bounded domains have a strongly
convergent spatial L² subsequence. -/
theorem HsZero.exists_L2_subsequence {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (B : ℝ) (u : ℕ → HsZero d s D) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ v : Lp ℝ 2 (volume : Measure (Space d)),
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => Hs.toL2 s (u (k n) : Hs d s)) atTop (𝓝 v) := by
  let K := closure D
  have hK : IsCompact K := hD.isCompact_closure
  obtain ⟨w, k, hk, hconv⟩ := Hs.exists_L2_subsequence_on_compact
    hd hs hs1 K hK B (fun n => (u n : Hs d s)) hu
  have hck : CauchySeq (fun n =>
      compactRestrictL2 K hK (Hs.toL2 s (u (k n) : Hs d s))) := hconv.cauchySeq
  have hc : CauchySeq (fun n => Hs.toL2 s (u (k n) : Hs d s)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hck ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn
    rw [← HsZero.dist_compactRestrictL2_eq s D K hK subset_closure
      (u (k m)) (u (k n))]
    exact hN m hm n hn
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v, k, hk, hv⟩

/-- The inclusion of a bounded zero-exterior energy space into its domain
L² space is a compact linear operator. -/
theorem HsZero.toL2DomainCLM_isCompact {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : Bornology.IsBounded D) :
    IsCompactOperator (HsZero.toL2DomainCLM (d := d) s D) := by
  let T := HsZero.toL2DomainCLM (d := d) s D
  let S := T '' Metric.ball (0 : HsZero d s D) 1
  change IsCompactOperator T
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image T).2
  refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  change IsCompact (closure S)
  apply compact_closure_of_subseq S
  intro y hy
  have hpre (n : ℕ) : ∃ u : HsZero d s D,
      u ∈ Metric.ball 0 1 ∧ T u = y n := by
    obtain ⟨u, hu, heq⟩ := hy n
    exact ⟨u, hu, heq⟩
  choose u huB huEq using hpre
  have hu : ∀ n, ‖u n‖ ≤ (1 : ℝ) := by
    intro n
    have h := huB n
    rw [Metric.mem_ball, dist_zero_right] at h
    exact h.le
  obtain ⟨v, k, hk, hconv⟩ := HsZero.exists_L2_subsequence
    hd hs hs1 D hD 1 u hu
  let vr := LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D v
  have hconvR : Tendsto (fun n => T (u (k n))) atTop (𝓝 vr) := by
    exact (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).continuous.tendsto v |>.comp hconv
  refine ⟨vr, k, hk, ?_⟩
  simpa only [← huEq] using hconvR

/-- The compactly supported localization does not increase the L² norm
relative to the larger regional ball. -/
theorem norm_ballCutoff_toLp_le (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ)
    (hv : MemLp v 2 ((volume : Measure (Space d)).restrict
      (Metric.ball x₀ (2 * R)))) :
    ‖(ballCutoff_mul_memLp_of_ball x₀ R hR hv).toLp
      (fun x => ballCutoff x₀ R hR x * v x)‖ ≤ ‖hv.toLp v‖ := by
  let B := Metric.ball x₀ (2 * R)
  let w := fun x => ballCutoff x₀ R hR x * v x
  have hw := ballCutoff_mul_memLp_of_ball x₀ R hR hv
  have hpoint (x : Space d) : ‖w x‖ ≤ ‖B.indicator v x‖ := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hb := ballCutoff_mem_Icc x₀ R hR x
      dsimp [w]
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1] using
        mul_le_of_le_one_left (abs_nonneg (v x)) hb.2
    · have hxw : w x = 0 := by
        by_contra hne
        have hsupp := ballCutoff_mul_support x₀ R hR v hne
        have : dist x x₀ < 2 * R := by
          have h : dist x x₀ < 3 * R / 4 := hsupp
          linarith
        exact hx this
      simp [Set.indicator_of_notMem hx, hxw]
  have hnorm : eLpNorm w 2 volume ≤ eLpNorm v 2 (volume.restrict B) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact eLpNorm_mono_ae hw.aestronglyMeasurable
      (Filter.Eventually.of_forall hpoint)
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp (hv.toLp v)).eLpNorm_ne_top
  calc
    _ = eLpNorm w 2 volume :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp hw)
    _ ≤ eLpNorm v 2 (volume.restrict B) := hnorm
    _ = _ := (eLpNorm_congr_ae (MemLp.coeFn_toLp hv)).symm

/-- The regional square integral is the squared regional L² norm. -/
theorem regional_l2_integral_sq (B : Set (Space d)) (v : Space d → ℝ)
    (hv : MemLp v 2 ((volume : Measure (Space d)).restrict B)) :
    (∫ x in B, (v x) ^ 2) = ‖hv.toLp v‖ ^ 2 := by
  let f := hv.toLp v
  calc
    (∫ x in B, (v x) ^ 2) = ∫ x in B, (f x) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hv] with x hx
      rw [hx]
    _ = ∫ x in B, inner ℝ (f x) (f x) := by
      congr 1
      funext x
      simp [Real.norm_eq_abs, sq_abs]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

/-- Restrict local energy membership to nested active and interaction sets. -/
theorem MemLocalEnergy.mono {s : ℝ} {D U D' U' : Set (Space d)}
    {v : Space d → ℝ} (hv : MemLocalEnergy s D U v)
    (hD : D' ⊆ D) (hU : U' ⊆ U) : MemLocalEnergy s D' U' v := by
  refine ⟨hv.1.mono_measure (Measure.restrict_mono_set volume hU),
    hv.2.1.mono_measure (Measure.restrict_mono_set volume hD), ?_⟩
  exact lt_of_le_of_lt (fractionalEnergy_mono s v hD hU) hv.2.2

/-- The regional L² and energy bounds descend to any nested interaction region. -/
theorem MemLocalEnergy.mono_bounds {s : ℝ} {D U D' U' : Set (Space d)}
    {v : Space d → ℝ} (hv : MemLocalEnergy s D U v)
    (hD : D' ⊆ D) (hU : U' ⊆ U) :
    ‖((hv.mono hD hU).2.1.toLp v)‖ ≤ ‖hv.2.1.toLp v‖ ∧
      (fractionalEnergy s D' U' v).toReal ≤
        (fractionalEnergy s D U v).toReal := by
  constructor
  · have hle : eLpNorm v 2 (volume.restrict D') ≤
        eLpNorm v 2 (volume.restrict D) :=
      eLpNorm_mono_measure v (Measure.restrict_mono_set volume hD)
    rw [Lp.norm_def, Lp.norm_def]
    simpa only [eLpNorm_congr_ae (MemLp.coeFn_toLp (hv.mono hD hU).2.1),
      eLpNorm_congr_ae (MemLp.coeFn_toLp hv.2.1)] using
      ENNReal.toReal_mono hv.2.1.eLpNorm_ne_top hle
  · exact ENNReal.toReal_mono hv.2.2.ne
      (fractionalEnergy_mono s v hD hU)

/-- Uniform regional L² and interaction-energy bounds give a uniform global
graph-norm bound after localization by the fixed cutoff. -/
theorem regional_cutoff_uniform_Hs_bound {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : ℕ → Space d → ℝ)
    (hv : ∀ n, MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n))
    (B E : ℝ) (hB : ∀ n,
      ‖(hv n).2.1.toLp (v n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n)).toReal ≤ E) :
    ∃ M : ℝ, ∀ n,
      ‖Hs.ofMemHs s (fun x => ballCutoff x₀ R hR x * v n x)
        ((hv n).mul_cutoff_memHs hd hs hs1 x₀ R hR)‖ ≤ M := by
  obtain ⟨C, hC, henergy⟩ :=
    ballCutoff_regional_energy_bound hd hs hs1
  let M := max 1 (B ^ 2 + 2 * E + C * R ^ (-2 * s) * B ^ 2)
  refine ⟨M, ?_⟩
  intro n
  let w := fun x => ballCutoff x₀ R hR x * v n x
  let hw : MemHs s w := (hv n).mul_cutoff_memHs hd hs hs1 x₀ R hR
  have hL : ‖hw.1.toLp w‖ ≤ ‖(hv n).2.1.toLp (v n)‖ :=
    norm_ballCutoff_toLp_le x₀ R hR (v n) (hv n).2.1
  have hE' := henergy x₀ R hR (v n) (hv n)
  rw [regional_l2_integral_sq _ _ (hv n).2.1] at hE'
  have hnorm := Hs.norm_sq_ofMemHs s w hw
  have hB0 : 0 ≤ B := (norm_nonneg ((hv n).2.1.toLp (v n))).trans (hB n)
  have hRpow : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hR.le _
  have hsq : ‖Hs.ofMemHs s w hw‖ ^ 2 ≤ M := by
    have hL' := (hL.trans (hB n))
    have hsqL : ‖hw.1.toLp w‖ ^ 2 ≤ B ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) hB0).2 hL'
    have hsqR : ‖(hv n).2.1.toLp (v n)‖ ^ 2 ≤ B ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) hB0).2 (hB n)
    have hmul : C * R ^ (-2 * s) *
        ‖(hv n).2.1.toLp (v n)‖ ^ 2 ≤ C * R ^ (-2 * s) * B ^ 2 :=
      mul_le_mul_of_nonneg_left hsqR (by positivity)
    have hEb : (fractionalEnergy s Set.univ Set.univ w).toReal ≤
        2 * E + C * R ^ (-2 * s) * B ^ 2 := by
      exact hE'.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hE n) (by norm_num)) hmul)
    rw [hnorm]
    calc
      _ ≤ B ^ 2 + (2 * E + C * R ^ (-2 * s) * B ^ 2) :=
        add_le_add hsqL hEb
      _ = B ^ 2 + 2 * E + C * R ^ (-2 * s) * B ^ 2 := by ring
      _ ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hpos : 0 ≤ ‖Hs.ofMemHs s w hw‖ := norm_nonneg _
  nlinarith

/-- A regional function represented in L² on a strictly smaller closed ball
by its localized global graph element. -/
def regionalClosedBallL2 {s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (r : ℝ)
    (v : Space d → ℝ)
    (hv : MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) v) :
    Lp ℝ 2 (volume : Measure (Metric.closedBall x₀ r)) :=
  compactRestrictL2 (Metric.closedBall x₀ r) (isCompact_closedBall x₀ r)
    (Hs.toL2 s (Hs.ofMemHs s (fun x => ballCutoff x₀ R hR x * v x)
      (hv.mul_cutoff_memHs hd hs hs1 x₀ R hR)))

/-- On the smaller ball the L² representative is the original regional
function, because the chosen cutoff is identically one there. -/
theorem regionalClosedBallL2_ae_eq {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : r ≤ R / 2)
    (v : Space d → ℝ)
    (hv : MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) v) :
    (regionalClosedBallL2 hd hs hs1 x₀ R hR r v hv :
      Metric.closedBall x₀ r → ℝ) =ᵐ[volume]
        (fun x : Metric.closedBall x₀ r => v x) := by
  let K := Metric.closedBall x₀ r
  have hK : IsCompact K := isCompact_closedBall x₀ r
  let : MeasureSpace K := Measure.Subtype.measureSpace
  have hgraph := Hs.ofMemHs_ae s
    (fun x => ballCutoff x₀ R hR x * v x)
    (hv.mul_cutoff_memHs hd hs hs1 x₀ R hR)
  have hsub : (fun x : K =>
      (Hs.toL2 s (Hs.ofMemHs s
        (fun x => ballCutoff x₀ R hR x * v x)
        (hv.mul_cutoff_memHs hd hs hs1 x₀ R hR)) : Space d → ℝ) x) =ᵐ[volume]
      (fun x : K => ballCutoff x₀ R hR x * v x) :=
    (ae_restrict_iff_subtype hK.measurableSet).mp (ae_restrict_of_ae hgraph)
  have hcut : (fun x : K => ballCutoff x₀ R hR x * v x) =
      (fun x : K => v x) := by
    funext x
    rw [ballCutoff_one x₀ R hR (Metric.closedBall_subset_closedBall hr x.property)]
    ring
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    ((ae_restrict_iff_subtype hK.measurableSet).mp
      (LpToLpRestrictCLM_coeFn ℝ K _)) |>.trans
        (hsub.trans (hcut ▸ Filter.EventuallyEq.rfl))

/-- Uniform regional Hˢ bounds on the larger ball yield strong local L²
subsequence convergence on every strictly smaller ball captured by the cutoff. -/
theorem regional_exists_L2_subsequence {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (_hr : 0 < r) (hrR : r ≤ R / 2)
    (v : ℕ → Space d → ℝ)
    (hv : ∀ n, MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n))
    (B E : ℝ) (hB : ∀ n, ‖(hv n).2.1.toLp (v n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n)).toReal ≤ E) :
    ∃ z : Lp ℝ 2 (volume : Measure (Metric.closedBall x₀ r)),
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => regionalClosedBallL2 hd hs hs1 x₀ R hR r
          (v (k n)) (hv (k n))) atTop (𝓝 z) ∧
        ∀ n, (regionalClosedBallL2 hd hs hs1 x₀ R hR r
          (v (k n)) (hv (k n)) : Metric.closedBall x₀ r → ℝ) =ᵐ[volume]
          (fun x : Metric.closedBall x₀ r => v (k n) x) := by
  let K := Metric.closedBall x₀ r
  let hK : IsCompact K := isCompact_closedBall x₀ r
  let u : ℕ → Hs d s := fun n => Hs.ofMemHs s
    (fun x => ballCutoff x₀ R hR x * v n x)
    ((hv n).mul_cutoff_memHs hd hs hs1 x₀ R hR)
  obtain ⟨M, hM⟩ := regional_cutoff_uniform_Hs_bound
    hd hs hs1 x₀ R hR v hv B E hB hE
  obtain ⟨z, k, hk, hconv⟩ := Hs.exists_L2_subsequence_on_compact
    hd hs hs1 K hK M u hM
  refine ⟨z, k, hk, hconv, ?_⟩
  intro n
  exact regionalClosedBallL2_ae_eq hd hs hs1 x₀ R hR r hrR
    (v (k n)) (hv (k n))

/-- A cutoff ball may be centered anywhere inside the larger regional ball;
the same regional bounds control its extracted L² subsequence. -/
theorem regional_exists_L2_subsequence_of_ball_subset {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
    (y : Space d) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : Metric.ball y (2 * ρ) ⊆ Metric.ball x₀ (2 * R))
    (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ / 2)
    (v : ℕ → Space d → ℝ)
    (hv : ∀ n, MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n))
    (B E : ℝ) (hB : ∀ n, ‖(hv n).2.1.toLp (v n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n)).toReal ≤ E) :
    ∃ z : Lp ℝ 2 (volume : Measure (Metric.closedBall y r)),
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => regionalClosedBallL2 hd hs hs1 y ρ hρ r
          (v (k n)) ((hv (k n)).mono hsub hsub)) atTop (𝓝 z) ∧
        ∀ n, (regionalClosedBallL2 hd hs hs1 y ρ hρ r
          (v (k n)) ((hv (k n)).mono hsub hsub) :
          Metric.closedBall y r → ℝ) =ᵐ[volume]
          (fun x : Metric.closedBall y r => v (k n) x) := by
  let hw (n : ℕ) := (hv n).mono hsub hsub
  have hwB (n : ℕ) : ‖(hw n).2.1.toLp (v n)‖ ≤ B :=
    ((hv n).mono_bounds hsub hsub).1.trans (hB n)
  have hwE (n : ℕ) : (fractionalEnergy s (Metric.ball y (2 * ρ))
      (Metric.ball y (2 * ρ)) (v n)).toReal ≤ E :=
    ((hv n).mono_bounds hsub hsub).2.trans (hE n)
  exact regional_exists_L2_subsequence hd hs hs1 y ρ hρ r hr hrρ
    v hw B E hwB hwE

/-- A closed ball strictly inside the data ball has a finite cover by cutoff
patches; each doubled cutoff ball remains inside the data ball. -/
theorem regional_finite_cutoff_cover (x₀ : Space d) (R r : ℝ)
    (hr : r < 2 * R) :
    ∃ t : Finset (Metric.closedBall x₀ r),
      (∀ x ∈ t, 0 < (2 * R - dist (x : Space d) x₀) / 4 ∧
        Metric.ball (x : Space d) (2 * ((2 * R - dist (x : Space d) x₀) / 4)) ⊆
          Metric.ball x₀ (2 * R)) ∧
      Metric.closedBall x₀ r ⊆ ⋃ x ∈ t,
        Metric.ball (x : Space d) ((2 * R - dist (x : Space d) x₀) / 8) := by
  let K := Metric.closedBall x₀ r
  let ρ (x : K) : ℝ := (2 * R - dist (x : Space d) x₀) / 4
  have hρ (x : K) : 0 < ρ x := by
    have hx := Metric.mem_closedBall.mp x.property
    dsimp [ρ]
    linarith
  have hpatch (x : K) : Metric.ball (x : Space d) (2 * ρ x) ⊆
      Metric.ball x₀ (2 * R) := by
    intro z hz
    have hzx := Metric.mem_ball.mp hz
    have htri := dist_triangle z (x : Space d) x₀
    have hx := Metric.mem_closedBall.mp x.property
    apply Metric.mem_ball.mpr
    dsimp [ρ] at hzx
    linarith
  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : Space d) (ρ x / 2) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self
      (by have := hρ ⟨z, hz⟩; positivity)⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall x₀ r).elim_finite_subcover
    (fun x : K => Metric.ball (x : Space d) (ρ x / 2))
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    exact ⟨hρ x, hpatch x⟩
  · have heq (x : K) : ρ x / 2 =
        (2 * R - dist (x : Space d) x₀) / 8 := by
      dsimp [ρ]
      ring
    simp_rw [heq] at ht
    exact ht

attribute [local instance] Measure.Subtype.measureSpace

/-- The original regional function as an L² element on any strictly smaller closed ball. -/
noncomputable def regionalOriginalL2 {d : ℕ} {s : ℝ}
    (x₀ : Space d) (R r : ℝ) (hr : r < 2 * R)
    (v : Space d → ℝ)
    (hv : MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) v) :
    Lp ℝ 2 (volume : Measure (Metric.closedBall x₀ r)) := by
  let K := Metric.closedBall x₀ r
  let B := Metric.ball x₀ (2 * R)
  have hK : IsCompact K := isCompact_closedBall x₀ r
  have hKB : K ⊆ B := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hr)
  have hmem : MemLp v 2 ((volume : Measure (Space d)).restrict K) :=
    hv.2.1.mono_measure (Measure.restrict_mono_set volume hKB)
  letI : MeasureSpace K := Measure.Subtype.measureSpace
  exact Lp.compMeasurePreserving Subtype.val
    (measurePreserving_subtypeVal hK.measurableSet) (hmem.toLp v)

/-- The regional L² element represents the original function on the closed ball. -/
theorem regionalOriginalL2_ae_eq {d : ℕ} {s : ℝ}
    (x₀ : Space d) (R r : ℝ) (hr : r < 2 * R)
    (v : Space d → ℝ)
    (hv : MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) v) :
    (regionalOriginalL2 x₀ R r hr v hv : Metric.closedBall x₀ r → ℝ) =ᵐ[volume]
      (fun x : Metric.closedBall x₀ r => v x) := by
  let K := Metric.closedBall x₀ r
  have hK : IsCompact K := isCompact_closedBall x₀ r
  let : MeasureSpace K := Measure.Subtype.measureSpace
  unfold regionalOriginalL2
  simp only
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    ((ae_restrict_iff_subtype hK.measurableSet).mp
      (MemLp.coeFn_toLp _))

/-- Multiplication by a coefficient at least one controls the L² norm. -/
theorem norm_le_of_ae_factor {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℝ 2 μ) (a : α → ℝ)
    (ha : ∀ x, 1 ≤ a x)
    (hfg : ∀ᵐ x ∂μ, (g : α → ℝ) x = a x * (f : α → ℝ) x) :
    ‖f‖ ≤ ‖g‖ := by
  have hp : ∀ᵐ x ∂μ, ‖(f : α → ℝ) x‖ ≤ ‖(g : α → ℝ) x‖ := by
    filter_upwards [hfg] with x hx
    rw [hx, norm_mul]
    have hax : 1 ≤ ‖a x‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (ha x))] using ha x
    nlinarith [norm_nonneg ((f : α → ℝ) x)]
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable f) hp)

/-- A compact graph sequence controls an L² sequence when their restrictions differ by a fixed
factor at least one. -/
theorem finite_factor_L2_subsequence {d : ℕ} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (K : Set (Space d)) (hK : IsCompact K)
    (a : K → ℝ) (ha : ∀ x, 1 ≤ a x)
    (v : ℕ → Lp ℝ 2 (volume : Measure K))
    (U : ℕ → Hs d s) (M : ℝ) (hU : ∀ n, ‖U n‖ ≤ M)
    (hfactor : ∀ n, (compactRestrictL2 K hK (Hs.toL2 s (U n)) : K → ℝ) =ᵐ[volume]
      (fun x => a x * (v n : K → ℝ) x)) :
    ∃ z : Lp ℝ 2 (volume : Measure K), ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => v (k n)) Filter.atTop (nhds z) := by
  let W (n : ℕ) := compactRestrictL2 K hK (Hs.toL2 s (U n))
  obtain ⟨w, k, hk, hw⟩ := Hs.exists_L2_subsequence_on_compact
    hd hs hs1 K hK M U hU
  have hc : CauchySeq (fun n => v (k n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hsub : ((W (k m) - W (k n) : Lp ℝ 2 (volume : Measure K)) : K → ℝ) =ᵐ[volume]
        (fun x => a x * ((v (k m) - v (k n) : Lp ℝ 2 (volume : Measure K)) : K → ℝ) x) := by
      filter_upwards [Lp.coeFn_sub (W (k m)) (W (k n)),
        Lp.coeFn_sub (v (k m)) (v (k n)),
        hfactor (k m), hfactor (k n)] with x hW hv hfm hfn
      change (W (k m) : K → ℝ) x = _ at hfm
      change (W (k n) : K → ℝ) x = _ at hfn
      rw [hW, hv]
      simp only [Pi.sub_apply]
      rw [hfm, hfn]
      ring
    have hle := norm_le_of_ae_factor (volume : Measure K)
      (v (k m) - v (k n)) (W (k m) - W (k n)) a ha hsub
    have hdist : dist (v (k m)) (v (k n)) ≤ dist (W (k m)) (W (k n)) := by
      simpa only [dist_eq_norm] using hle
    exact hdist.trans_lt (hN m hm n hn)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z, k, hk, hz⟩


/-- Regional bounds on a ball give one strongly convergent L² subsequence on every strictly smaller
closed ball. -/
theorem regional_exists_L2_subsequence_strict {d : ℕ} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
    (r : ℝ) (_hr : 0 < r) (hrR : r < 2 * R)
    (v : ℕ → Space d → ℝ)
    (hv : ∀ n, MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n))
    (B E : ℝ) (hB : ∀ n, ‖(hv n).2.1.toLp (v n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (v n)).toReal ≤ E) :
    ∃ z : Lp ℝ 2 (volume : Measure (Metric.closedBall x₀ r)),
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => regionalOriginalL2 x₀ R r hrR
          (v (k n)) (hv (k n))) atTop (𝓝 z) ∧
        ∀ n, (regionalOriginalL2 x₀ R r hrR (v (k n)) (hv (k n)) :
          Metric.closedBall x₀ r → ℝ) =ᵐ[volume]
            (fun x : Metric.closedBall x₀ r => v (k n) x) := by
  let K := Metric.closedBall x₀ r
  have hK : IsCompact K := isCompact_closedBall x₀ r
  obtain ⟨t, ht, hcover⟩ := regional_finite_cutoff_cover x₀ R r hrR
  let ρ (y : t) : ℝ := (2 * R - dist (y : Space d) x₀) / 4
  have hρ (y : t) : 0 < ρ y := (ht y.val y.property).1
  have hsub (y : t) : Metric.ball (y : Space d) (2 * ρ y) ⊆
      Metric.ball x₀ (2 * R) := (ht y.val y.property).2
  let hloc (n : ℕ) (y : t) := (hv n).mono (hsub y) (hsub y)
  let W (n : ℕ) (y : t) : Hs d s := Hs.ofMemHs s
    (fun x => ballCutoff (y : Space d) (ρ y) (hρ y) x * v n x)
    ((hloc n y).mul_cutoff_memHs hd hs hs1 (y : Space d) (ρ y) (hρ y))
  have hWbound (y : t) : ∃ M : ℝ, ∀ n, ‖W n y‖ ≤ M := by
    have hb (n : ℕ) : ‖(hloc n y).2.1.toLp (v n)‖ ≤ B :=
      ((hv n).mono_bounds (hsub y) (hsub y)).1.trans (hB n)
    have he (n : ℕ) :
        (fractionalEnergy s (Metric.ball (y : Space d) (2 * ρ y))
          (Metric.ball (y : Space d) (2 * ρ y)) (v n)).toReal ≤ E :=
      ((hv n).mono_bounds (hsub y) (hsub y)).2.trans (hE n)
    simpa only [W, hloc] using regional_cutoff_uniform_Hs_bound
      hd hs hs1 (y : Space d) (ρ y) (hρ y) v (fun n => hloc n y)
      B E hb he
  choose M hM using hWbound
  let U (n : ℕ) : Hs d s := ∑ y : t, W n y
  have hU (n : ℕ) : ‖U n‖ ≤ ∑ y : t, M y := by
    calc
      ‖U n‖ ≤ ∑ y : t, ‖W n y‖ := by
        simpa [U] using norm_sum_le (s := Finset.univ) (fun y : t => W n y)
      _ ≤ ∑ y : t, M y := Finset.sum_le_sum (fun y hy => hM y n)
  let a (x : K) : ℝ := ∑ y : t, ballCutoff (y : Space d) (ρ y) (hρ y) x
  have ha (x : K) : 1 ≤ a x := by
    have hx := hcover x.property
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
    let yy : t := ⟨y, hyt⟩
    have hcut : ballCutoff (y : Space d) (ρ yy) (hρ yy) x = 1 := by
      apply ballCutoff_one
      apply Metric.mem_closedBall.mpr
      dsimp [ρ]
      have hh := (Metric.mem_ball.mp hxy).le
      linarith
    have hsum : ballCutoff (y : Space d) (ρ yy) (hρ yy) x ≤ a x := by
      exact Finset.single_le_sum (f := fun z : t =>
        ballCutoff (z : Space d) (ρ z) (hρ z) x)
        (fun z hz => (ballCutoff_mem_Icc (z : Space d) (ρ z) (hρ z) x).1)
        (Finset.mem_univ yy)
    simpa [hcut] using hsum
  let vK (n : ℕ) := regionalOriginalL2 x₀ R r hrR (v n) (hv n)
  let : MeasureSpace K := Measure.Subtype.measureSpace
  have hfactor (n : ℕ) :
      (compactRestrictL2 K hK (Hs.toL2 s (U n)) : K → ℝ) =ᵐ[volume]
        (fun x => a x * (vK n : K → ℝ) x) := by
    have hWrep (y : t) :
        (Hs.toL2 s (W n y) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff (y : Space d) (ρ y) (hρ y) x * v n x) := by
      exact Hs.ofMemHs_ae s _ _
    have hmap : Hs.toL2 s (U n) = ∑ y : t, Hs.toL2 s (W n y) := by
      exact map_sum (Hs.toL2L s) _ _
    have hUrep : (Hs.toL2 s (U n) : Space d → ℝ) =ᵐ[volume]
        (fun x => (∑ y : t, ballCutoff (y : Space d) (ρ y) (hρ y) x) * v n x) := by
      rw [hmap]
      calc
        ((∑ y : t, Hs.toL2 s (W n y) : Lp ℝ 2 volume) : Space d → ℝ)
            =ᵐ[volume] (fun x => ∑ y : t, (Hs.toL2 s (W n y) : Space d → ℝ) x) :=
          by
            filter_upwards [Lp.coeFn_finsetSum Finset.univ
              (fun y : t => Hs.toL2 s (W n y))] with x hx
            simpa only [Finset.sum_apply] using hx
        _ =ᵐ[volume] (fun x => ∑ y : t,
            ballCutoff (y : Space d) (ρ y) (hρ y) x * v n x) :=
          by
            filter_upwards [eventuallyEq_sum (s := Finset.univ)
              (fun y hy => hWrep y)] with x hx
            simpa only [Finset.sum_apply] using hx
        _ =ᵐ[volume] _ := Filter.EventuallyEq.of_eq (funext (fun x => by
          rw [Finset.sum_mul]))
    have hUsub : (fun x : K => (Hs.toL2 s (U n) : Space d → ℝ) x) =ᵐ[volume]
        (fun x : K => a x * v n x) := by
      have hh := (ae_restrict_iff_subtype hK.measurableSet).mp
        (ae_restrict_of_ae hUrep)
      rw [← Measure.Subtype.volume_def] at hh
      change (fun x : K => (Hs.toL2 s (U n) : Space d → ℝ) x) =ᵐ[volume]
        (fun x : K => (∑ y : t, ballCutoff (y : Space d) (ρ y) (hρ y) x) * v n x) at hh
      exact hh
    have hLpre : (compactRestrictL2 K hK (Hs.toL2 s (U n)) : K → ℝ) =ᵐ[volume]
        (fun x : K => (Hs.toL2 s (U n) : Space d → ℝ) x) := by
      exact (Lp.coeFn_compMeasurePreserving _ _).trans
        ((ae_restrict_iff_subtype hK.measurableSet).mp
          (LpToLpRestrictCLM_coeFn ℝ K _))
    have hvrep := regionalOriginalL2_ae_eq x₀ R r hrR (v n) (hv n)
    exact hLpre.trans (hUsub.trans (Filter.EventuallyEq.rfl.mul hvrep.symm))
  obtain ⟨z, k, hk, hconv⟩ := finite_factor_L2_subsequence
    hd hs hs1 K hK a ha vK U (∑ y : t, M y) hU hfactor
  exact ⟨z, k, hk, hconv, fun n => regionalOriginalL2_ae_eq
    x₀ R r hrR (v (k n)) (hv (k n))⟩


/-- Strong spatial L² convergence admits an a.e.-convergent subsequence with the same limit. -/
theorem L2_exists_ae_subsequence
    (u : ℕ → Lp ℝ 2 (volume : Measure (Space d)))
    (v : Lp ℝ 2 (volume : Measure (Space d)))
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => u (k n)) atTop (𝓝 v) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => (u (k n) : Space d → ℝ) x) atTop
          (𝓝 ((v : Space d → ℝ) x)) := by
  obtain ⟨k, hk, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  exact ⟨k, hk, hu.comp hk.tendsto_atTop, hae⟩

/-- Every strong spatial L² limit of zero-exterior graph elements retains its exterior trace. -/
theorem HsZero.exterior_ae_zero_of_L2_limit (s : ℝ) (D : Set (Space d))
    (u : ℕ → HsZero d s D)
    (v : Lp ℝ 2 (volume : Measure (Space d)))
    (hu : Tendsto (fun n => Hs.toL2 s (u n : Hs d s)) atTop (𝓝 v)) :
    (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
  have hlim : Tendsto (fun n => hsExteriorCLM s D (u n : Hs d s)) atTop
      (𝓝 (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Dᶜ v)) := by
    exact (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Dᶜ).continuous.tendsto v |>.comp hu
  have hz : ∀ n, hsExteriorCLM s D (u n : Hs d s) = 0 := fun n => (u n).property
  have hzero : LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Dᶜ v = 0 := by
    symm
    apply tendsto_nhds_unique _ hlim
    simpa only [hz] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (volume.restrict Dᶜ))) atTop (𝓝 0))
  have hre := LpToLpRestrictCLM_coeFn ℝ Dᶜ v
  rw [hzero] at hre
  exact hre.symm.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
    (μ := (volume : Measure (Space d)).restrict Dᶜ))

/-- Fatou lower semicontinuity on the actual a.e. limiting difference field. -/
theorem fractionalEnergy_liminf_le_of_ae (s : ℝ)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    fractionalEnergy s Set.univ Set.univ v ≤
      liminf (fun n => fractionalEnergy s Set.univ Set.univ (u n)) atTop := by
  let F : ℕ → Space d × Space d → ℝ≥0∞ :=
    fun n => fractionalEnergyIntegrand s (u n)
  have hF : ∀ n, AEMeasurable (F n)
      (volume : Measure (Space d × Space d)) :=
    fun n => aemeasurable_fractionalEnergyIntegrand s (hu n)
  have haeTrue : (fun x : Space d =>
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) =ᵐ[volume]
      (fun _ => True) := by
    filter_upwards [hae] with x hx
    exact propext ⟨fun _ => trivial, fun _ => hx⟩
  have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      Tendsto (fun n => F n z) atTop
        (𝓝 (fractionalEnergyIntegrand s v z)) := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae haeTrue haeTrue] with z hz
    have hx : Tendsto (fun n => u n z.1) atTop (𝓝 (v z.1)) := hz.1.symm ▸ trivial
    have hy : Tendsto (fun n => u n z.2) atTop (𝓝 (v z.2)) := hz.2.symm ▸ trivial
    dsimp [F, fractionalEnergyIntegrand]
    exact ENNReal.tendsto_ofReal
      (((hx.sub hy).pow 2).div_const _)
  have hfatou := lintegral_liminf_le' (u := atTop)
    (μ := (volume : Measure (Space d × Space d))) hF
  have hlimit : (fun z => liminf (fun n => F n z) atTop) =ᵐ[volume]
      fractionalEnergyIntegrand s v := by
    filter_upwards [hpair] with z hz
    exact hz.liminf_eq
  rw [lintegral_congr_ae hlimit] at hfatou
  simpa [fractionalEnergy, F, fractionalEnergyIntegrand] using hfatou

/-- The Hilbert energy norm is lower semicontinuous along weakly convergent
sequences, in the uniform-bound form used by minimization arguments. -/
theorem Hs.norm_le_of_weak_tendsto_bound (s : ℝ) (u : ℕ → Hs d s)
    (v : Hs d s) (C : ℝ)
    (hweak : ∀ w : Hs d s,
      Tendsto (fun n => ⟪u n, w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ))
    (hbound : ∀ n, ‖u n‖ ≤ C) : ‖v‖ ≤ C := by
  have hinner : ⟪v, v⟫_ℝ ≤ C * ‖v‖ := by
    apply le_of_tendsto (hweak v)
    exact Filter.Eventually.of_forall (fun n =>
      (real_inner_le_norm (u n) v).trans
        (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg v)))
  rw [real_inner_self_eq_norm_sq] at hinner
  by_cases hv : ‖v‖ = 0
  · have hC : 0 ≤ C := le_trans (norm_nonneg (u 0)) (hbound 0)
    simpa [hv] using hC
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    nlinarith

/-- A strong spatial limit with a uniform fractional-energy bound belongs to the
same zero-exterior graph space. The energy estimate uses the a.e. subsequence
of the given strong limit, so the representative and the exterior trace agree. -/
theorem HsZero.of_L2_limit_of_energy_bound (s : ℝ) (D : Set (Space d))
    (u : ℕ → HsZero d s D)
    (v : Lp ℝ 2 (volume : Measure (Space d)))
    (E : ℝ≥0∞) (hE : E < ⊤)
    (hu : Tendsto (fun n => Hs.toL2 s (u n : Hs d s)) atTop (𝓝 v))
    (hbound : ∀ n, fractionalEnergy s Set.univ Set.univ
      (Hs.toL2 s (u n : Hs d s) : Space d → ℝ) ≤ E) :
    ∃ w : HsZero d s D,
      Hs.toL2 s (w : Hs d s) = v ∧
      fractionalEnergy s Set.univ Set.univ (v : Space d → ℝ) ≤ E := by
  obtain ⟨k, hk, _, hae⟩ := L2_exists_ae_subsequence
    (fun n => Hs.toL2 s (u n : Hs d s)) v hu
  have hfatou := fractionalEnergy_liminf_le_of_ae s
    (fun n => (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ))
    (v : Space d → ℝ) (fun n =>
      (Lp.aestronglyMeasurable (Hs.toL2 s (u (k n) : Hs d s))).aemeasurable) hae
  have hlim : liminf (fun n => fractionalEnergy s Set.univ Set.univ
      (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ)) atTop ≤ E := by
    calc
      _ ≤ liminf (fun _ : ℕ => E) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall (fun n => hbound (k n)))
      _ = E := liminf_const E
  have hvE : fractionalEnergy s Set.univ Set.univ (v : Space d → ℝ) ≤ E :=
    hfatou.trans hlim
  have hv : MemHs s (v : Space d → ℝ) := ⟨Lp.memLp v, lt_of_le_of_lt hvE hE⟩
  let w := HsZero.ofMemHs s D (v : Space d → ℝ) hv
    (HsZero.exterior_ae_zero_of_L2_limit s D u v hu)
  refine ⟨w, ?_, hvE⟩
  exact Lp.ext (Hs.ofMemHs_ae s (v : Space d → ℝ) hv)

/-- The usual uniform graph-norm bound supplies the finite energy bound needed
to identify a strong L² limit as a zero-exterior energy element. -/
theorem HsZero.of_L2_limit_of_norm_bound (s : ℝ) (D : Set (Space d))
    (u : ℕ → HsZero d s D)
    (v : Lp ℝ 2 (volume : Measure (Space d))) (C : ℝ)
    (hu : Tendsto (fun n => Hs.toL2 s (u n : Hs d s)) atTop (𝓝 v))
    (hbound : ∀ n, ‖u n‖ ≤ C) :
    ∃ w : HsZero d s D,
      Hs.toL2 s (w : Hs d s) = v ∧
      fractionalEnergy s Set.univ Set.univ (v : Space d → ℝ) ≤
        ENNReal.ofReal (C ^ 2) := by
  apply HsZero.of_L2_limit_of_energy_bound s D u v
    (ENNReal.ofReal (C ^ 2)) ENNReal.ofReal_lt_top hu
  intro n
  have hfinite : fractionalEnergy s Set.univ Set.univ
      (Hs.toL2 s (u n : Hs d s) : Space d → ℝ) ≠ ⊤ :=
    (Hs.memHs_rep s (u n : Hs d s)).2.ne
  have hsq := Hs.norm_sq_eq_energy s (u n : Hs d s)
  have hn : ‖(u n : Hs d s)‖ ≤ C := by simpa using hbound n
  have hC : 0 ≤ C := (norm_nonneg (u n)).trans (hbound n)
  have hr : (fractionalEnergy s Set.univ Set.univ
      (Hs.toL2 s (u n : Hs d s) : Space d → ℝ)).toReal ≤ C ^ 2 := by
    nlinarith [sq_nonneg ‖Hs.toL2 s (u n : Hs d s)‖,
      norm_nonneg (u n : Hs d s)]
  exact (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).1
    (by simpa [ENNReal.toReal_ofReal (sq_nonneg C)] using hr)

end MathLeanDirichletHeatKernelBounds.Internal
