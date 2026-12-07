/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts

/-! Inward translation of compactly localized functions in a boundary graph chart. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

/-- A compact support lies in the closed epigraph within a smaller chart box.
The weak inequality permits the support to meet the physical boundary. -/
def ChartSupported {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (R : ℝ)
    (v : Space d → ℝ) : Prop :=
  ∀ x ∈ tsupport v, ∃ y : TangentPlane c.normal, ∃ r : ℝ,
    x = z + tangentNormalMap c.normal (y, r) ∧
    ‖y‖ ≤ R ∧ |r| ≤ R ∧ c.graph y ≤ r

/-- The closed epigraph inside a compact coordinate box of a chart. -/
def chartClosedEpigraph {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (R : ℝ) : Set (Space d) :=
  (fun p : TangentPlane c.normal × ℝ => z + tangentNormalMap c.normal p) ''
    {p | ‖p.1‖ ≤ R ∧ |p.2| ≤ R ∧ c.graph p.1 ≤ p.2}

/-- The localized closed epigraph is compact, so pointwise zero outside it
also controls the topological support. -/
theorem chartClosedEpigraph_isCompact
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (R : ℝ) (hR : R < c.radius) :
    IsCompact (chartClosedEpigraph c R) := by
  let S : Set (TangentPlane c.normal × ℝ) :=
    closedBall 0 R ×ˢ Icc (-R) R
  have hS : IsClosed S := isClosed_closedBall.prod isClosed_Icc
  have hScomp : IsCompact S :=
    (isCompact_closedBall (0 : TangentPlane c.normal) R).prod
      (isCompact_Icc : IsCompact (Icc (-R) R))
  have hsub : S ⊆ {p | ‖p.1‖ < c.radius} := by
    intro p hp
    exact lt_of_le_of_lt (by simpa only [S, mem_prod, mem_closedBall_zero_iff] using hp.1) hR
  have hgraph : ContinuousOn (fun p : TangentPlane c.normal × ℝ => c.graph p.1) S := by
    apply c.graph_contDiffOn.continuousOn.comp (continuous_fst.continuousOn)
    intro p hp
    simpa only [mem_ball_zero_iff] using (show ‖p.1‖ < c.radius from hsub hp)
  have hE : IsClosed {p : TangentPlane c.normal × ℝ |
      p ∈ S ∧ c.graph p.1 ≤ p.2} :=
    hS.isClosed_le hgraph continuousOn_snd
  have hEcomp : IsCompact {p : TangentPlane c.normal × ℝ |
      p ∈ S ∧ c.graph p.1 ≤ p.2} := hScomp.of_isClosed_subset hE (fun _ h => h.1)
  have himage : IsCompact ((fun p : TangentPlane c.normal × ℝ =>
      z + tangentNormalMap c.normal p) ''
      {p | p ∈ S ∧ c.graph p.1 ≤ p.2}) :=
    hEcomp.image (continuous_const.add (tangentNormalMap c.normal).continuous)
  convert himage using 1
  ext x
  simp only [chartClosedEpigraph, mem_image, mem_ofPred_eq, S, mem_prod,
    mem_closedBall_zero_iff, mem_Icc, abs_le]
  aesop

/-- A function vanishing pointwise outside the localized closed epigraph
has exactly the support condition needed for the inward shift. -/
theorem ChartSupported.of_support_subset
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (R : ℝ) (hR : R < c.radius)
    (v : Space d → ℝ)
    (hv : Function.support v ⊆ chartClosedEpigraph c R) :
    ChartSupported c R v := by
  have hclosed := (chartClosedEpigraph_isCompact c R hR).isClosed
  have hts : tsupport v ⊆ chartClosedEpigraph c R :=
    closure_minimal hv hclosed
  intro x hx
  obtain ⟨⟨y, r⟩, hp, heq⟩ := hts hx
  exact ⟨y, r, heq.symm, hp.1, hp.2.1, hp.2.2⟩

/-- An inward shift of a function supported in the closed chart epigraph has
its closed support in the domain, including when the original support meets
the graph. -/
theorem chart_inward_shift_tsupport
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (R t : ℝ)
    (hR : R < c.radius) (ht : 0 < t) (hRt : R + t < c.radius)
    (v : Space d → ℝ) (hv : ChartSupported c R v) :
    tsupport (fun x => v (x - t • c.normal)) ⊆ Ω := by
  intro x hx
  have hpre : x - t • c.normal ∈ tsupport v := by
    have hcont : Continuous (fun x : Space d => x - t • c.normal) :=
      continuous_id.sub continuous_const
    exact (tsupport_comp_subset_preimage v hcont) hx
  obtain ⟨y, r, heq, hy, hr, hgraph⟩ := hv _ hpre
  have hy' : ‖y‖ < c.radius := lt_of_le_of_lt hy hR
  have hrlo : -R ≤ r := (abs_le.mp hr).1
  have hrhi : r ≤ R := (abs_le.mp hr).2
  have hrt : |r + t| < c.radius := by
    apply abs_lt.mpr
    constructor
    · have hpos : 0 < c.radius := c.radius_pos
      linarith
    · have := hRt
      linarith
  have hmem := (c.mem_iff y hy' (r + t) hrt).2 (lt_of_le_of_lt hgraph (lt_add_of_pos_right r ht))
  convert hmem using 1
  calc
    x = (x - t • c.normal) + t • c.normal := by abel
    _ = z + tangentNormalMap c.normal (y, r + t) := by
      rw [heq, tangentNormalMap_apply, tangentNormalMap_apply, add_smul]
      abel

/-- Translating compact concrete data preserves compact support. -/
theorem chart_shift_compact {d : ℕ} (v : Space d → ℝ)
    (hvc : HasCompactSupport v) (h : Space d) :
    HasCompactSupport (fun x => v (x - h)) := by
  simpa only [Function.comp_def, Homeomorph.coe_subRight] using
    hvc.comp_homeomorph (Homeomorph.subRight h)

/-- The entire closed support of the inward translate has a uniform positive
metric buffer from the complement. -/
theorem chart_shift_positive_buffer
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R t : ℝ)
    (hR : R < c.radius) (ht : 0 < t) (hRt : R + t < c.radius)
    (v : Space d → ℝ) (hvc : HasCompactSupport v)
    (hv : ChartSupported c R v) :
    ∃ δ : ℝ, 0 < δ ∧
      thickening δ (tsupport (fun x => v (x - t • c.normal))) ⊆ Ω := by
  exact (chart_shift_compact v hvc _).exists_thickening_subset_open hΩ
    (chart_inward_shift_tsupport c R t hR ht hRt v hv)

/-- A chart support condition supplies a compact set strictly inside the
domain that contains the inward translate in its interior. -/
theorem chart_shift_compact_buffer
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R t : ℝ)
    (hR : R < c.radius) (ht : 0 < t) (hRt : R + t < c.radius)
    (v : Space d → ℝ) (hvc : HasCompactSupport v)
    (hv : ChartSupported c R v) :
    ∃ K : Set (Space d), IsCompact K ∧
      tsupport (fun x => v (x - t • c.normal)) ⊆ interior K ∧ K ⊆ Ω := by
  let w : Space d → ℝ := fun x => v (x - t • c.normal)
  have hwc : HasCompactSupport w := chart_shift_compact v hvc _
  obtain ⟨δ, hδ, hthick⟩ :=
    hwc.exists_cthickening_subset_open hΩ
      (chart_inward_shift_tsupport c R t hR ht hRt v hv)
  refine ⟨cthickening δ (tsupport w), hwc.cthickening, ?_, hthick⟩
  exact (self_subset_thickening hδ _).trans
    (thickening_subset_interior_cthickening δ _)

/-- The concrete inward translates converge in the full Gagliardo graph norm. -/
theorem chart_shift_tendsto_Hs {d : ℕ} (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (ν : Space d) :
    Tendsto (fun t : ℝ =>
      Hs.ofMemHs s (fun x => v (x - t • ν))
        (by simpa only [sub_eq_add_neg, add_comm] using
          MemHs.translate s (-(t • ν)) v hv))
      (𝓝 0) (𝓝 (Hs.ofMemHs s v hv)) := by
  have harg : Tendsto (fun t : ℝ => -(t • ν)) (𝓝 0) (𝓝 (0 : Space d)) := by
    have hc : Continuous (fun t : ℝ => -(t • ν)) :=
      ((continuous_id : Continuous (fun t : ℝ => t)).smul
        (continuous_const : Continuous (fun _ : ℝ => ν))).neg
    simpa using hc.tendsto (0 : ℝ)
  have hlim := (Hs.tendsto_translate_zero s (Hs.ofMemHs s v hv)).comp harg
  have heq (t : ℝ) :
      Hs.ofMemHs s (fun x => v (x - t • ν))
        (by simpa only [sub_eq_add_neg, add_comm] using
          MemHs.translate s (-(t • ν)) v hv) =
        Hs.translate s (-(t • ν)) (Hs.ofMemHs s v hv) := by
    apply (Hs.ofMemHs_eq_iff s _ _ _).2
    have hrep := Hs.ofMemHs_ae s v hv
    have hshift := ((measurePreserving_vadd (-(t • ν))
      (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually hrep)
    filter_upwards [Hs.translate_toL2_ae s (-(t • ν)) (Hs.ofMemHs s v hv), hshift]
      with x hx hy
    simpa only [vadd_eq_add, sub_eq_add_neg, add_comm] using hx.trans hy
  exact hlim.congr' (Filter.Eventually.of_forall fun t => (heq t).symm)

/-- For each full-space Hˢ tolerance, shift inward and then mollify inside a
compact domain buffer. -/
theorem chart_exists_smooth_approximation
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R : ℝ)
    (hR : R < c.radius) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v)
    (hchart : ChartSupported c R v) (η : ℝ) (hη : 0 < η) :
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < η := by
  have hmargin : 0 < c.radius - R := sub_pos.mpr hR
  have hshift := (chart_shift_tendsto_Hs s v hv c.normal).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have herr := hshift.eventually
    (Metric.ball_mem_nhds (Hs.ofMemHs s v hv) (half_pos hη))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < c.radius - R :=
    (eventually_lt_nhds hmargin).filter_mono inf_le_left
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htR, hterr⟩ := (hpos.and (hsmall.and herr)).exists
  let w : Space d → ℝ := fun x => v (x - t • c.normal)
  have hw : MemHs s w := by
    dsimp [w]
    simpa only [sub_eq_add_neg, add_comm] using
      MemHs.translate s (-(t • c.normal)) v hv
  have hwc : HasCompactSupport w := chart_shift_compact v hvc _
  have hRt : R + t < c.radius := by linarith
  obtain ⟨δ, hδ, _⟩ :=
    chart_shift_positive_buffer c hΩ R t hR ht hRt v hvc hchart
  obtain ⟨K, hK, hKvc, hKΩ⟩ :=
    chart_shift_compact_buffer c hΩ R t hR ht hRt v hvc hchart
  obtain ⟨ε, hε, _, hsmooth, hcompact, hsupport, hmoll⟩ :=
    hsMollify_exists_approximation_in_compact hd hs hs1 w hw hwc K hK hKvc
      (η / 2) (δ / 2) (half_pos hη) (half_pos hδ)
  refine ⟨hsMollify ε hε w, hsMollify_memHs s ε hε w hw,
    hsmooth, hcompact, hsupport.trans hKΩ, ?_⟩
  have hterr' : ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < η / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm, w] using hterr
  calc
    ‖Hs.ofMemHs s (hsMollify ε hε w) (hsMollify_memHs s ε hε w hw) -
        Hs.ofMemHs s v hv‖ =
      ‖(Hs.ofMemHs s (hsMollify ε hε w) (hsMollify_memHs s ε hε w hw) -
          Hs.ofMemHs s w hw) +
        (Hs.ofMemHs s w hw - Hs.ofMemHs s v hv)‖ := by congr 1; abel
    _ ≤ _ + _ := norm_add_le _ _
    _ < η := by linarith

/-- Smooth compact functions with actual closed support in the domain
approximate compact chart-localized data in the full Hˢ norm. The order
assumptions include the critical case `s = 1/2`. -/
theorem chart_smoothCompact_exists_seq_tendsto_Hs
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R : ℝ)
    (hR : R < c.radius) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v)
    (hchart : ChartSupported c R v) :
    ∃ a : ℕ → Hs d s,
      (∀ n, ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
        a n = Hs.ofMemHs s w hw) ∧
      Tendsto a atTop (𝓝 (Hs.ofMemHs s v hv)) := by
  have happrox (n : ℕ) :
      ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
        ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < 1 / (n + 1 : ℝ) :=
    chart_exists_smooth_approximation hd s hs hs1 c hΩ R hR v hv hvc hchart
      _ (by positivity)
  choose w hw hsmooth hcompact hsupport herr using happrox
  refine ⟨fun n => Hs.ofMemHs s (w n) (hw n), ?_, ?_⟩
  · intro n
    exact ⟨w n, hw n, hsmooth n, hcompact n, hsupport n, rfl⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, ?_⟩
  intro n hn
  have hbound : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
    gcongr
  have hnorm := herr n
  simpa only [dist_eq_norm] using lt_of_lt_of_le hnorm (le_trans hbound hN.le)

/-- Pointwise vanishing outside a compact chart epigraph suffices for the
support condition, including support that touches the graph boundary. -/
theorem chart_zeroExterior_exists_seq_tendsto_Hs
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R : ℝ)
    (hR : R < c.radius) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : ∀ x ∉ chartClosedEpigraph c R, v x = 0) :
    ∃ a : ℕ → Hs d s,
      (∀ n, ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
        a n = Hs.ofMemHs s w hw) ∧
      Tendsto a atTop (𝓝 (Hs.ofMemHs s v hv)) := by
  have hsupport : Function.support v ⊆ chartClosedEpigraph c R := by
    intro x hx
    by_contra hnot
    exact hx (hzero x hnot)
  have hvc : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      (chartClosedEpigraph_isCompact c R hR) hsupport
  exact chart_smoothCompact_exists_seq_tendsto_Hs hd s hs hs1 c hΩ R hR
    v hv hvc (ChartSupported.of_support_subset c R hR v hsupport)

end MathLeanDirichletHeatKernelBounds.Internal
