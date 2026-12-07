/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryApproximation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactBoundaryAtlas

/-! Full-Hˢ approximation for interior data and assembly with a boundary-chart piece. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

/-- Subtraction preserves the concrete full-space fractional energy class. -/
theorem MemHs.sub {d : ℕ} (s : ℝ) {v w : Space d → ℝ}
    (hv : MemHs s v) (hw : MemHs s w) : MemHs s (v - w) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hv.add s (hw.smul s (-1))

/-- Concrete subtraction agrees with subtraction in the graph Hilbert space. -/
theorem Hs.ofMemHs_sub {d : ℕ} (s : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    Hs.ofMemHs s (v - w) (hv.sub s hw) =
      Hs.ofMemHs s v hv - Hs.ofMemHs s w hw := by
  apply Hs.toL2_injective s
  exact MemLp.toLp_sub hv.1 hw.1

/-- A zero-exterior graph element has a concrete finite-energy representative
that vanishes at every exterior point. This changes only an a.e. representative
and therefore preserves the full graph element. -/
theorem HsZero.exists_pointwise_zero_rep
    {d : ℕ} (s : ℝ) {Ω : Set (Space d)} (hΩ : MeasurableSet Ω)
    (u : HsZero d s Ω) :
    ∃ v : Space d → ℝ, ∃ hv : MemHs s v,
      (∀ x ∉ Ω, v x = 0) ∧ Hs.ofMemHs s v hv = (u : Hs d s) := by
  let f : Space d → ℝ := Hs.toL2 s (u : Hs d s)
  let v : Space d → ℝ := Ω.indicator f
  have hzero : ∀ x ∉ Ω, v x = 0 := by
    intro x hx
    exact Set.indicator_of_notMem hx f
  have hae : v =ᵐ[(volume : Measure (Space d))] f :=
    indicator_ae_eq_of_restrict_compl_ae_eq_zero hΩ
      (HsZero.exterior_ae_zero s Ω u)
  have hf : MemHs s f := Hs.memHs_rep s (u : Hs d s)
  have hv : MemHs s v := by
    refine ⟨MemLp.ae_eq hae.symm hf.1, ?_⟩
    rw [fractionalEnergy_congr_ae s univ univ hae]
    exact hf.2
  refine ⟨v, hv, hzero, ?_⟩
  apply (Hs.ofMemHs_eq_iff s v hv _).2
  exact hae.symm

/-- Every zero-exterior element can be localized by expanding smooth ball
cutoffs. Each localized representative still vanishes pointwise outside the
domain, has compact support, and converges in the full graph norm. -/
theorem HsZero.exists_compact_zero_localizations
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    {Ω : Set (Space d)} (hΩ : MeasurableSet Ω) (u : HsZero d s Ω) :
    ∃ v : ℕ → Space d → ℝ, ∃ hv : ∀ n, MemHs s (v n),
      (∀ n, HasCompactSupport (v n)) ∧
      (∀ n x, x ∉ Ω → v n x = 0) ∧
      Tendsto (fun n => Hs.ofMemHs s (v n) (hv n)) atTop (𝓝 (u : Hs d s)) := by
  obtain ⟨f, hf, hfzero, hfrep⟩ := HsZero.exists_pointwise_zero_rep s hΩ u
  let v (n : ℕ) (x : Space d) :=
    ballCutoff 0 ((n : ℝ) + 1) (by positivity) x * f x
  let hv (n : ℕ) : MemHs s (v n) :=
    hf.mul_cutoff hd hs hs1 0 ((n : ℝ) + 1) (by positivity)
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro n
    exact (ballCutoff_hasCompactSupport 0 ((n : ℝ) + 1) (by positivity)).mul_right
  · intro n x hx
    simp [v, hfzero x hx]
  · rw [← hfrep]
    exact ballCutoff_mul_tendsto_Hs hd s hs hs1 f hf

/-- An exterior-zero function with closed support in a sufficiently small ball
automatically satisfies the closed-epigraph support condition of its chart. -/
theorem ChartSupported.of_tsupport_closedBall
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω)
    (R : ℝ) (hR : R < c.radius) (v : Space d → ℝ)
    (hzero : ∀ x ∉ Ω, v x = 0)
    (hball : tsupport v ⊆ closedBall z R) :
    ChartSupported c R v := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let f : Space d → TangentPlane c.normal × ℝ :=
    fun q => WithLp.ofLp (e.symm (q - z))
  have hcoord (q : Space d) : q = z + tangentNormalMap c.normal (f q) := by
    have h := tangentNormalIsometry_apply c.normal c.normal_unit (f q)
    have h' : e (WithLp.toLp 2 (f q)) = q - z := by
      change e (WithLp.toLp 2 (WithLp.ofLp (e.symm (q - z)))) = q - z
      simp
    rw [h'] at h
    rw [← h]
    abel
  have hsupp : Function.support v ⊆ Ω := by
    intro x hx
    by_contra hnot
    exact hx (hzero x hnot)
  intro x hx
  let p := f x
  have hxcl : x ∈ closure Ω := closure_mono hsupp hx
  have hxball := hball hx
  have hxnorm : ‖x - z‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hxball
  have hpNorm : ‖(WithLp.toLp 2 p : WithLp 2 (TangentPlane c.normal × ℝ))‖ =
      ‖x - z‖ := by
    change ‖e.symm (x - z)‖ = ‖x - z‖
    exact e.symm.norm_map _
  have hybound : ‖p.1‖ ≤ R := by
    calc
      ‖p.1‖ ≤ ‖(WithLp.toLp 2 p : WithLp 2 (TangentPlane c.normal × ℝ))‖ :=
        WithLp.norm_fst_le (TangentPlane c.normal) _
      _ = ‖x - z‖ := hpNorm
      _ ≤ R := hxnorm
  have hrbound : |p.2| ≤ R := by
    calc
      |p.2| = ‖p.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(WithLp.toLp 2 p : WithLp 2 (TangentPlane c.normal × ℝ))‖ :=
        WithLp.norm_snd_le (TangentPlane c.normal) _
      _ = ‖x - z‖ := hpNorm
      _ ≤ R := hxnorm
  have hy : ‖p.1‖ < c.radius := lt_of_le_of_lt hybound hR
  have hr : |p.2| < c.radius := lt_of_le_of_lt hrbound hR
  have hgraph : c.graph p.1 ≤ p.2 := by
    by_cases hxΩ : x ∈ Ω
    · exact (c.mem_iff p.1 hy p.2 hr).1 (hcoord x ▸ hxΩ) |>.le
    · have hfront : x ∈ frontier Ω := by
        simpa only [frontier, hΩ.interior_eq] using
          (show x ∈ closure Ω \ Ω from ⟨hxcl, hxΩ⟩)
      exact le_of_eq (c.frontier_eq_graph_in_box hΩ p.1 hy p.2 hr
        (hcoord x ▸ hfront)).symm
  exact ⟨p.1, p.2, hcoord x, hybound, hrbound, hgraph⟩

/-- A ball cutoff of pointwise zero-exterior data is a concrete chart piece.
Its full Hˢ approximation has closed support inside the domain. -/
theorem chart_cutoff_exists_smooth_approximation
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω)
    (r : ℝ) (hr : 0 < r) (hsmall : 3 * r / 4 < c.radius)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ x ∉ Ω, v x = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw -
        Hs.ofMemHs s (fun x => ballCutoff z r hr x * v x)
          (hv.mul_cutoff hd hs hs1 z r hr)‖ < η := by
  let q : Space d → ℝ := fun x => ballCutoff z r hr x * v x
  have hq : MemHs s q := hv.mul_cutoff hd hs hs1 z r hr
  have hqSupport : Function.support q ⊆ closedBall z (3 * r / 4) :=
    (ballCutoff_mul_support z r hr v).trans ball_subset_closedBall
  have hqc : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (3 * r / 4))
      hqSupport
  have hqball : tsupport q ⊆ closedBall z (3 * r / 4) :=
    closure_minimal hqSupport isClosed_closedBall
  have hqzero : ∀ x ∉ Ω, q x = 0 := by
    intro x hx
    simp [q, hzero x hx]
  have hqchart : ChartSupported c (3 * r / 4) q :=
    ChartSupported.of_tsupport_closedBall c hΩ _ hsmall q hqzero hqball
  exact chart_exists_smooth_approximation hd s hs hs1 c hΩ _ hsmall
    q hq hqc hqchart η hη

/-- Compactly supported data whose closed support is already in the open domain
can be mollified while retaining closed support inside the domain. -/
theorem interior_exists_smooth_approximation
    {d : ℕ} {Ω : Set (Space d)}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsOpen Ω) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v)
    (hinside : tsupport v ⊆ Ω) (η : ℝ) (hη : 0 < η) :
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < η := by
  obtain ⟨δ, hδ, hKΩ⟩ :=
    hvc.exists_cthickening_subset_open hΩ hinside
  let K := cthickening δ (tsupport v)
  have hKcompact : IsCompact K := hvc.cthickening
  have hKinterior : tsupport v ⊆ interior K := by
    intro x hx
    exact (self_subset_thickening hδ _).trans
      (thickening_subset_interior_cthickening δ _) hx
  obtain ⟨ε, hε, _, hsmooth, hcompact, hsupport, herr⟩ :=
    hsMollify_exists_approximation_in_compact hd hs hs1 v hv hvc K hKcompact
      hKinterior η 1 hη (by norm_num)
  exact ⟨hsMollify ε hε v, hsMollify_memHs s ε hε v hv,
    hsmooth, hcompact, hsupport.trans hKΩ, herr⟩

/-- The sum of a chart-localized zero-exterior function and compactly supported
interior data has a smooth, compact, domain-supported approximation in full Hˢ. -/
theorem chart_add_interior_exists_smooth_approximation
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R : ℝ)
    (hR : R < c.radius) (v u : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v)
    (hchart : ChartSupported c R v)
    (hu : MemHs s u) (huc : HasCompactSupport u)
    (huinside : tsupport u ⊆ Ω) (η : ℝ) (hη : 0 < η) :
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw - Hs.ofMemHs s (v + u) (hv.add s hu)‖ < η := by
  obtain ⟨wv, hwv, hsv, hcv, htv, hev⟩ :=
    chart_exists_smooth_approximation hd s hs hs1 c hΩ R hR v hv hvc hchart
      (η / 2) (half_pos hη)
  obtain ⟨wu, hwu, hsu, hcu, htu, heu⟩ :=
    interior_exists_smooth_approximation hd s hs hs1 hΩ u hu huc huinside
      (η / 2) (half_pos hη)
  refine ⟨wv + wu, hwv.add s hwu, hsv.add hsu, hcv.add hcu,
    (tsupport_add wv wu).trans ?_, ?_⟩
  · exact union_subset htv htu
  · rw [Hs.ofMemHs_add s wv wu hwv hwu,
      Hs.ofMemHs_add s v u hv hu]
    calc
      ‖(Hs.ofMemHs s wv hwv + Hs.ofMemHs s wu hwu) -
          (Hs.ofMemHs s v hv + Hs.ofMemHs s u hu)‖ =
          ‖(Hs.ofMemHs s wv hwv - Hs.ofMemHs s v hv) +
            (Hs.ofMemHs s wu hwu - Hs.ofMemHs s u hu)‖ := by
            congr 1; abel
      _ ≤ _ + _ := norm_add_le _ _
      _ < η := by linarith

/-- Full-Hˢ approximability by concrete smooth compact functions whose closed
supports lie inside `Ω`. This is a property of an Hˢ element, not a field of
the zero-exterior space. -/
def HasSmoothInsideApprox {d : ℕ} (s : ℝ) (Ω : Set (Space d))
    (a : Hs d s) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw - a‖ < η

/-- The zero graph element has a smooth representative supported in every
open set. -/
theorem hasSmoothInsideApprox_zero
    {d : ℕ} (s : ℝ) (Ω : Set (Space d)) :
    HasSmoothInsideApprox s Ω (0 : Hs d s) := by
  intro η hη
  let v : Space d → ℝ := fun _ => 0
  have hae : (Hs.toL2 s (0 : Hs d s) : Space d → ℝ) =ᵐ[volume] v := by
    convert (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d)))) using 1
    rfl
  have hv : MemHs s v := by
    have hf := Hs.memHs_rep s (0 : Hs d s)
    refine ⟨MemLp.ae_eq hae hf.1, ?_⟩
    rw [← fractionalEnergy_congr_ae s univ univ hae]
    exact hf.2
  have heq : Hs.ofMemHs s v hv = 0 := by
    apply (Hs.ofMemHs_eq_iff s v hv 0).2
    exact hae
  refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const
  · apply HasCompactSupport.of_support_subset_isCompact isCompact_empty
    simp [v, Function.support]
  · simp [v, tsupport, Function.support]
  · simpa [heq] using hη

/-- Smooth domain-supported approximability is closed under addition in the
full Gagliardo graph norm. -/
theorem HasSmoothInsideApprox.add
    {d : ℕ} {s : ℝ} {Ω : Set (Space d)} {a b : Hs d s}
    (ha : HasSmoothInsideApprox s Ω a)
    (hb : HasSmoothInsideApprox s Ω b) :
    HasSmoothInsideApprox s Ω (a + b) := by
  intro η hη
  obtain ⟨va, hva, hsa, hca, hta, hea⟩ := ha (η / 2) (half_pos hη)
  obtain ⟨vb, hvb, hsb, hcb, htb, heb⟩ := hb (η / 2) (half_pos hη)
  refine ⟨va + vb, hva.add s hvb, hsa.add hsb, hca.add hcb,
    (tsupport_add va vb).trans (union_subset hta htb), ?_⟩
  rw [Hs.ofMemHs_add s va vb hva hvb]
  calc
    ‖(Hs.ofMemHs s va hva + Hs.ofMemHs s vb hvb) - (a + b)‖ =
        ‖(Hs.ofMemHs s va hva - a) + (Hs.ofMemHs s vb hvb - b)‖ := by
          congr 1; abel
    _ ≤ _ + _ := norm_add_le _ _
    _ < η := by linarith

/-- The approximation property passes from a convergent sequence of graph
elements to its limit, with convergence in the full Hˢ norm. -/
theorem HasSmoothInsideApprox.of_tendsto
    {d : ℕ} {s : ℝ} {Ω : Set (Space d)}
    {a : ℕ → Hs d s} {b : Hs d s}
    (ha : ∀ n, HasSmoothInsideApprox s Ω (a n))
    (hab : Tendsto a atTop (𝓝 b)) : HasSmoothInsideApprox s Ω b := by
  intro η hη
  have hevent : ∀ᶠ n in atTop, ‖a n - b‖ < η / 2 := by
    have hball := hab.eventually (Metric.ball_mem_nhds b (half_pos hη))
    simpa only [Metric.mem_ball, dist_eq_norm] using hball
  obtain ⟨n, hn⟩ := hevent.exists
  obtain ⟨w, hw, hsmooth, hcompact, hinside, hnear⟩ :=
    ha n (η / 2) (half_pos hη)
  refine ⟨w, hw, hsmooth, hcompact, hinside, ?_⟩
  calc
    ‖Hs.ofMemHs s w hw - b‖ ≤
        ‖Hs.ofMemHs s w hw - a n‖ + ‖a n - b‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (Hs.ofMemHs s w hw - a n) (a n - b)
    _ < η := by linarith

/-- Compactly supported zero-exterior density suffices for density of every
zero-exterior graph element. The required compact case remains an explicit
hypothesis, so this does not build density into `HsZero`. -/
theorem HsZero.hasSmoothInsideApprox_of_compact_case
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    {Ω : Set (Space d)} (hΩ : MeasurableSet Ω)
    (hcompact : ∀ v : Space d → ℝ, ∀ hv : MemHs s v,
      HasCompactSupport v → (∀ x ∉ Ω, v x = 0) →
      HasSmoothInsideApprox s Ω (Hs.ofMemHs s v hv))
    (u : HsZero d s Ω) :
    HasSmoothInsideApprox s Ω (u : Hs d s) := by
  obtain ⟨v, hv, hvc, hvzero, hlim⟩ :=
    HsZero.exists_compact_zero_localizations hd s hs hs1 hΩ u
  exact HasSmoothInsideApprox.of_tendsto
    (fun n => hcompact (v n) (hv n) (hvc n) (hvzero n)) hlim

/-- Interior compact support implies approximability in the domain. -/
theorem hasSmoothInsideApprox_interior
    {d : ℕ} {Ω : Set (Space d)}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsOpen Ω) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v)
    (hinside : tsupport v ⊆ Ω) :
    HasSmoothInsideApprox s Ω (Hs.ofMemHs s v hv) :=
  interior_exists_smooth_approximation hd s hs hs1 hΩ v hv hvc hinside

/-- Each compactly localized chart piece is approximable inside the domain. -/
theorem hasSmoothInsideApprox_chart
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R : ℝ)
    (hR : R < c.radius) (v : Space d → ℝ)
    (hv : MemHs s v) (hvc : HasCompactSupport v)
    (hchart : ChartSupported c R v) :
    HasSmoothInsideApprox s Ω (Hs.ofMemHs s v hv) :=
  chart_exists_smooth_approximation hd s hs hs1 c hΩ R hR v hv hvc hchart

/-- Finite chart pieces plus one compact interior piece admit a single smooth
compact approximant supported inside `Ω`. The pieces are concrete Hˢ data;
the theorem does not assume smooth density of the original zero-exterior space. -/
theorem finite_charts_add_interior_smooth_approximation
    {d : ℕ} {Ω : Set (Space d)} {ι : Type*}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsOpen Ω) (t : Finset ι)
    (z : ι → Space d) (c : ∀ i, LipschitzGraphChart Ω (z i))
    (R : ι → ℝ) (hR : ∀ i, R i < (c i).radius)
    (v : ι → Space d → ℝ) (hv : ∀ i, MemHs s (v i))
    (hvc : ∀ i, HasCompactSupport (v i))
    (hchart : ∀ i, ChartSupported (c i) (R i) (v i))
    (u : Space d → ℝ) (hu : MemHs s u) (huc : HasCompactSupport u)
    (huinside : tsupport u ⊆ Ω) :
    HasSmoothInsideApprox s Ω
      (Hs.ofMemHs s u hu + ∑ i ∈ t, Hs.ofMemHs s (v i) (hv i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using hasSmoothInsideApprox_interior hd s hs hs1 hΩ u hu huc huinside
  | @insert i t hit ih =>
      have hi := hasSmoothInsideApprox_chart hd s hs hs1 (c i) hΩ (R i)
        (hR i) (v i) (hv i) (hvc i) (hchart i)
      have hadd := ih.add hi
      simpa [Finset.sum_insert hit, add_assoc, add_comm, add_left_comm] using hadd

/-- Successive boundary cutoffs split a compact zero-exterior function into
an approximable chart part and a compact residual. The residual vanishes on
the half-radius balls already processed. -/
theorem finite_chart_cutoffs_compact_residual
    {d : ℕ} {Ω : Set (Space d)} {ι : Type*}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsOpen Ω) (t : Finset ι)
    (z : ι → Space d) (c : ∀ i, LipschitzGraphChart Ω (z i))
    (R : ι → ℝ) (hRpos : ∀ i, 0 < R i)
    (hRsmall : ∀ i, 3 * R i / 4 < (c i).radius)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hvc : HasCompactSupport v) (hvzero : ∀ x ∉ Ω, v x = 0) :
    ∃ r : Space d → ℝ, ∃ hr : MemHs s r,
      HasCompactSupport r ∧ tsupport r ⊆ tsupport v ∧
      (∀ x ∉ Ω, r x = 0) ∧
      (∀ i ∈ t, ∀ x ∈ closedBall (z i) (R i / 2), r x = 0) ∧
      HasSmoothInsideApprox s Ω (Hs.ofMemHs s v hv - Hs.ofMemHs s r hr) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      refine ⟨v, hv, hvc, Subset.rfl, hvzero, ?_, ?_⟩
      · simp
      · simpa using (hasSmoothInsideApprox_zero s Ω (d := d))
  | @insert i t hit ih =>
      obtain ⟨r, hr, hrc, hrsub, hrzero, hrvanish, happrox⟩ := ih
      let q : Space d → ℝ := fun x => ballCutoff (z i) (R i) (hRpos i) x * r x
      have hq : MemHs s q := hr.mul_cutoff hd hs hs1 (z i) (R i) (hRpos i)
      have hqball : tsupport q ⊆ closedBall (z i) (3 * R i / 4) := by
        apply closure_minimal
        · exact (ballCutoff_mul_support (z i) (R i) (hRpos i) r).trans
            ball_subset_closedBall
        · exact isClosed_closedBall
      have hqzero : ∀ x ∉ Ω, q x = 0 := by
        intro x hx
        simp [q, hrzero x hx]
      have hqc : HasCompactSupport q := by
        exact (ballCutoff_hasCompactSupport (z i) (R i) (hRpos i)).mul_right
      have hqchart : ChartSupported (c i) (3 * R i / 4) q :=
        ChartSupported.of_tsupport_closedBall (c i) hΩ _ (hRsmall i) q
          hqzero hqball
      have hqapprox : HasSmoothInsideApprox s Ω (Hs.ofMemHs s q hq) :=
        hasSmoothInsideApprox_chart hd s hs hs1 (c i) hΩ _ (hRsmall i)
          q hq hqc hqchart
      let r' : Space d → ℝ := r - q
      have hr' : MemHs s r' := hr.sub s hq
      have hsupport : Function.support r' ⊆ Function.support r := by
        intro x hx
        by_contra hnot
        have hz : r x = 0 := not_ne_iff.mp hnot
        exact hx (by simp [r', q, hz])
      have hr'sub : tsupport r' ⊆ tsupport v :=
        (closure_mono hsupport).trans hrsub
      have hr'c : HasCompactSupport r' :=
        HasCompactSupport.of_support_subset_isCompact hrc
          (hsupport.trans (subset_tsupport r))
      have hr'zero : ∀ x ∉ Ω, r' x = 0 := by
        intro x hx
        simp [r', hrzero x hx, hqzero x hx]
      have hr'vanish : ∀ j ∈ insert i t,
          ∀ x ∈ closedBall (z j) (R j / 2), r' x = 0 := by
        intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · have hcut := ballCutoff_one (z j) (R j) (hRpos j) hx
          simp [r', q, hcut]
        · have hrv := hrvanish j hjt x hx
          simp [r', q, hrv]
      have hsum : Hs.ofMemHs s r hr =
          Hs.ofMemHs s r' hr' + Hs.ofMemHs s q hq := by
        have hsub := Hs.ofMemHs_sub s r q hr hq
        change Hs.ofMemHs s r' hr' = _ at hsub
        rw [hsub]
        abel
      have hr'approx : HasSmoothInsideApprox s Ω
          (Hs.ofMemHs s v hv - Hs.ofMemHs s r' hr') := by
        convert happrox.add hqapprox using 1
        rw [hsum]
        abel
      exact ⟨r', hr', hr'c, hr'sub, hr'zero, hr'vanish, hr'approx⟩

/-- Local density on any possibly unbounded graph domain, provided finitely
many verified graph charts cover the portion of the boundary touched by this
particular compact support. No global atlas is required. -/
theorem finite_graph_cover_compact_zero_density
    {d : ℕ} {Ω : Set (Space d)} {ι : Type*}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsOpen Ω) (t : Finset ι)
    (z : ι → Space d) (c : ∀ i, LipschitzGraphChart Ω (z i))
    (R : ι → ℝ) (hRpos : ∀ i, 0 < R i)
    (hRsmall : ∀ i, 3 * R i / 4 < (c i).radius)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hvc : HasCompactSupport v) (hvzero : ∀ x ∉ Ω, v x = 0)
    (hcover : ∀ x ∈ frontier Ω ∩ tsupport v,
      ∃ i ∈ t, ∃ ε : ℝ, 0 < ε ∧
        ball x ε ⊆ closedBall (z i) (R i / 2)) :
    HasSmoothInsideApprox s Ω (Hs.ofMemHs s v hv) := by
  obtain ⟨r, hr, hrc, hrsub, hrzero, hrvanish, hpart⟩ :=
    finite_chart_cutoffs_compact_residual hd s hs hs1 hΩ t z c R hRpos
      hRsmall v hv hvc hvzero
  have hrinside : tsupport r ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have hsup : Function.support r ⊆ Ω := by
      intro y hy
      by_contra hyΩ
      exact hy (hrzero y hyΩ)
    have hxcl : x ∈ closure Ω := closure_mono hsup hx
    have hxfront : x ∈ frontier Ω := by
      simpa only [frontier, hΩ.interior_eq] using
        (show x ∈ closure Ω \ Ω from ⟨hxcl, hxΩ⟩)
    obtain ⟨i, hi, ε, hε, hball⟩ := hcover x ⟨hxfront, hrsub hx⟩
    obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp hx) ε hε
    exact hy (hrvanish i hi y
      (hball (mem_ball.mpr (by simpa only [dist_comm] using hdist))))
  have hres : HasSmoothInsideApprox s Ω (Hs.ofMemHs s r hr) :=
    hasSmoothInsideApprox_interior hd s hs hs1 hΩ r hr hrc hrinside
  convert hpart.add hres using 1
  abel

/-- A compact zero-exterior function on a C¹,α domain can be approximated by
smooth functions whose closed supports lie inside the domain. Only the
boundary portion meeting its compact support is covered by charts. -/
theorem compact_zero_exterior_hasSmoothInsideApprox
    {d : ℕ} {α s : ℝ} {Ω : Set (Space d)}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hvc : HasCompactSupport v) (hvzero : ∀ x ∉ Ω, v x = 0) :
    HasSmoothInsideApprox s Ω (Hs.ofMemHs s v hv) := by
  let K : Set (Space d) := frontier Ω ∩ tsupport v
  have hK : IsCompact K :=
    hvc.of_isClosed_subset (isClosed_frontier.inter (isClosed_tsupport v))
      inter_subset_right
  obtain ⟨a⟩ := compactBoundary_uniformCharts hΩ hα hK inter_subset_left
  let z (i : frontier Ω) : Space d := i.val
  let c (i : frontier Ω) : LipschitzGraphChart Ω (z i) := (a.data i).chart.toLipschitzGraphChart
  let R (i : frontier Ω) : ℝ := 7 * (c i).radius / 6
  have hRpos (i : frontier Ω) : 0 < R i := by
    dsimp [R]
    have := (c i).radius_pos
    positivity
  have hRsmall (i : frontier Ω) : 3 * R i / 4 < (c i).radius := by
    dsimp [R]
    have := (c i).radius_pos
    linarith
  obtain ⟨r, hr, hrc, hrsub, hrzero, hrvanish, hpart⟩ :=
    finite_chart_cutoffs_compact_residual hd s hs hs1 hΩ.1 a.centers z c R
      hRpos hRsmall v hv hvc hvzero
  have hrinside : tsupport r ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have hsup : Function.support r ⊆ Ω := by
      intro y hy
      by_contra hyΩ
      exact hy (hrzero y hyΩ)
    have hxcl : x ∈ closure Ω := closure_mono hsup hx
    have hxfront : x ∈ frontier Ω := by
      simpa only [frontier, hΩ.1.interior_eq] using
        (show x ∈ closure Ω \ Ω from ⟨hxcl, hxΩ⟩)
    obtain ⟨i, hi, hball⟩ := a.covers x ⟨hxfront, hrsub hx⟩
    have hlt : (c i).radius / 2 < R i / 2 := by
      dsimp [R]
      have := (c i).radius_pos
      linarith
    have hball' : ball x a.radius ⊆ closedBall (z i) (R i / 2) :=
      hball.trans ((ball_subset_ball hlt.le).trans ball_subset_closedBall)
    obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp hx) a.radius a.radius_pos
    exact hy (hrvanish i hi y (hball' (mem_ball.mpr (by simpa only [dist_comm] using hdist))))
  have hres : HasSmoothInsideApprox s Ω (Hs.ofMemHs s r hr) :=
    hasSmoothInsideApprox_interior hd s hs hs1 hΩ.1 r hr hrc hrinside
  convert hpart.add hres using 1
  abel

/-- Globally smooth, compactly supported functions with closed support inside
the domain are dense in its zero-exterior subspace for the full Hˢ norm. This
also applies to unbounded C¹,α domains by first localizing each element. -/
theorem smoothCompact_dense_HsZero
    {d : ℕ} {α s : ℝ} {Ω : Set (Space d)}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Set.Ioo 0 1)
    (u : HsZero d s Ω) :
    HasSmoothInsideApprox s Ω (u : Hs d s) := by
  exact HsZero.hasSmoothInsideApprox_of_compact_case hd s hs hs1
    hΩ.1.measurableSet
    (fun v hv hvc hvzero =>
      compact_zero_exterior_hasSmoothInsideApprox hd hs hs1 hΩ hα.1
        v hv hvc hvzero) u

end MathLeanDirichletHeatKernelBounds.Internal
