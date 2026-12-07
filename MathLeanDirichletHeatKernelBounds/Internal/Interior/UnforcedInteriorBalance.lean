/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelTrace
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDualL1Testing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PhysicalWeightedBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedInteriorTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NestedRegionalKernelDual
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMultiplierTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! All-dimensional unforced interior cutoff testing at arbitrary real levels.
The original unshifted trace gives a continuous trace of the same cutoff.
The actual raw energy dual, pulled back by that cutoff, is the full time
source. The dimension-free ordered dual testing theorem constructs the
positive path. The original global form and every closed C¹ weighted
identity are retained, without mixed-source duality or spatial coercivity. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unforcedBalance_multiplier_exists
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (eta : α → ℝ) (heta : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1) :
    ∃ L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      ∀ v : Lp ℝ 2 μ, (L v : α → ℝ) =ᵐ[μ] (fun x => eta x * v x) := by
  have hetaNorm (x : α) : ‖eta x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hmulMem (v : Lp ℝ 2 μ) : MemLp (fun x => eta x * v x) 2 μ := by
    apply (Lp.memLp v).of_le (heta.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    filter_upwards [] with x
    change ‖eta x * v x‖ ≤ ‖v x‖
    rw [norm_mul]
    calc
      ‖eta x‖ * ‖v x‖ ≤ 1 * ‖v x‖ :=
        mul_le_mul_of_nonneg_right (hetaNorm x) (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
  let mulLp : Lp ℝ 2 μ → Lp ℝ 2 μ := fun v =>
    (hmulMem v).toLp (fun x => eta x * v x)
  have hmulAE (v : Lp ℝ 2 μ) :
      (mulLp v : α → ℝ) =ᵐ[μ] (fun x => eta x * v x) :=
    (hmulMem v).coeFn_toLp
  let ell : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := mulLp
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hmulAE (v + w), hmulAE v, hmulAE w,
          Lp.coeFn_add v w, Lp.coeFn_add (mulLp v) (mulLp w)]
          with x hvw hv hw hadd hsum
        simp only [Pi.add_apply] at hadd hsum
        rw [hvw, hadd, hsum, hv, hw]
        ring
      map_smul' := by
        intro c v
        change mulLp (c • v) = c • mulLp v
        apply Lp.ext
        filter_upwards [hmulAE (c • v), hmulAE v,
          Lp.coeFn_smul c v, Lp.coeFn_smul c (mulLp v)] with x hcv hv hsmul hsum
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul hsum
        rw [hcv, hsmul, hsum, hv]
        ring }
  have hnorm (v : Lp ℝ 2 μ) : ‖mulLp v‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hmulAE v] with x hx
    rw [hx, norm_mul]
    calc
      ‖eta x‖ * ‖v x‖ ≤ 1 * ‖v x‖ :=
        mul_le_mul_of_nonneg_right (hetaNorm x) (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ell.mkContinuous 1 (by
    intro v
    change ‖mulLp v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using hnorm v)
  have hLrep (v : Lp ℝ 2 μ) :
      (L v : α → ℝ) =ᵐ[μ] (fun x => eta x * v x) := hmulAE v
  exact ⟨L, hLrep⟩

/-- Construct the actual negative pullback in an abstract normed carrier.
The Lipschitz composition API uses only the normed additive structure of the
continuous dual. In particular its representative lemma does not ask the
concrete main proof to reconcile two presentations of the dual's real module. -/
private theorem unforcedBalance_negative_pullback_exists
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure ℝ) (M : V →L[ℝ] V)
    (G : Lp (V →L[ℝ] ℝ) 2 μ) :
    ∃ g : Lp (V →L[ℝ] ℝ) 2 μ,
      ∀ᵐ t ∂μ, ∀ v : V, g t v = -(G t (M v)) := by
  let pullback : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ M
  let F : Lp (V →L[ℝ] ℝ) 2 μ :=
    pullback.lipschitzWith.compLp (map_zero pullback) G
  have hFraw : (F : ℝ → (V →L[ℝ] ℝ)) =ᵐ[μ]
      (fun t => pullback ((G : ℝ → (V →L[ℝ] ℝ)) t)) :=
    LipschitzWith.coeFn_compLp pullback.lipschitzWith (map_zero pullback) G
  refine ⟨-F, ?_⟩
  filter_upwards [Lp.coeFn_neg F, hFraw] with t hneg hFt v
  have hFv : F t v = G t (M v) := by
    calc
      F t v = pullback (G t) v :=
        congrArg (fun L : V →L[ℝ] ℝ => L v) hFt
      _ = G t (M v) := rfl
  exact (congrArg (fun L : V →L[ℝ] ℝ => L v) hneg).trans
    (congrArg Neg.neg hFv)

private theorem unforcedBalance_inclusion_rep {d : ℕ} {s : ℝ}
    {E : Set (Space d)}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v : HsZero d s E) (u : Space d → ℝ)
    (hv : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] u) :
    (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E] u := by
  have heq : T.inclusion v = HsZero.toL2Domain s E v :=
    (congrArg (fun L : HsZero d s E →L[ℝ] Lp ℝ 2 (volume.restrict E) => L v) hT).trans
      (HsZero.toL2DomainCLM_apply s E v)
  have hrep : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E]
      (HsZero.toL2Domain s E v : Space d → ℝ) :=
    Filter.Eventually.of_forall fun x =>
      congrArg (fun z : Lp ℝ 2 (volume.restrict E) => z x) heq
  exact hrep.trans ((LpToLpRestrictCLM_coeFn ℝ E
    (Hs.toL2 s (v : Hs d s))).trans
      (hv.filter_mono (ae_mono Measure.restrict_le_self)))

private theorem unforcedBalance_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v : HsZero d s E) (h : Lp ℝ 2 (volume.restrict E)) (u : Space d → ℝ)
    (hh : (h : Space d → ℝ) =ᵐ[volume.restrict E] u) :
    T.pivot h v = ∫ x in E, u x * energyTestRep v x := by
  have hv := unforcedBalance_inclusion_rep T hT v (energyTestRep v)
    (energyTestRep_spec hE v).1.symm
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh, hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

private theorem unforcedBalance_neg_scalar {a b : ℝ} (h : a = -b) : -a = b := by
  linarith only [h]

private theorem unforcedBalance_pair_congr {d : ℕ}
    (K : Kernel d) (t : ℝ) (u v w : Space d → ℝ)
    (hvw : v =ᵐ[volume] w) :
    energyIntegrand K t u v =ᵐ[volume] energyIntegrand K t u w := by
  rw [space_pair_volume_eq_prod]
  filter_upwards [ae_pair_of_ae hvw hvw] with z hz
  simp only [energyIntegrand, hz.1, hz.2]

private theorem unforcedBalance_tensor_identity {d : ℕ} {s : ℝ}
    {a b : ℝ} {E D : Set (Space d)} {K : Kernel d}
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hE : MeasurableSet E) (hED : E ⊆ D)
    (eta : Space d → ℝ)
    (M_E : HsZero d s E →L[ℝ] HsZero d s E)
    (hM : ∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (G g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      g t v = -(G t (M_E v)))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (energyTestRep v)) volume ∧
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v)) :
    ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b → ∀ v : HsZero d s E,
      -(∫ t in Ioo a b, deriv ζ t * T.pivot (h t) v) =
        ∫ t in Ioo a b, ζ t * g t v := by
  intro ζ hζ hc hζI v
  have heq := publicWeak_spatialMultiplier_tensor_identity hu hE hED
    eta M_E hM v ζ hζ hc hζI
  simp only [mul_zero, zero_mul, integral_zero] at heq
  have htime : (∫ t in Ioo a b, deriv ζ t *
      T.pivot (h t) v) =
      ∫ t in Ioo a b, deriv ζ t *
        ∫ x in E, (eta x * u (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [htrace] with t ht
    exact congrArg (fun z : ℝ => deriv ζ t * z)
      (unforcedBalance_pivot_pair hE T hT v (h t) _ ht)
  have hmult : energyTestRep (M_E v) =ᵐ[volume]
      (fun x => eta x * energyTestRep v x) :=
    (energyTestRep_spec hE (M_E v)).1.trans
      ((hM v).trans ((energyTestRep_spec hE v).1.symm.mono
        fun x hx => congrArg (fun z : ℝ => eta x * z) hx))
  have hform : (fun t => g t v) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => -energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    filter_upwards [hg, hG] with t hgt hGt
    exact (hgt v).trans (congrArg Neg.neg
      (((hGt (M_E v)).2).trans (energyForm_congr_ae K t EventuallyEq.rfl hmult)))
  have hgintegral : (∫ t in Ioo a b, ζ t * g t v) =
      -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    calc
      _ = ∫ t in Ioo a b, -(ζ t * energyForm K t (fun x => u (t, x))
          (fun x => eta x * energyTestRep v x)) := by
        apply integral_congr_ae
        filter_upwards [hform] with t ht
        rw [ht, mul_neg]
      _ = _ := integral_neg _
  have hscalar (A B : ℝ) (h : -A + B = 0) : -A = -B := by
    linarith only [h]
  calc
    _ = -(∫ t in Ioo a b, deriv ζ t *
        ∫ x in E, (eta x * u (t, x)) * energyTestRep v x) := congrArg Neg.neg htime
    _ = -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := hscalar _ _ heq
    _ = _ := hgintegral.symm

private theorem unforcedBalance_shifted_cutoff_data
    {d : ℕ} (hd : 0 < d) {s a b R r₀ theta sigma : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {x₀ : Space d} (hr₀ : 0 < r₀) (hr₀theta : r₀ < theta) (hθσ : theta < sigma)
    (hσR : sigma ≤ R) {eta : Space d → ℝ} (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1) (hSupport : tsupport eta ⊆ Metric.ball x₀ r₀)
    {L : ℝ≥0} (hLip : LipschitzWith L eta) {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0)) (k : ℝ) :
    let I := Ioo a b
    let E := Metric.ball x₀ theta
    let w : SpaceTime d → ℝ := fun z => eta z.2 * (u z - k)
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
    MemLp w 2 (volume.restrict (I ×ˢ E)) ∧
    (∫⁻ t in I, fractionalEnergy s E univ (fun x => w (t, x))) < ∞ ∧
    (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ ∧
    w ≤ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 ∧
    ∀ z, positivePart (w z) = eta z.2 * levelPositivePart k (u z) := by
  intro I E w
  let v : SpaceTime d → ℝ := fun z => u z - k
  let N : Set (Space d) := Metric.ball x₀ sigma
  have hNR : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hσR
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ Metric.ball x₀ R))] 0 := by
    rw [Set.sdiff_eq_empty.mpr hNR]
    simp only [Set.prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have regional := publicWeak_localZero_regionalData hd hs0 a b K
    (Metric.ball x₀ R) N u (fun _ => 0) hu Metric.isOpen_ball.measurableSet hzeroN
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hconst : MemLp (fun _ : SpaceTime d => k) 2 (volume.restrict (I ×ˢ N)) := by
    rw [spacetime_restrict_eq_prod]
    exact memLp_const k
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1.sub aestronglyMeasurable_const
  have hvL2 : MemLp v 2 (volume.restrict (I ×ˢ N)) := regional.1.sub hconst
  have hvEnergy : (∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x))) < ∞ := by
    have heq : (∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x))) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x)) := by
      apply lintegral_congr
      intro t
      exact fractionalEnergy_sub_const_eq s k N N (fun x => u (t, x))
    rw [heq]
    exact regional.2.1
  have hvZero : v =ᵐ[volume.restrict (I ×ˢ (N \ univ))] 0 := by
    simp only [Set.sdiff_univ, Set.prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨_, pdata⟩ := nestedCutoff_level_physicalData hd hs0 hs1 a b univ MeasurableSet.univ
    x₀ r₀ theta sigma hr₀ hr₀theta hθσ eta hη hRange hSupport L hLip
    v hvMeas hvL2 hvEnergy hvZero 0 le_rfl
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := by
    simpa only [sub_zero] using pdata.2.1
  have hwL2 : MemLp w 2 (volume.restrict (I ×ˢ E)) := by
    have hwGlobal : MemLp w 2 (volume.restrict (I ×ˢ univ)) := by
      simpa only [sub_zero] using pdata.2.2.1
    exact hwGlobal.mono_measure
      (Measure.restrict_mono (Set.prod_mono (Subset.refl I) (subset_univ E)) le_rfl)
  have hwEnergy : (∫⁻ t in I, fractionalEnergy s E univ (fun x => w (t, x))) < ∞ := by
    have hfull : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ := by
      simpa only [sub_zero] using pdata.2.2.2.1
    exact (lintegral_mono fun t => fractionalEnergy_mono s (fun x => w (t, x))
      (subset_univ E) Subset.rfl).trans_lt hfull
  have hwTail : (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ := by
    simpa only [sub_zero] using pdata.2.2.2.2.1
  have hwExterior : w ≤ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    simpa only [sub_zero, univ_inter] using pdata.2.2.2.2.2.1
  have hpositivePoint (z : SpaceTime d) : positivePart (w z) =
      eta z.2 * levelPositivePart k (u z) := by
    simpa only [sub_zero, levelPositivePart, v] using pdata.2.2.2.2.2.2 z
  exact ⟨hwMeas, hwL2, hwEnergy, hwTail, hwExterior, hpositivePoint⟩

private theorem unforcedBalance_positive_path_raw_form
    {d : ℕ} {s a b k : ℝ} {E : Set (Space d)} (hE : MeasurableSet E)
    (K : Kernel d) (u : SpaceTime d → ℝ) (eta : Space d → ℝ)
    (M_E : HsZero d s E →L[ℝ] HsZero d s E)
    (hME : ∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (G g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      g t v = -(G t (M_E v))) (P : ParabolicEnergy d s E (Ioo a b))
    (hPRep : ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z))) :
    let I := Ioo a b
    let rawForm : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))
    ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
      g t (P.val.1 t) = -rawForm t := by
  intro I rawForm
  have hPtest : ∀ᵐ t ∂volume.restrict I, energyTestRep (P.val.1 t) =ᵐ[volume]
      (fun x => eta x * levelPositivePart k (u (t, x))) := by
    filter_upwards [hPRep.2] with t ht
    exact (energyTestRep_spec hE (P.val.1 t)).1.trans ht
  filter_upwards [hPtest, hG, hg] with t ht hGt hgt
  have htest : energyTestRep (M_E (P.val.1 t)) =ᵐ[volume]
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) := by
    filter_upwards [(energyTestRep_spec hE (M_E (P.val.1 t))).1,
      hME (P.val.1 t), (energyTestRep_spec hE (P.val.1 t)).1.symm, ht]
      with x hx hm hpr hp
    rw [hx, hm, hpr, hp]
    ring
  refine ⟨((hGt (M_E (P.val.1 t))).1).congr
    (unforcedBalance_pair_congr K t _ _ _ htest), ?_⟩
  exact (hgt (P.val.1 t)).trans (congrArg Neg.neg
    (((hGt (M_E (P.val.1 t))).2).trans
      (energyForm_congr_ae K t EventuallyEq.rfl htest)))

private theorem unforcedBalance_cancel_negative_form {a b c e A : ℝ}
    (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b) {dual raw : ℝ → ℝ}
    (hAE : dual =ᵐ[volume.restrict (Ioo a b)] fun t => -raw t)
    (hBalance : A = ∫ t in c..e, dual t) : A + (∫ t in c..e, raw t) = 0 := by
  have hneg : (∫ t in c..e, dual t) = -(∫ t in c..e, raw t) := by
    simp only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ t in Ioo c e, -raw t :=
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac heb) hAE)
      _ = _ := integral_neg _
  linarith only [hBalance.trans hneg]

/-- Actual unforced arbitrary-level interior cutoff balance, in every
positive dimension and for every `0 < s < 1`. A common continuous unshifted
cutoff trace is selected before the real level. The positive path, full
original pair integrability, and all closed weighted identities are derived
from the original weak equation. No spatial coercivity is asserted here. -/
theorem publicWeak_unforced_interiorCutoff_arbitraryLevel_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0) →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ hbase : ℝ → Lp ℝ 2 (volume.restrict E),
              ContinuousOn hbase (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (hbase t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * u (t, x))) ∧
              ∀ k : ℝ,
                ∃ (cE : Lp ℝ 2 (volume.restrict E))
                  (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
                  (P : ParabolicEnergy d s E I),
                (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
                hlevel = (fun t => hbase t - cE) ∧
                ContinuousOn hlevel (Icc a b) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * (u (t, x) - k))) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
                ParabolicEnergy.Represents P
                  (fun z => eta z.2 * levelPositivePart k (u z)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
                Integrable (fun t => energyForm K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
                  (volume.restrict I) ∧
                AbsolutelyContinuousOnInterval
                  (fun t => positivePartPotential (hlevel t)) a b ∧
                (∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
                    (∫ t in c..e, energyForm K t (fun x => u (t, x))
                      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) = 0) ∧
                ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  IntervalIntegrable (fun t => chi t * energyForm K t
                    (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume c e ∧
                  IntervalIntegrable
                    (fun t => deriv chi t * positivePartPotential (hlevel t)) volume c e ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (∫ t in c..e, chi t * energyForm K t (fun x => u (t, x))
                        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
                    ∫ t in c..e, deriv chi t * positivePartPotential (hlevel t) := by
  obtain ⟨C, hC, _, energyData⟩ := exists_nested_ball_cutoff_energy_multiplier hd hs0 hs1
  refine ⟨(4 / 3 : ℝ) * C, mul_pos (by norm_num) hC, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have hrho : 0 < rho := (half_pos hR).trans_le hhalf
  have hrtheta : rho < theta := by dsimp only [theta]; linarith only [hrs]
  have hthetas : theta < sigma := by dsimp only [theta]; linarith only [hrs]
  have hthetaR : theta < R := hthetas.trans_le hsigmaR
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hlip0, _, _, _, _, hDomain⟩ :=
    energyData.2 x₀ rho theta hrho.le hrtheta
  have hsupport' : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) := by
    intro x hx
    have hdist : dist x x₀ < (rho + theta) / 2 := hsupport hx
    change dist x x₀ < (rho + sigma) / 2
    linarith only [hdist, hthetas]
  have hgapEq : C / (theta - rho) = ((4 / 3 : ℝ) * C) / (sigma - rho) := by
    apply (div_eq_div_iff (sub_pos.mpr hrtheta).ne' (sub_pos.mpr hrs).ne').2
    dsimp only [theta]
    ring
  have hlip : LipschitzWith
      (Real.toNNReal (((4 / 3 : ℝ) * C) / (sigma - rho))) eta := by
    rw [← hgapEq]
    exact hlip0
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab lambda Lambda K hK hlambda hLambda u hu hTail2 I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hE : IsOpen E := Metric.isOpen_ball
  have hED : E ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hthetaR.le
  obtain ⟨M_E, hME⟩ := hDomain E
  obtain ⟨H, hHdata⟩ := publicWeak_unforced_interior_continuous_trace_exists_unique
    hd hs0 hs1 x₀ R theta hR (hhalf.trans hrtheta.le) hthetaR a b hab
    lambda Lambda K hK hlambda hLambda u hu hTail2
  obtain ⟨L, hLrep⟩ := unforcedBalance_multiplier_exists (volume.restrict E)
    eta hsmooth.continuous.measurable hrange
  let hbase : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => L (H t)
  have hbaseCont : ContinuousOn hbase (Icc a b) :=
    L.continuous.comp_continuousOn hHdata.1
  have hbaseRep : ∀ᵐ t ∂volume.restrict I,
      (hbase t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * u (t, x)) := by
    filter_upwards [hHdata.2.1] with t ht
    filter_upwards [hLrep (H t), ht] with x hx hux
    rw [hx, hux]
  have hu0 : IsWeakSolution s K I (univ ∩ Metric.ball x₀ R) u (fun _ => 0) := by
    simpa only [univ_inter] using hu
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R \ univ))] 0 := by
    simp only [Set.sdiff_univ, Set.prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨G, hG⟩ := Applications.publicWeak_nestedBall_rawEnergy_dual hd hs0 hs1
    a b hab univ isOpen_univ x₀ R sigma theta hR (hhalf.trans hrs.le)
    (hrho.trans hrtheta).le hthetas hsigmaR E hE (fun x hx => ⟨mem_univ x, hx⟩)
    K u (fun _ => 0) hu0 hzero hTail2 K hK hlambda hLambda
  obtain ⟨g, hg⟩ := unforcedBalance_negative_pullback_exists
    (V := HsZero d s E) (volume.restrict I) M_E G
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have hbaseTensor := unforcedBalance_tensor_identity hu hE.measurableSet hED
    eta M_E hME.1 T hT hbase G g hbaseRep hg hG
  refine ⟨hbase, hbaseCont, hbaseRep, ?_⟩
  intro k
  let w : SpaceTime d → ℝ := fun z => eta z.2 * (u z - k)
  have hr₀ : 0 < (rho + theta) / 2 := by linarith only [hrho, hrtheta]
  have hr₀theta : (rho + theta) / 2 < theta := by linarith only [hrtheta]
  obtain ⟨hwMeas, hwL2, hwEnergy, hwTail, hwExterior, hpositivePoint⟩ :=
    unforcedBalance_shifted_cutoff_data hd hs0 hs1 hr₀ hr₀theta hthetas hsigmaR
      hsmooth hrange hsupport hlip hu k
  obtain ⟨cE, hlevel, tdata⟩ := givenCutoff_level_trace hd hs0 hs1 a b hab E hE
    Metric.isBounded_ball eta hsmooth.continuous.measurable hrange k u hbase hbaseCont hbaseRep
  have hweak : ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ I → ∀ z : HsZero d s E,
      -(∫ t in I, deriv ζ t * (energyTriple hd s hs0 hs1 E hE).pivot (hlevel t) z) =
        (∫ t in I, ζ t * g t z) +
          (∫ t in I, ζ t * inner ℝ (0 : Lp ℝ 2 (volume.restrict E))
            (HsZero.toL2Domain s E z)) := by
    intro ζ hζ hc hζI z
    have htensor := (tdata.2.2.2.2.2 ζ hζ hζI z).trans (hbaseTensor ζ hζ hc hζI z)
    simpa only [inner_zero_left, mul_zero, integral_zero, add_zero] using htensor
  obtain ⟨P, chain⟩ := orderedTimeMollify_positivePart_dualL1_balance_all_endpoints
    hd s a b hs0 hs1 hab E hE w hwMeas hwL2 hwEnergy hwTail hwExterior
    hlevel tdata.2.2.1 tdata.2.2.2.1 g (fun _ => 0) (integrable_zero _ _ _) hweak
  have hPRep : ParabolicEnergy.Represents P
      (fun z => eta z.2 * levelPositivePart k (u z)) := by
    refine ⟨chain.1.1.congr (Eventually.of_forall hpositivePoint), ?_⟩
    filter_upwards [chain.1.2] with t ht
    exact ht.trans (Eventually.of_forall fun x => hpositivePoint (t, x))
  let rawForm : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))
  have hpath := unforcedBalance_positive_path_raw_form hE.measurableSet
    K u eta M_E hME.1 G g hG hg P hPRep
  have hrawInt : Integrable rawForm (volume.restrict I) :=
    chain.2.2.1.neg.congr (hpath.mono fun _ ht => unforcedBalance_neg_scalar ht.2)
  have hbalance (c e : ℝ) (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b) :=
    unforcedBalance_cancel_negative_form hac hce heb (hpath.mono fun _ ht => ht.2) (by
      simpa only [inner_zero_left, intervalIntegral.integral_zero, add_zero] using
        chain.2.2.2.2 c e hac hce heb)
  have hzeroBalance : ∀ c e, a ≤ c → c ≤ e → e ≤ b →
      positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
        (∫ t in c..e, rawForm t) = ∫ _z in Ioo c e ×ˢ E, (0 : ℝ) := by
    intro c e hac hce heb
    simpa only [integral_zero] using hbalance c e hac hce heb
  have weighted := physicalEnergyBalance_weighted_identity hab.le E hE.measurableSet
    (fun t => positivePartPotential (hlevel t)) rawForm (fun _ => 0)
    hrawInt (integrable_zero _ _ _) hzeroBalance
  refine ⟨cE, hlevel, P, tdata.1, tdata.2.1, tdata.2.2.1, tdata.2.2.2.1,
    tdata.2.2.2.2.1, hPRep, chain.2.1, hpath.mono (fun _ ht => ht.1), hrawInt,
    weighted.1, ?_, ?_⟩
  · intro c e hc he hce
    exact hbalance c e hc.1 hce he.2
  · intro c e hc he hce chi hchi
    have hw := weighted.2 c e hc he hce chi hchi
    refine ⟨hw.1, hw.2.1, ?_⟩
    simpa only [mul_zero, integral_zero, add_zero] using hw.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
