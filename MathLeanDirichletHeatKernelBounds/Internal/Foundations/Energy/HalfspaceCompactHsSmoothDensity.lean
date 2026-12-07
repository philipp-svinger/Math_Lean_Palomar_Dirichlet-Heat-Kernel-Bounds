/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith

/-! Smooth compactly supported tests in a bounded open halfspace are dense
in its actual zero-exterior fractional Sobolev space, including tests whose
support meets the flat boundary. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

private theorem tsupport_subset_closedBall_inter_ge_inner {d : ℕ} {g : Space d → ℝ}
    {nu : Space d} {R a : ℝ}
    (h : Function.support g ⊆ ball 0 R ∩ {x | a < inner ℝ x nu}) :
    tsupport g ⊆ closedBall 0 R ∩ {x | a ≤ inner ℝ x nu} := by
  apply closure_minimal (h.trans ?_)
    (isClosed_closedBall.inter
      (isClosed_le continuous_const (continuous_id.inner continuous_const)))
  exact fun _ hx => ⟨ball_subset_closedBall hx.1, (show a < inner ℝ _ nu from hx.2).le⟩

private theorem translatedSupport_subset_halfspace_buffer {d : ℕ} {g : Space d → ℝ}
    {nu : Space d} (hnu : ‖nu‖ = 1) {R η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (h : tsupport g ⊆ closedBall 0 R ∩ {x | 0 ≤ inner ℝ x nu}) :
    let shift := -(η • nu)
    let gShift : Space d → ℝ := fun x => g (shift + x)
    HasCompactSupport gShift ∧
      tsupport gShift ⊆ ball 0 (R + 2) ∩ {x | η / 2 < inner ℝ x nu} := by
  intro shift gShift
  let C : Set (Space d) := closedBall 0 (R + 1) ∩ {x | η ≤ inner ℝ x nu}
  have hC : IsClosed C :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have hshiftNorm : ‖shift‖ = η := by
    simp only [shift, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, hnu, mul_one]
  have hSupp : Function.support gShift ⊆ C := by
    intro x hx
    have hxC := h (subset_tsupport g (show shift + x ∈ Function.support g from hx))
    have hxShiftNorm : ‖shift + x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxC.1
    have hxNorm : ‖x‖ ≤ R + 1 := by
      calc
        ‖x‖ = ‖(shift + x) - shift‖ := by congr 1; abel
        _ ≤ ‖shift + x‖ + ‖shift‖ := norm_sub_le _ _
        _ ≤ R + 1 := add_le_add hxShiftNorm (hshiftNorm.trans_le hη₁)
    have hxHeight : 0 ≤ inner ℝ (shift + x) nu := hxC.2
    have hcoordinate : inner ℝ (shift + x) nu = -η + inner ℝ x nu := by
      simp [shift, inner_add_left, real_inner_smul_left, hnu]
    rw [hcoordinate] at hxHeight
    exact ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxNorm),
      by change η ≤ inner ℝ x nu; linarith only [hxHeight]⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
    (fun x hx => (hSupp hx).1), ?_⟩
  intro x hx
  have hxC := closure_minimal hSupp hC hx
  exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxC.1).trans_lt (by linarith)),
    (half_lt_self hη).trans_le hxC.2⟩

/-- Every zero-exterior Hˢ test on a ball cut by an open halfspace is the
strong Hˢ limit of signed smooth compact tests supported in a fixed larger
ball and strictly inside that halfspace. -/
theorem exists_halfspace_compact_smooth_hs_approximation
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (nu : Space d) (hnu : ‖nu‖ = 1) (R : ℝ) (_hR : 0 < R)
    (p : HsZero d s
      (ball (0 : Space d) R ∩ {x : Space d | 0 < inner ℝ x nu})) :
    ∃ phi : ℕ → Space d → ℝ, ∃ hMem : ∀ n, MemHs s (phi n),
      (∀ n, ContDiff ℝ ∞ (phi n) ∧ HasCompactSupport (phi n) ∧
        tsupport (phi n) ⊆
          ball (0 : Space d) (R + 3) ∩ {x : Space d | 0 < inner ℝ x nu}) ∧
      Tendsto (fun n => Hs.ofMemHs s (phi n) (hMem n)) atTop
        (nhds (p : Hs d s)) := by
  classical
  let D : Set (Space d) :=
    ball (0 : Space d) R ∩ {x : Space d | 0 < inner ℝ x nu}
  let q0 : Hs d s := (p : Hs d s)
  let g : Space d → ℝ := Hs.toL2 s q0
  let v : Space d → ℝ := D.indicator g
  have hinner : Continuous (fun x : Space d => inner ℝ x nu) :=
    continuous_id.inner continuous_const
  have hDopen : IsOpen D := by
    dsimp [D]
    exact isOpen_ball.inter (isOpen_lt continuous_const hinner)
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hrep : v =ᵐ[volume] g := by
    simpa only [v, g] using
      (indicator_ae_eq_of_restrict_compl_ae_eq_zero hDmeas
        (HsZero.exterior_ae_zero s D p))
  have hmemV : MemHs s v := by
    apply (Hs.memHs_iff_exists_graph s v).2
    exact ⟨q0, by simpa only [q0, g] using hrep.symm⟩
  have hrepQ : (Hs.toL2 s q0 : Space d → ℝ) =ᵐ[volume] v := by
    simpa only [q0, g] using hrep.symm
  have hsupportV : Function.support v ⊆ D := by
    simpa only [v] using
      (Set.support_indicator_subset : Function.support (D.indicator g) ⊆ D)
  have htsupportV : tsupport v ⊆ closedBall 0 R ∩ {x | 0 ≤ inner ℝ x nu} :=
    tsupport_subset_closedBall_inter_ge_inner hsupportV
  let eta : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hEtaPos (n : ℕ) : 0 < eta n := by
    dsimp [eta]
    apply inv_pos.mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hEtaLeOne (n : ℕ) : eta n ≤ 1 := by
    dsimp [eta]
    rw [← one_div]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by linarith)).2
    nlinarith
  have hEtaTendsto : Tendsto eta atTop (𝓝 (0 : ℝ)) := by
    simpa only [eta, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let shift : ℕ → Space d := fun n => -(eta n • nu)
  let vshift : ℕ → Space d → ℝ := fun n x => v (shift n + x)
  have hmemShift (n : ℕ) : MemHs s (vshift n) := MemHs.translate s (shift n) v hmemV
  let U : ℕ → Set (Space d) := fun n =>
    ball (0 : Space d) (R + 2) ∩ {x : Space d | eta n / 2 < inner ℝ x nu}
  have hUopen (n : ℕ) : IsOpen (U n) := isOpen_ball.inter (isOpen_lt continuous_const hinner)
  have hShift (n : ℕ) : HasCompactSupport (vshift n) ∧ tsupport (vshift n) ⊆ U n :=
    translatedSupport_subset_halfspace_buffer hnu (hEtaPos n) (hEtaLeOne n) htsupportV
  have hcompactShift (n : ℕ) : HasCompactSupport (vshift n) := (hShift n).1
  have happrox (n : ℕ) :=
    hsMollify_compact_approximation hd hs0 hs1 (vshift n)
      (hmemShift n) (hcompactShift n) (U n) (hUopen n) (hShift n).2
  let delta : ℕ → ℝ := fun n => Classical.choose (happrox n).1
  have hdeltaPos (n : ℕ) : 0 < delta n :=
    (Classical.choose_spec (happrox n).1).1
  have hsmall (n : ℕ) := (Classical.choose_spec (happrox n).1).2
  have hmollTendsto (n : ℕ) := (happrox n).2
  have hcloseEvent (n : ℕ) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        dist (hsMollifyCompactAtHs hd hs0 hs1 (vshift n)
          (hmemShift n) (hcompactShift n) ε)
          (Hs.ofMemHs s (vshift n) (hmemShift n)) < eta n := by
    have hball := (hmollTendsto n).eventually
      (Metric.ball_mem_nhds (Hs.ofMemHs s (vshift n) (hmemShift n))
        (hEtaPos n))
    filter_upwards [hball] with ε hε
    exact Metric.mem_ball.mp hε
  have hdeltaEvent (n : ℕ) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < delta n :=
    (eventually_lt_nhds (hdeltaPos n)).filter_mono inf_le_left
  have honeEvent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds (show 0 < (1 : ℝ) by exact zero_lt_one)).filter_mono inf_le_left
  have hpositiveEvent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
    self_mem_nhdsWithin
  have hchoose (n : ℕ) :
      ∃ ε : ℝ, 0 < ε ∧ ε < delta n ∧ ε < 1 ∧
        dist (hsMollifyCompactAtHs hd hs0 hs1 (vshift n)
          (hmemShift n) (hcompactShift n) ε)
          (Hs.ofMemHs s (vshift n) (hmemShift n)) < eta n := by
    obtain ⟨ε, hε, hrest⟩ :=
      (hpositiveEvent.and
        ((hdeltaEvent n).and (honeEvent.and (hcloseEvent n)))).exists
    rcases hrest with ⟨hεδ, hrest⟩
    rcases hrest with ⟨hεone, hclose⟩
    exact ⟨ε, hε, hεδ, hεone, hclose⟩
  let epsilon : ℕ → ℝ := fun n => Classical.choose (hchoose n)
  have hepsilon (n : ℕ) := Classical.choose_spec (hchoose n)
  have hepsilonPos (n : ℕ) : 0 < epsilon n := (hepsilon n).1
  have hprops (n : ℕ) :=
    hsmall n (epsilon n) (hepsilonPos n) ((hepsilon n).2.1)
  let phi : ℕ → Space d → ℝ := fun n =>
    hsMollify (epsilon n) (hepsilonPos n) (vshift n)
  have hMem : ∀ n, MemHs s (phi n) := by
    intro n
    simpa only [phi] using (hprops n).1
  have hphiSmooth (n : ℕ) : ContDiff ℝ ∞ (phi n) := by
    simpa only [phi] using (hprops n).2.1
  have hphiCompact (n : ℕ) : HasCompactSupport (phi n) := by
    simpa only [phi] using (hprops n).2.2.1
  have hphiSupport (n : ℕ) : Function.support (phi n) ⊆ U n := by
    simpa only [phi] using (hprops n).2.2.2
  have hphiSupportTarget (n : ℕ) : tsupport (phi n) ⊆
      ball (0 : Space d) (R + 3) ∩ {x | 0 < inner ℝ x nu} := by
    intro x hx
    have hxC := tsupport_subset_closedBall_inter_ge_inner (hphiSupport n) hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxC.1).trans_lt (by linarith)),
      (half_pos (hEtaPos n)).trans_le hxC.2⟩
  have hshiftRep (n : ℕ) :
      (fun x : Space d => (Hs.toL2 s q0 : Space d → ℝ) (shift n + x)) =ᵐ[volume]
        vshift n := by
    have h :=
      ((measurePreserving_vadd (shift n)
        (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually
        hrepQ)
    filter_upwards [h] with x hx
    simpa only [vshift, vadd_eq_add] using hx
  have hgraphShift (n : ℕ) :
      Hs.ofMemHs s (vshift n) (hmemShift n) = Hs.translate s (shift n) q0 := by
    apply (Hs.ofMemHs_eq_iff s (vshift n) (hmemShift n)
      (Hs.translate s (shift n) q0)).2
    filter_upwards
      [Hs.translate_toL2_ae s (shift n) q0, hshiftRep n] with x hx hy
    exact hx.trans hy
  have hshiftContinuous : Continuous (fun t : ℝ => -(t • nu)) :=
    ((continuous_id : Continuous (fun t : ℝ => t)).smul
      (continuous_const : Continuous (fun _ : ℝ => nu))).neg
  have hshiftTendsto : Tendsto shift atTop (𝓝 (0 : Space d)) := by
    simpa [shift, Function.comp_def] using (hshiftContinuous.tendsto 0).comp hEtaTendsto
  have htranslatedConv :
      Tendsto (fun n => Hs.ofMemHs s (vshift n) (hmemShift n)) atTop
        (nhds (p : Hs d s)) := by
    simpa only [q0] using
      ((Hs.tendsto_translate_zero s q0).comp hshiftTendsto).congr'
        (Filter.Eventually.of_forall fun n => (hgraphShift n).symm)
  have hgraphPhi (n : ℕ) :
      Hs.ofMemHs s (phi n) (hMem n) =
        hsMollifyCompactAtHs hd hs0 hs1 (vshift n)
          (hmemShift n) (hcompactShift n) (epsilon n) := by
    simp [hsMollifyCompactAtHs, phi, hepsilonPos]
  have hphiClose (n : ℕ) :
      dist (Hs.ofMemHs s (phi n) (hMem n))
        (Hs.ofMemHs s (vshift n) (hmemShift n)) < eta n := by
    rw [hgraphPhi n]
    exact (hepsilon n).2.2.2
  have hfinal : Tendsto (fun n => Hs.ofMemHs s (phi n) (hMem n)) atTop
      (nhds (p : Hs d s)) :=
    htranslatedConv.congr_dist <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (hphiClose n).le) hEtaTendsto
  refine ⟨phi, hMem, ?_⟩
  constructor
  · intro n
    exact ⟨hphiSmooth n, hphiCompact n, hphiSupportTarget n⟩
  · exact hfinal

end MathLeanDirichletHeatKernelBounds.Internal
