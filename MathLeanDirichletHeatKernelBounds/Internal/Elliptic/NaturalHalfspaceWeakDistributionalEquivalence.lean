/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.HalfspaceCompactHsSmoothDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Homogeneous natural-carrier weak/smooth-operator equivalence in a
halfspace. The literal symmetric operator below is UNHALVED; its pairing
is twice the project's energyForm. No PV or viscosity assertion is made. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace ContDiff

private theorem nhwd_ball_buffer
    {d : ℕ} {s : ℝ} (f : Space d → ℝ)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (R : ℝ) (hR : 0 < R) :
    MemLocalEnergy s (ball (0 : Space d) R) (ball 0 (R + 1)) f ∧
      closure (ball (0 : Space d) R) ⊆ ball 0 (R + 1) ∧
      ∀ x ∈ ball (0 : Space d) R, ∀ y ∈ (ball (0 : Space d) (R + 1))ᶜ,
        (1 : ℝ) ≤ ‖x - y‖ := by
  have hsub : ball (0 : Space d) R ⊆ ball 0 (R + 1) := ball_subset_ball (by linarith)
  have hbig := hl (R + 1) (by linarith only [hR])
  refine ⟨⟨hbig.1, hbig.2.1.mono_measure (Measure.restrict_mono_set volume hsub),
    (fractionalEnergy_mono s f hsub (Subset.rfl)).trans_lt hbig.2.2⟩, ?_, ?_⟩
  · intro x hx
    have hh := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    exact mem_ball.mpr (lt_of_le_of_lt hh (by linarith))
  · intro x hx y hy
    have hxnorm : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hynorm : R + 1 ≤ ‖y‖ := by
      apply le_of_not_gt
      intro hh
      exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using hh))
    have ht := norm_add_le (y - x) x
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using ht
    linarith only [hxnorm, hynorm, htri]

private theorem nhwd_half_of_double (E I : ℝ) (h : 2 * E = I) :
    E = (1 / 2 : ℝ) * I := by
  calc
    E = (1 / 2 : ℝ) * (2 * E) := by ring
    _ = (1 / 2 : ℝ) * I := congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) h

/-- For a natural regional-energy profile and a signed smooth compact test,
the actual unhalved symmetric-operator pairing is integrable and equals
TWO times the bilinear energy form. This statement records the equivalent
half-pairing formula explicitly. -/
theorem natural_energyForm_eq_half_smooth_operator_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hcompact : HasCompactSupport φ) :
    Integrable (fun x : Space d => u x * (∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) volume ∧
      energyForm (fun _ : ℝ => K0) 0 u φ =
        (1 / 2 : ℝ) * (∫ x : Space d, u x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) := by
  obtain ⟨R, hR, hsupport⟩ :=
    hcompact.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
  obtain ⟨hlocal, hclosure, hsep⟩ := nhwd_ball_buffer u huLocal R hR
  obtain ⟨hL1, hdouble⟩ := local_energy_smooth_kernel_identity hd hs0 hs1 hlower hupper
    (ball (0 : Space d) R) (ball 0 (R + 1)) isBounded_ball measurableSet_ball
    measurableSet_ball hclosure 1 zero_lt_one hsep K0 hK htrans u φ hlocal
    hucont.measurable.aemeasurable.restrict hutail hφ hcompact
    ((subset_tsupport φ).trans hsupport)
  exact ⟨hL1, nhwd_half_of_double _ _ hdouble⟩

private theorem nhwd_signed_hs_extension
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤)
    (he : ∀ φ : Space d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : Space d | 0 < inner ℝ x nu} → energyForm (fun _ : ℝ => K0) 0 f φ = 0) :
    ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro R hR p
  let D : Set (Space d) := ball 0 (R + 4)
  let U : Set (Space d) := ball 0 (R + 5)
  obtain ⟨hlocal, hclosure, hsep⟩ := nhwd_ball_buffer f hl (R + 4) (by linarith only [hR])
  have hlocalDU : MemLocalEnergy s D U f := by
    simpa only [D, U, show R + 4 + 1 = R + 5 by ring] using hlocal
  have hclosureDU : closure D ⊆ U := by
    simpa only [D, U, show R + 4 + 1 = R + 5 by ring] using hclosure
  have hsepDU : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    simpa only [D, U, show R + 4 + 1 = R + 5 by ring] using hsep
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hv : MemHs s v := Hs.memHs_rep s (p : Hs d s)
  have hgraph : Hs.ofMemHs s v hv = (p : Hs d s) :=
    (Hs.ofMemHs_eq_iff s v hv (p : Hs d s)).2 EventuallyEq.rfl
  obtain ⟨phi, hMem, hProps, hConv⟩ :=
    exists_halfspace_compact_smooth_hs_approximation hd hs0 hs1 nu hnu R hR p
  have htestConv : Tendsto (fun n => Hs.ofMemHs s (phi n) (hMem n)) atTop
      (𝓝 (Hs.ofMemHs s v hv)) := by simpa only [hgraph] using hConv
  have hcapD : ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu} ⊆ D := by
    intro x hx
    exact (ball_subset_ball (by linarith : R ≤ R + 4)) hx.1
  have hvzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0 := by
    simpa only [v, Pi.zero_apply] using
      (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hcapD)
        (HsZero.exterior_ae_zero s _ p))
  have hphiD (n : ℕ) : tsupport (phi n) ⊆ D := by
    intro x hx
    exact (ball_subset_ball (by linarith : R + 3 ≤ R + 4)) ((hProps n).2.2 hx).1
  have hphiZero (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, phi n x = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet D).compl] with x hx
    by_contra hne
    exact hx (hphiD n (subset_tsupport (phi n) (Function.mem_support.mpr hne)))
  have hphiEq (n : ℕ) : energyForm (fun _ : ℝ => K0) 0 f (phi n) = 0 :=
    he (phi n) (hProps n).1 (hProps n).2.1 (fun x hx => ((hProps n).2.2 hx).2)
  have hpairConv := localEnergy_testPair_tendsto hd hs0 hK hlower hupper
    0 D U isBounded_ball measurableSet_ball measurableSet_ball hclosureDU 1 zero_lt_one hsepDU
    f hlocalDU hc.measurable.aemeasurable.restrict ht atTop phi v hMem hv hphiZero hvzero htestConv
  have hseqZero : (fun n => energyForm (fun _ : ℝ => K0) 0 f (phi n)) = (fun _ : ℕ => 0) :=
    funext hphiEq
  have hzeroConv : Tendsto (fun n => energyForm (fun _ : ℝ => K0) 0 f (phi n)) atTop (𝓝 0) := by
    rw [hseqZero]
    exact tendsto_const_nhds
  exact (tendsto_nhds_unique hzeroConv hpairConv).symm

/-- Under the explicit continuous natural regional-energy carrier, the full
signed HsZero half-ball equation is equivalent to vanishing of every signed
smooth compact interior test's actual unhalved symmetric-operator pairing.
This is a homogeneous weak/smooth-distributional identity, not a PV statement. -/
theorem natural_halfspace_weak_equation_iff_smooth_operator_pairing_zero
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (nu : Space d) (hnu : ‖nu‖ = 1) :
    (∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) ↔
    (∀ (φ : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : Space d | 0 < inner ℝ x nu} →
        Integrable (fun x : Space d => u x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) volume ∧
        (∫ x : Space d, u x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) = 0) := by
  constructor
  · intro hweak φ hφ hcompact hpositive
    obtain ⟨R, hR, hsupport⟩ :=
      hcompact.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    let D : Set (Space d) := ball 0 R ∩ {x : Space d | 0 < inner ℝ x nu}
    have hHopen : IsOpen {x : Space d | 0 < inner ℝ x nu} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hDm : MeasurableSet D := measurableSet_ball.inter hHopen.measurableSet
    have hMem : MemHs s φ := memHs_of_contDiff_compact hd hs0 hs1 φ hφ hcompact
    have hz : φ =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
      filter_upwards [ae_restrict_mem hDm.compl] with x hx
      change φ x = 0
      by_contra hne
      have hm := subset_tsupport φ (Function.mem_support.mpr hne)
      exact hx ⟨hsupport hm, hpositive hm⟩
    let p : HsZero d s D := HsZero.ofMemHs s D φ hMem hz
    have hp : (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] φ :=
      Hs.ofMemHs_ae s φ hMem
    have hrep := energyForm_congr_ae (fun _ : ℝ => K0) 0
      (EventuallyEq.rfl : u =ᵐ[volume] u) hp
    have hEzero : energyForm (fun _ : ℝ => K0) 0 u φ = 0 :=
      hrep.symm.trans (hweak R hR p)
    have hpair := natural_energyForm_eq_half_smooth_operator_pairing
      hd hs0 hs1 hlower hupper K0 hK htrans u hucont huLocal hutail φ hφ hcompact
    refine ⟨hpair.1, ?_⟩
    let I : ℝ := ∫ x : Space d, u x * (∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)
    have hhalf : (1 / 2 : ℝ) * I = 0 := hpair.2.symm.trans hEzero
    have hIz : I = 0 := (mul_eq_zero.mp hhalf).resolve_left (by norm_num)
    exact hIz
  · intro hpairing
    apply nhwd_signed_hs_extension hd hs0 hs1 hlower hupper nu hnu
      K0 hK u hucont huLocal hutail
    intro φ hφ hcompact hpositive
    have hidentity := natural_energyForm_eq_half_smooth_operator_pairing
      hd hs0 hs1 hlower hupper K0 hK htrans u hucont huLocal hutail φ hφ hcompact
    have hzero := (hpairing φ hφ hcompact hpositive).2
    have hh := hidentity.2
    rw [hzero, mul_zero] at hh
    exact hh

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
