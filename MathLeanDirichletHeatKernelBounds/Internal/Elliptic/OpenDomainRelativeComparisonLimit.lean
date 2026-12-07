/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RelativeEnergyIncrementConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.NegativePlateauPhaseRecovery
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BallC1AlphaDomain
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interior relative comparisons from local uniform convergence on an open
domain. The kernel witness is universal. All analytic conclusions, including
finite weighted tail, are scoped to an admissible buffered interior ball.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

theorem open_domain_relative_comparison_buffered_ball_geometry {d : ℕ}
    (x₀ : Space d) (r : ℝ) (hr : 0 < r) :
    closure (ball x₀ r) ⊆ ball x₀ (2 * r) ∧
      (∀ x ∈ ball x₀ r, ∀ y ∈ (ball x₀ (2 * r))ᶜ, r ≤ ‖x - y‖) := by
  constructor
  · apply (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    exact closedBall_subset_ball (by linarith only [hr])
  · intro x hx y hy
    have hxDist : dist x x₀ < r := hx
    have hyDist : 2 * r ≤ dist y x₀ := le_of_not_gt hy
    have htriangle := dist_triangle y x x₀
    have hdist : dist y x = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdist] at htriangle
    linarith only [hxDist, hyDist, htriangle]

theorem buffered_phase_comparison_of_eventual {d : ℕ}
    {A D : Set (Space d)} (hA : MeasurableSet A)
    (hAfin : (volume : Measure (Space d)) A ≠ ∞) (hDfin : (volume : Measure (Space d)) D ≠ ∞)
    (hAD : A ⊆ D) {un : ℕ → Space d → ℝ} {u v χ : Space d → ℝ}
    (hun : ∀ n, AEMeasurable (un n) (volume.restrict A))
    (hu : AEMeasurable u (volume.restrict A))
    (hConv : ∀ x ∈ A, Tendsto (fun n => un n x) atTop (𝓝 (u x)))
    (hv : ∀ᵐ x ∂volume.restrict Aᶜ, v x = 0)
    (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ A, χ x = 1)
    {δ : ℝ} (hδ : 0 < δ) (hErr : ∀ᶠ n in atTop, ∀ x ∈ A, |un n x - u x| ≤ δ / 2)
    {Mn En : ℕ → ℝ} {Mlim Elim : ℝ}
    (hMn : ∀ n, 0 ≤ Mn n) (hM : Tendsto Mn atTop (𝓝 Mlim)) (hE : Tendsto En atTop (𝓝 Elim))
    (hComp : ∀ᶠ n in atTop, 0 ≤ En n + Mn n *
      ((volume (D ∩ {x | 0 < un n x + v x - δ * χ x})).toReal -
        (volume (D ∩ {x | 0 < un n x})).toReal)) :
    0 ≤ Elim + Mlim *
      ((volume (A ∩ {x | 0 < u x + v x})).toReal - (volume (A ∩ {x | 0 < u x})).toReal) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hErr.and hComp)
  have hShift := Filter.tendsto_add_atTop_nat N
  refine buffered_phase_comparison_limit_nonneg volume A hA hAfin
    (fun _ => D) (fun _ => hDfin) (fun _ => hAD) (fun n => un (n + N)) u v
    (fun n => hun (n + N)) hu ?_ hv (fun _ => χ) (fun _ => hχnonneg)
    (fun _ => hχone) (fun _ => δ) (fun _ => hδ) ?_
    (fun n => Mn (n + N)) Mlim (fun n => hMn (n + N)) (hM.comp hShift)
    (fun n => En (n + N)) Elim (hE.comp hShift) (fun n => (hN _ (Nat.le_add_left N n)).2)
  · filter_upwards [ae_restrict_mem hA] with x hx
    exact (hConv x hx).comp hShift
  · intro n
    filter_upwards [ae_restrict_mem hA] with x hx
    exact (hN _ (Nat.le_add_left N n)).1 x hx

theorem relative_increment_remove_plateau {d : ℕ} {K : Space d → Space d → ℝ≥0∞}
    {u v χ : Space d → ℝ} {X : ℝ} :
    let q : ℝ → Space d → ℝ := fun δ x => v x - δ * χ x
    let F : (Space d → ℝ) → Space d × Space d → ℝ := fun p z =>
      energyIntegrand (fun _ : ℝ => K) 0 (fun x => u x + p x) (fun x => u x + p x) z -
        energyIntegrand (fun _ : ℝ => K) 0 u u z
    let J : (Space d → ℝ) → ℝ := fun p => ∫ z, F p z
    Integrable (F v) volume → Integrable (F (fun x => v x + χ x)) volume →
    Integrable (F χ) volume → Integrable (F (fun x => -χ x)) volume →
    (∀ δ : ℝ, 0 < δ → 0 ≤ J (q δ) + X) → 0 ≤ J v + X := by
  intro q F J hFv hFvχ hFχ hFnegχ hbuffered
  have hpolynomial (δ : ℝ) :
      J (q δ) = (1 + δ) * J v - δ * J (fun x => v x + χ x) +
        ((δ + δ ^ 2) / 2) * J χ +
        ((δ + δ ^ 2) / 2) * J (fun x => -χ x) := by
    have hidentity : F (q δ) = fun z =>
        (1 + δ) * F v z - δ * F (fun x => v x + χ x) z +
          ((δ + δ ^ 2) / 2) * F χ z +
          ((δ + δ ^ 2) / 2) * F (fun x => -χ x) z := by
      funext z
      dsimp only [F, q, energyIntegrand]
      ring
    have h1 := hFv.const_mul (1 + δ)
    have h2 := hFvχ.const_mul δ
    have h3 := hFχ.const_mul ((δ + δ ^ 2) / 2)
    have h4 := hFnegχ.const_mul ((δ + δ ^ 2) / 2)
    change (∫ z, F (q δ) z) = _
    rw [hidentity]
    have hsplit := integral_add ((h1.sub h2).add h3) h4
    have hsplit3 := integral_add (h1.sub h2) h3
    have hsplit2 := integral_sub h1 h2
    simp only [Pi.add_apply, Pi.sub_apply] at hsplit hsplit3 hsplit2
    simp only [hsplit, hsplit3, hsplit2, integral_const_mul, J]
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hεpositive (m : ℕ) : 0 < ε m := by
    dsimp only [ε]
    positivity
  have hεzero : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcoeff : Tendsto (fun m => (ε m + (ε m) ^ 2) / 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hεzero.add (hεzero.pow 2)).div_const 2
  have hone : Tendsto (fun m => 1 + ε m) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hεzero
  have hJ : Tendsto (fun m => J (q (ε m))) atTop (𝓝 (J v)) := by
    have ht : Tendsto
        (fun m => (1 + ε m) * J v - ε m * J (fun x => v x + χ x) +
          ((ε m + (ε m) ^ 2) / 2) * J χ +
          ((ε m + (ε m) ^ 2) / 2) * J (fun x => -χ x))
        atTop (𝓝 (J v)) := by
      simpa only [one_mul, zero_mul, sub_zero, add_zero] using
        (((hone.mul_const (J v)).sub
          (hεzero.mul_const (J (fun x => v x + χ x)))).add
          (hcoeff.mul_const (J χ))).add
          (hcoeff.mul_const (J (fun x => -χ x)))
    exact ht.congr' (Filter.Eventually.of_forall fun m => (hpolynomial (ε m)).symm)
  exact ge_of_tendsto (hJ.add_const (X))
      (Filter.Eventually.of_forall fun m => hbuffered (ε m) (hεpositive m))

/-- The plateau perturbations preserve the fractional Sobolev class and
vanish outside the comparison ball. -/
theorem ball_cutoff_plateau_perturbations {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d) {r c : ℝ} (hr : 0 < r) (h2r : 0 < 2 * r)
    {w : Space d → ℝ} (hw : MemHs s w) :
    let A := ball x₀ r
    let D := ball x₀ (2 * r)
    let v : Space d → ℝ := fun x => c * w x
    let χ : Space d → ℝ := ballCutoff x₀ (2 * r) h2r
    let q : ℝ → Space d → ℝ := fun δ x => v x - δ * χ x
    (∀ᵐ x ∂volume.restrict Aᶜ, w x = 0) →
    MemHs s v ∧ (∀ᵐ x ∂volume.restrict Aᶜ, v x = 0) ∧
    (∀ᵐ x ∂volume.restrict Dᶜ, v x = 0) ∧ MemHs s χ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ A, χ x = 1) ∧ (∀ᵐ x ∂volume.restrict Dᶜ, χ x = 0) ∧
    (∀ δ, MemHs s (q δ)) ∧ (∀ δ, ∀ᵐ x ∂volume.restrict Dᶜ, q δ x = 0) := by
  intro A D v χ q hwsupport
  have hAD : A ⊆ D := ball_subset_ball (by linarith only [hr])
  have hDmeas : MeasurableSet D := isOpen_ball.measurableSet
  have hv : MemHs s v := by
    change MemHs s (c • w)
    exact hw.smul s c
  have hvzeroA : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Aᶜ, v x = 0 := by
    filter_upwards [hwsupport] with x hx
    simp only [v, hx, mul_zero]
  have hvzeroD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hAD) hvzeroA
  have hχ : MemHs s χ := ballCutoff_memHs hd s hs0 hs1 x₀ (2 * r) h2r
  have hχnonneg (x : Space d) : 0 ≤ χ x :=
    (ballCutoff_mem_Icc x₀ (2 * r) h2r x).1
  have hχone (x : Space d) (hx : x ∈ A) : χ x = 1 := by
    apply ballCutoff_one x₀ (2 * r) h2r
    rw [show (2 * r) / 2 = r by ring]
    exact ball_subset_closedBall hx
  have hχzero (x : Space d) (hx : x ∉ D) : χ x = 0 := by
    change ballCutoff x₀ (2 * r) h2r x = 0
    apply Function.notMem_support.mp
    rw [ballCutoff_support]
    intro hxsmall
    apply hx
    change dist x x₀ < 2 * r
    change dist x x₀ < 3 * (2 * r) / 4 at hxsmall
    linarith only [hxsmall, hr]
  have hχzeroD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, χ x = 0 := by
    filter_upwards [ae_restrict_mem hDmeas.compl] with x hx
    exact hχzero x hx
  have hq (δ : ℝ) : MemHs s (q δ) := by
    have heq : q δ = v + (-δ) • χ := by
      funext x
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hv.add s (hχ.smul s (-δ))
  have hqzero (δ : ℝ) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, q δ x = 0 := by
    filter_upwards [hvzeroD, hχzeroD] with x hxv hxχ
    simp only [q, hxv, hxχ, mul_zero, sub_zero]
  exact ⟨hv, hvzeroA, hvzeroD, hχ, hχnonneg, hχone, hχzeroD, hq, hqzero⟩

/-- One static translation-invariant elliptic kernel subsequence preserves all
interior ball comparisons using convergence locally uniformly on `Ω` only.
The actual eventual regional, local-L² and tail budgets and actual prelimit
relative comparisons are inputs. Local energy, finite limit tail, difference
integrability, and the full relative comparison are produced on every ball
whose fourfold closed enlargement lies in `Ω`. No tail conclusion is asserted
when there is no admissible ball.
-/
theorem exists_ellipticKernel_open_domain_relative_comparison_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ Ω : Set (Space d), IsOpen Ω →
        ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
          (∀ n, AEMeasurable (un n) (volume : Measure (Space d))) →
          AEMeasurable u (volume : Measure (Space d)) →
          TendstoLocallyUniformlyOn un u atTop Ω →
          Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x))
            atTop (𝓝 0) →
          (∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ (4 * r) ⊆ Ω →
            ∃ B L T : ℝ≥0∞, B < ⊤ ∧ L < ⊤ ∧ T < ⊤ ∧
              ∀ᶠ n : ℕ in atTop,
                fractionalEnergy s (ball x₀ (2 * r)) (ball x₀ (4 * r)) (un n) ≤ B ∧
                  eLpNorm (un n) 2
                    ((volume : Measure (Space d)).restrict (ball x₀ (2 * r))) ≤ L ∧
                  weightedTailNorm s (un n) ≤ T) →
          ∀ (Mn : ℕ → ℝ) (Mlim : ℝ), (∀ n, 0 ≤ Mn n) →
            Tendsto Mn atTop (𝓝 Mlim) →
            (∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
              ∀ w : Space d → ℝ, MemHs s w →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r)ᶜ,
                  w x = 0) → ∀ c : ℝ, ∀ᶠ n : ℕ in atTop,
                0 ≤ (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
                  energyIntegrand (fun _ : ℝ => Kn n) 0
                      (fun x => un n x + c * w x) (fun x => un n x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) +
                  Mn n *
                    ((volume (ball x₀ r ∩ {x | 0 < un n x + c * w x})).toReal -
                      (volume (ball x₀ r ∩ {x | 0 < un n x})).toReal)) →
            ∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ (4 * r) ⊆ Ω →
              weightedTailNorm s u < ⊤ ∧
              MemLocalEnergy s (ball x₀ r) (ball x₀ (2 * r)) u ∧
              ∀ w : Space d → ℝ, MemHs s w →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r)ᶜ,
                  w x = 0) → ∀ c : ℝ,
                Integrable
                  (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                      (fun x => u x + c * w x) (fun x => u x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)
                  (volume : Measure (Space d × Space d)) ∧
                Integrable
                  (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                      (fun x => u x + c * w x) (fun x => u x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)
                  ((volume : Measure (Space d × Space d)).restrict
                    (((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ)) ∧
                0 ≤ (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
                  energyIntegrand (fun _ : ℝ => Kinf) 0
                      (fun x => u x + c * w x) (fun x => u x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kinf) 0 u u z) +
                  Mlim *
                    ((volume (ball x₀ r ∩ {x | 0 < u x + c * w x})).toReal -
                      (volume (ball x₀ r ∩ {x | 0 < u x})).toReal) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hdata⟩ :=
    exists_ellipticKernel_fixed_supported_relative_increment_convergence
      hd hs0 hs1 hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro Ω _hΩ un u hmeasn hmeasu hlocal hweighted hbudgets Mn Mlim hMn hM
    hcomparison x₀ r hr hclosed4Ω
  have h2r : 0 < 2 * r := mul_pos (by norm_num) hr
  let A : Set (Space d) := ball x₀ r
  let D : Set (Space d) := ball x₀ (2 * r)
  let U : Set (Space d) := ball x₀ (4 * r)
  have hAmeas : MeasurableSet A := isOpen_ball.measurableSet
  have hDmeas : MeasurableSet D := isOpen_ball.measurableSet
  have hAfinite : (volume : Measure (Space d)) A ≠ ⊤ := measure_ball_ne_top
  have hDfinite : (volume : Measure (Space d)) D ≠ ⊤ := measure_ball_ne_top
  have hAD : A ⊆ D := ball_subset_ball (by linarith only [hr])
  have hDU : D ⊆ U := ball_subset_ball (by linarith only [hr])
  have hclosed2Ω : closedBall x₀ (2 * r) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hclosed4Ω
  have hclosedrΩ : closedBall x₀ r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hclosed4Ω
  have hAΩ : A ⊆ Ω := ball_subset_closedBall.trans hclosedrΩ
  have hclosureD : closure D ⊆ U := by
    simpa only [D, U, show 2 * (2 * r) = 4 * r by ring] using
      (open_domain_relative_comparison_buffered_ball_geometry x₀ (2 * r) h2r).1
  have hsepD : ∀ x ∈ D, ∀ y ∈ Uᶜ, 2 * r ≤ ‖x - y‖ := by
    simpa only [D, U, show 2 * (2 * r) = 4 * r by ring] using
      (open_domain_relative_comparison_buffered_ball_geometry x₀ (2 * r) h2r).2
  obtain ⟨B, L, T, hB, hL, hT, hbudget⟩ := hbudgets x₀ r hr hclosed4Ω
  obtain ⟨hlocalD, htailD, houterTests⟩ :=
    hdata (1 / 2) D U
      (isC1AlphaDomain_ball hd (1 / 2) (by norm_num) (by norm_num) x₀ (2 * r) h2r)
      (by norm_num) isBounded_ball isOpen_ball.measurableSet hclosureD
      (2 * r) h2r hsepD un u hmeasn hmeasu hweighted B L T hB hL hT hbudget
  have hlocalr : MemLocalEnergy s A D u := hlocalD.mono hAD hDU
  refine ⟨htailD, hlocalr, ?_⟩
  intro w hw hwsupport c
  let v : Space d → ℝ := fun x => c * w x
  let χ : Space d → ℝ := ballCutoff x₀ (2 * r) h2r
  let q : ℝ → Space d → ℝ := fun δ x => v x - δ * χ x
  let F : (Space d → ℝ) → Space d × Space d → ℝ := fun p z =>
    energyIntegrand (fun _ : ℝ => Kinf) 0
        (fun x => u x + p x) (fun x => u x + p x) z -
      energyIntegrand (fun _ : ℝ => Kinf) 0 u u z
  let J : (Space d → ℝ) → ℝ := fun p => ∫ z, F p z
  let P : ℝ :=
    (volume (A ∩ {x | 0 < u x + v x})).toReal -
      (volume (A ∩ {x | 0 < u x})).toReal
  obtain ⟨hv, hvzeroA, hvzeroD, hχ, hχnonneg, hχone, hχzeroD, hq, hqzero⟩ :=
    ball_cutoff_plateau_perturbations hd hs0 hs1 x₀ (c := c) hr h2r hw hwsupport
  have hvariation (p : Space d → ℝ) (hp : MemHs s p)
      (hpzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, p x = 0) :=
    localEnergy_relative_increment hd hs0 hKinf hlower hupper 0 D U
      isBounded_ball hDmeas isOpen_ball.measurableSet hclosureD
      (2 * r) h2r hsepD u p hlocalD
      (hmeasu.restrict (s := Uᶜ)) htailD hp hpzero 1
  have hF (p : Space d → ℝ) (hp : MemHs s p)
      (hpzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, p x = 0) :
      Integrable (F p) (volume : Measure (Space d × Space d)) := by
    simpa only [F, one_mul] using (hvariation p hp hpzero).1
  have hactive (p : Space d → ℝ) (hp : MemHs s p)
      (hpzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, p x = 0) :
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F p z) = J p := by
    simpa only [F, J, one_mul] using (hvariation p hp hpzero).2.2.2
  have hbuffered (δ : ℝ) (hδ : 0 < δ) : 0 ≤ J (q δ) + Mlim * P := by
    let En : ℕ → ℝ := fun n =>
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
            (fun x => un (σ n) x + q δ x) (fun x => un (σ n) x + q δ x) z -
          energyIntegrand (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) (un (σ n)) z
    have hEn : Tendsto En atTop (𝓝 (J (q δ))) := by
      rw [← hactive (q δ) (hq δ) (hqzero δ)]
      simpa only [En, F, one_mul] using
        (houterTests (q δ) (hq δ) (hqzero δ) 1).2.2.2.2
    have hcompσ : ∀ᶠ n : ℕ in atTop,
        0 ≤ En n + Mn (σ n) *
          ((volume (D ∩ {x | 0 < un (σ n) x + q δ x})).toReal -
            (volume (D ∩ {x | 0 < un (σ n) x})).toReal) := by
      simpa only [En, D, one_mul] using
        hσ.tendsto_atTop.eventually
          (hcomparison x₀ (2 * r) h2r hclosed2Ω (q δ) (hq δ) (hqzero δ) 1)
    have huniform : TendstoUniformlyOn un u atTop (closedBall x₀ r) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall x₀ r)).mp (hlocal.mono hclosedrΩ)
    have herr : ∀ᶠ n : ℕ in atTop,
        ∀ x ∈ A, |un (σ n) x - u x| ≤ δ / 2 := by
      have he := Metric.tendstoUniformlyOn_iff.mp huniform (δ / 2) (half_pos hδ)
      filter_upwards [hσ.tendsto_atTop.eventually he] with n hn x hx
      have hx' : x ∈ closedBall x₀ r := ball_subset_closedBall hx
      have hb : |un (σ n) x - u x| < δ / 2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hn x hx'
      exact hb.le
    refine buffered_phase_comparison_of_eventual hAmeas hAfinite hDfinite hAD
      (fun n => (hmeasn (σ n)).restrict) hmeasu.restrict
      (fun x hx => (hlocal.tendsto_at (hAΩ hx)).comp hσ.tendsto_atTop) hvzeroA
      hχnonneg hχone hδ herr (fun n => hMn (σ n)) (hM.comp hσ.tendsto_atTop) hEn ?_
    simpa only [q, add_sub_assoc] using hcompσ
  have hvχ : MemHs s (fun x => v x + χ x) := hv.add s hχ
  have hvχzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      v x + χ x = 0 := by
    filter_upwards [hvzeroD, hχzeroD] with x hxv hxχ
    rw [show v x = 0 from hxv, show χ x = 0 from hxχ, add_zero]
  have hnegχ : MemHs s (fun x => -χ x) := by
    have heq : (fun x => -χ x) = (-1 : ℝ) • χ := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [heq]
    exact hχ.smul s (-1)
  have hnegχzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      -χ x = 0 := by
    filter_upwards [hχzeroD] with x hx
    rw [show χ x = 0 from hx, neg_zero]
  have hFv := hF v hv hvzeroD
  have hFvχ := hF (fun x => v x + χ x) hvχ hvχzero
  have hFχ := hF χ hχ hχzeroD
  have hFnegχ := hF (fun x => -χ x) hnegχ hnegχzero
  have hfinal : 0 ≤ J v + Mlim * P :=
    relative_increment_remove_plateau hFv hFvχ hFχ hFnegχ hbuffered
  obtain ⟨hclosurer, hsepr⟩ :=
    open_domain_relative_comparison_buffered_ball_geometry x₀ r hr
  have horiginal := localEnergy_relative_increment hd hs0 hKinf hlower hupper
    0 A D isBounded_ball hAmeas hDmeas hclosurer r hr hsepr u w hlocalr
    (hmeasu.restrict (s := Dᶜ)) htailD hw hwsupport c
  have hsmallActive :
      (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kinf) 0
            (fun x => u x + c * w x) (fun x => u x + c * w x) z -
          energyIntegrand (fun _ : ℝ => Kinf) 0 u u z) = J v := by
    simpa only [J, F, v, A] using horiginal.2.2.2
  refine ⟨horiginal.1, horiginal.2.1, ?_⟩
  rw [hsmallActive]
  simpa only [P, A, v] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal

end
