/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearGeneric
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffFarBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffCommutatorIdentity

/-! Conditional spatial infrastructure for any actual nested cutoff. Both Hs
classes are explicit inputs; natural public consumers must construct them. The
signed identity and global coercivity use this very same cutoff. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem signedGeneric_memHs_congr_ae {s : ℝ}
    {v w : Space d → ℝ} (hv : MemHs s v)
    (hvw : v =ᵐ[(volume : Measure (Space d))] w) : MemHs s w := by
  refine ⟨hv.1.ae_eq hvw, ?_⟩
  rw [← fractionalEnergy_congr_ae s Set.univ Set.univ hvw]
  exact hv.2

private theorem signedGeneric_energyIntegrand_square_difference
    (K : Kernel d) (t : ℝ) (eta u : Space d → ℝ)
    (z : Space d × Space d) :
    energyIntegrand K t (fun x => eta x * u x) (fun x => eta x * u x) z -
        energyIntegrand K t u (fun x => eta x * (eta x * u x)) z =
      u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 *
        (K t z.1 z.2).toReal := by
  simp only [energyIntegrand]
  ring

private theorem cutoff_energy_identity_of_supported_pair
    (hd : 0 < d) {s lambda Lambda : ℝ} (hs0 : 0 < s)
    {K : Kernel d} (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K) (t : ℝ)
    (E N : Set (Space d)) (hEb : Bornology.IsBounded E)
    (hE : MeasurableSet E) (hN : MeasurableSet N) (hEN : E ⊆ N)
    (hclosure : closure E ⊆ N) (delta : ℝ) (hdelta : 0 < delta)
    (hsep : ∀ x ∈ E, ∀ y ∈ Nᶜ, delta ≤ ‖x - y‖)
    (eta uₜ : Space d → ℝ) (hηE : ∀ x ∉ E, eta x = 0)
    (hu : MemLocalEnergy s N N uₜ)
    (hext : AEMeasurable uₜ (volume.restrict Nᶜ))
    (hweighted : weightedTailNorm s uₜ < ∞)
    (hηuHs : MemHs s (fun x => eta x * uₜ x))
    (hη2Hs : MemHs s (fun x => eta x ^ 2 * uₜ x))
    (hfar : IntegrableOn (fun z : Space d × Space d =>
      eta z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal) (N ×ˢ Nᶜ) volume) :
    let f := fun x => eta x * uₜ x
    let g := fun x => eta x ^ 2 * uₜ x
    Integrable (energyIntegrand K t f f) volume ∧
      Integrable (energyIntegrand K t uₜ g) volume ∧
      energyForm K t uₜ g = energyForm K t f f -
        (1 / 2 : ℝ) * (∫ z : Space d × Space d in N ×ˢ N,
          uₜ z.1 * uₜ z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal) -
        ∫ z : Space d × Space d in N ×ˢ Nᶜ,
          eta z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal := by
  let f : Space d → ℝ := fun x => eta x * uₜ x
  let gNested : Space d → ℝ := fun x => eta x * (eta x * uₜ x)
  let g : Space d → ℝ := fun x => eta x ^ 2 * uₜ x
  let nearIntegrand : Space d × Space d → ℝ := fun z =>
    uₜ z.1 * uₜ z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  let farIntegrand : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal
  let nearError : ℝ := (1 / 2 : ℝ) * ∫ z in N ×ˢ N, nearIntegrand z
  let farError : ℝ := ∫ z in N ×ˢ Nᶜ, farIntegrand z
  have hηN : ∀ x ∉ N, eta x = 0 := fun x hx => hηE x (fun hxE => hx (hEN hxE))
  have hEta2Eq : gNested =ᵐ[(volume : Measure (Space d))] g := by
    filter_upwards [] with x
    dsimp [gNested, g]
    ring
  have hηηuHs₀ : MemHs s gNested :=
    signedGeneric_memHs_congr_ae hη2Hs hEta2Eq.symm
  have hcut : Integrable (energyIntegrand K t f f) volume :=
    energyIntegrand_integrable hd hK hlambda hLambda t f f hηuHs hηuHs
  have htestZero : ∀ x ∉ E, f x = 0 := by
    intro x hx
    dsimp [f]
    rw [hηE x hx]
    ring
  have hη2Zero : ∀ x ∉ E, gNested x = 0 := by
    intro x hx
    dsimp [gNested]
    rw [hηE x hx]
    simp
  have hlocal : MemLocalEnergy s E N uₜ := by
    refine ⟨hu.1,
      hu.2.1.mono_measure (Measure.restrict_mono hEN le_rfl), ?_⟩
    exact (fractionalEnergy_mono s uₜ hEN (Subset.refl N)).trans_lt hu.2.2
  have hraw : Integrable (energyIntegrand K t uₜ gNested) volume := by
    exact localEnergy_testPair_integrable hd hs0 hK hlambda hLambda t
      E N hEb hE hN hclosure delta hdelta hsep uₜ gNested hlocal hext hweighted
      hηηuHs₀ (ae_restrict_of_forall_mem hE.compl hη2Zero)
  have hcomm := energyForm_cutoff_commutator hK t E N hE hN hEN
    eta uₜ f hηN htestZero hcut hraw
  have hnearPairCut : localInteractionPair K t N N f f =
      (1 / 2 : ℝ) * ∫ z in N ×ˢ N,
        energyIntegrand K t f f z := by
    rw [localInteractionPair_regional]
  have hnearPairRaw : localInteractionPair K t N N uₜ gNested =
      (1 / 2 : ℝ) * ∫ z in N ×ˢ N,
        energyIntegrand K t uₜ gNested z := by
    rw [localInteractionPair_regional]
  have hpoint : ∀ z : Space d × Space d,
      energyIntegrand K t f f z - energyIntegrand K t uₜ gNested z =
        nearIntegrand z := by
    intro z
    exact signedGeneric_energyIntegrand_square_difference K t eta uₜ z
  have hnearPair : localInteractionPair K t N N f f -
      localInteractionPair K t N N uₜ gNested = nearError := by
    rw [hnearPairCut, hnearPairRaw]
    calc
      _ = (1 / 2 : ℝ) *
          ((∫ z in N ×ˢ N, energyIntegrand K t f f z) -
            ∫ z in N ×ˢ N, energyIntegrand K t uₜ gNested z) := by ring
      _ = (1 / 2 : ℝ) *
          ∫ z in N ×ˢ N,
            (energyIntegrand K t f f z -
              energyIntegrand K t uₜ gNested z) := by
        rw [← integral_sub hcut.integrableOn hraw.integrableOn]
      _ = nearError := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have hfarProd : Integrable farIntegrand
      (((volume : Measure (Space d)).restrict N).prod
        ((volume : Measure (Space d)).restrict Nᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact hfar
  have hfarFubini : ∫ z in N ×ˢ Nᶜ, farIntegrand z =
      ∫ x in N, ∫ y in Nᶜ, farIntegrand (x, y) := by
    rw [space_pair_restrict_eq_prod]
    exact integral_prod farIntegrand hfarProd
  have hfarSection (x : Space d) :
      (∫ y in Nᶜ, farIntegrand (x, y)) =
        g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal) := by
    calc
      _ = ∫ y in Nᶜ,
          g x * (uₜ y * (K t x y).toReal) := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [farIntegrand, g]
        ring
      _ = _ := by rw [integral_const_mul]
  have hQzero : ∀ x ∉ E,
      g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal) = 0 := by
    intro x hx
    rw [show g x = 0 by
      dsimp [g]
      rw [hηE x hx]
      simp]
    simp
  have hEfull :
      (∫ x in E, g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal)) =
        ∫ x, g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hQzero
  have hNfull :
      (∫ x in N, g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal)) =
        ∫ x, g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact hQzero x (fun hxE => hx (hEN hxE))
  have hfarCommute :
      (∫ x in E, eta x *
          (∫ y in Nᶜ, uₜ y * (K t x y).toReal) * f x) = farError := by
    calc
      _ = ∫ x in E,
          g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [f, g]
        ring
      _ = ∫ x in N,
          g x * (∫ y in Nᶜ, uₜ y * (K t x y).toReal) :=
        hEfull.trans hNfull.symm
      _ = ∫ x in N, ∫ y in Nᶜ, farIntegrand (x, y) := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hfarSection)]
      _ = farError := by
        rw [← hfarFubini]
  have hformDifference : energyForm K t f f -
      energyForm K t uₜ gNested = nearError + farError := by
    calc
      _ = energyForm K t f f -
          energyForm K t uₜ gNested := rfl
      _ = localInteractionPair K t N N f f -
          localInteractionPair K t N N uₜ gNested +
            ∫ x in E, eta x *
              (∫ y in Nᶜ, uₜ y * (K t x y).toReal) * f x := by
        exact hcomm.2
      _ = nearError + farError := by rw [hnearPair, hfarCommute]
  have hidentityNested : energyForm K t uₜ gNested =
      energyForm K t f f - nearError - farError := by
    linarith only [hformDifference]
  have hformRaw : energyForm K t uₜ gNested = energyForm K t uₜ g :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl hEta2Eq
  have hidentity : energyForm K t uₜ g =
      energyForm K t f f - nearError - farError := by
    calc
      _ = energyForm K t uₜ gNested := hformRaw.symm
      _ = _ := hidentityNested
  have hpairRaw : energyIntegrand K t uₜ gNested =ᵐ[volume]
      energyIntegrand K t uₜ g := by
    have hp := ae_pair_of_ae hEta2Eq hEta2Eq
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hrawFinal : Integrable (energyIntegrand K t uₜ g) volume :=
    hraw.congr hpairRaw
  exact ⟨hcut, hrawFinal, hidentity⟩

/-- Any actual bounded gap-Lipschitz cutoff supported in the open midpoint
ball satisfies the signed identity, actual near/far estimates and global
coercivity. The original function needs only regional energy and finite tails.
The two actual product Hs classes are conditional infrastructure inputs. -/
theorem nestedBallCutoff_signed_energy_identity_global_lower_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi)
    (x₀ : Space d) (R rho sigma : ℝ)
    (hR : 0 < R) (hRrho : R / 2 ≤ rho)
    (hrhosigma : rho < sigma) (_hSigmaR : sigma ≤ R)
    (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (_hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (houter : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (u : SpaceTime d → ℝ)
    (hu : MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma)
      (fun x => u (t, x)))
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ))
    (hweighted : weightedTailNorm s (fun y : Space d => u (t, y)) < ∞)
    (htail : tail s (R / 2) x₀ u t < ∞)
    (hetaHs : MemHs s (fun x => eta x * u (t, x)))
    (heta2Hs : MemHs s (fun x => eta x ^ 2 * u (t, x))) :
    let Cnear : ℝ := (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    MemHs s (fun x => eta x * u (t, x)) ∧
    MemHs s (fun x => eta x ^ 2 * u (t, x)) ∧
    Integrable
      (energyIntegrand K t
        (fun x => eta x * u (t, x))
        (fun x => eta x * u (t, x))) volume ∧
    Integrable
      (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) volume ∧
    IntegrableOn
      (fun z : Space d × Space d =>
        u (t, z.1) * u (t, z.2) * (eta z.1 - eta z.2) ^ 2 *
          (K t z.1 z.2).toReal)
      (Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma) volume ∧
    IntegrableOn
      (fun z : Space d × Space d =>
        eta z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
          (K t z.1 z.2).toReal)
      (Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ) volume ∧
    energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x)) =
      energyForm K t (fun x => eta x * u (t, x))
          (fun x => eta x * u (t, x)) -
        (1 / 2 : ℝ) *
          (∫ z : Space d × Space d in
            Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
            u (t, z.1) * u (t, z.2) *
              (eta z.1 - eta z.2) ^ 2 *
                (K t z.1 z.2).toReal) -
        (∫ z : Space d × Space d in
          Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
          eta z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
            (K t z.1 z.2).toReal) ∧
    |(1 / 2 : ℝ) *
        (∫ z : Space d × Space d in
          Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
          u (t, z.1) * u (t, z.2) *
            (eta z.1 - eta z.2) ^ 2 *
              (K t z.1 z.2).toReal)| ≤
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
        (∫ x : Space d in Metric.ball x₀ sigma,
          (u (t, x)) ^ 2) ∧
    (∫ z : Space d × Space d in
        Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
      |eta z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
        (K t z.1 z.2).toReal|) ≤
      Lambda * (2 * sigma / (sigma - rho)) ^
          ((d : ℝ) + 2 * s) *
        (∫ x : Space d in Metric.ball x₀ sigma,
          |u (t, x)|) *
        ((R / 2) ^ (-2 * s) *
          (tail s (R / 2) x₀ u t).toReal) ∧
    energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x)) ≥
      (lambda / 2) *
        (fractionalEnergy s Set.univ Set.univ
          (fun x => eta x * u (t, x))).toReal -
        Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
          (∫ x : Space d in Metric.ball x₀ sigma,
            (u (t, x)) ^ 2) -
        Lambda * (2 * sigma / (sigma - rho)) ^
            ((d : ℝ) + 2 * s) *
          (∫ x : Space d in Metric.ball x₀ sigma,
            |u (t, x)|) *
          ((R / 2) ^ (-2 * s) *
            (tail s (R / 2) x₀ u t).toReal) := by
  intro Cnear
  have hrho : 0 ≤ rho := le_trans (half_pos hR).le hRrho
  let N : Set (Space d) := Metric.ball x₀ sigma
  let E : Set (Space d) := Metric.ball x₀ ((rho + 3 * sigma) / 4)
  let mid : ℝ := (rho + sigma) / 2
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let f : Space d → ℝ := fun x => eta x * uₜ x
  let g : Space d → ℝ := fun x => eta x ^ 2 * uₜ x
  let nearIntegrand : Space d × Space d → ℝ := fun z =>
    uₜ z.1 * uₜ z.2 * (eta z.1 - eta z.2) ^ 2 *
      (K t z.1 z.2).toReal
  let farIntegrand : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal
  let nearError : ℝ := (1 / 2 : ℝ) * ∫ z in N ×ˢ N, nearIntegrand z
  let farError : ℝ := ∫ z in N ×ˢ Nᶜ, farIntegrand z
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hgap : 0 < sigma - rho := sub_pos.mpr hrhosigma
  have hRsigma : R / 2 ≤ sigma := le_trans hRrho hrhosigma.le
  have hmidGap : sigma - mid = (sigma - rho) / 2 := by
    dsimp [mid]
    ring
  have hmidSigma : mid < sigma := by
    dsimp [mid]
    linarith
  have hmidNonneg : 0 ≤ mid := by
    dsimp [mid]
    linarith
  have hthetaSigma : (rho + 3 * sigma) / 4 < sigma := by
    linarith
  have hdelta : 0 < sigma - (rho + 3 * sigma) / 4 := by
    linarith
  have hEN : E ⊆ N := Metric.ball_subset_ball hthetaSigma.le
  have hclosure : closure E ⊆ N :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hthetaSigma)
  have hsep : ∀ x ∈ E, ∀ y ∈ Nᶜ,
      sigma - (rho + 3 * sigma) / 4 ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < (rho + 3 * sigma) / 4 := hx
    have hy' : sigma ≤ dist y x₀ := le_of_not_gt hy
    have ht := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at ht
    linarith only [hx', hy', ht]
  have hsupport : Function.support eta ⊆ Metric.ball x₀ mid := fun x hx =>
    houter (subset_tsupport eta hx)
  have hηE : ∀ x ∉ E, eta x = 0 := by
    have hmE : Metric.ball x₀ mid ⊆ E := Metric.ball_subset_ball (by dsimp [mid]; linarith)
    intro x hx
    exact Function.notMem_support.mp (fun hx' => hx (hmE (hsupport hx')))
  have hηmeas : Measurable eta := hlip.continuous.measurable
  have hΛ : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2) :=
    kernel_measurable_fixedTime hK t
  have hKup : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro x y hxy
    exact (hK.2.2 t x y hxy).2
  have hnear := nestedBallCutoff_near_error_integrable_bound (Cnear := Cnear)
    hd hs0 hs1 hCchi x₀ hrhosigma rfl eta hrange hlip
    Lambda K hΛ t hKm hKup uₜ hu.2.1
  have hfar := nestedBallCutoff_far_error_integrable_bound
    hd hs0 x₀ hR hRsigma hmidNonneg hmidSigma eta hηmeas hrange
    hsupport hΛ t hKm hKup u hu.2.1 hext htail
  obtain ⟨hcut, hrawFinal, hidentity⟩ :=
    cutoff_energy_identity_of_supported_pair hd hs0 hlambda hLambda hK t
      E N Metric.isBounded_ball hE hN hEN hclosure _ hdelta hsep eta uₜ hηE
      hu hext hweighted hetaHs heta2Hs hfar.1
  have hfactor : sigma / (sigma - mid) =
      2 * sigma / (sigma - rho) := by
    rw [hmidGap]
    field_simp [ne_of_gt hgap]
  have hfarBound :
      (∫ z in N ×ˢ Nᶜ, |farIntegrand z|) ≤
        Lambda * (2 * sigma / (sigma - rho)) ^
          ((d : ℝ) + 2 * s) *
          (∫ x in N, |uₜ x|) *
          ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
    simpa only [farIntegrand, uₜ, N, hfactor] using hfar.2
  have hbaseLower := energyForm_lower_bound hd hK hlambda hLambda t f hetaHs
  have hnearUpper : nearError ≤
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
        (∫ x in N, (uₜ x) ^ 2) :=
    (le_abs_self nearError).trans hnear.2
  have hfarUpper : farError ≤
      Lambda * (2 * sigma / (sigma - rho)) ^
        ((d : ℝ) + 2 * s) *
        (∫ x in N, |uₜ x|) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
    calc
      _ ≤ |farError| := le_abs_self farError
      _ ≤ ∫ z in N ×ˢ Nᶜ, |farIntegrand z| := abs_integral_le_integral_abs
      _ ≤ _ := hfarBound
  have hlower : energyForm K t uₜ g ≥
      (lambda / 2) *
        (fractionalEnergy s Set.univ Set.univ f).toReal -
        Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
          (∫ x in N, (uₜ x) ^ 2) -
        Lambda * (2 * sigma / (sigma - rho)) ^
          ((d : ℝ) + 2 * s) *
          (∫ x in N, |uₜ x|) *
          ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
    rw [hidentity]
    exact sub_le_sub (sub_le_sub hbaseLower hnearUpper) hfarUpper
  exact ⟨hetaHs, heta2Hs, hcut, hrawFinal, hnear.1, hfar.1,
    hidentity, hnear.2, hfarBound, hlower⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
