/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedApproximationData

/-! Actual solved approximation families for two independently admissible
strict mixed physical sources. The construction subtracts the zero-data
approximating solves while retaining the first solve's dual and Hilbert data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem independentMixed_add_sub_reassociate
    {E : Type*} [AddCommGroup E] (x y z : E) :
    (x + y) - z = x + (y - z) := by
  abel

private theorem independentMixed_sub_solutions
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H}
    {u w : Lp V 2 (volume.restrict (Ioo a b))}
    {g e : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h z : ℝ → H}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (hw : IsParabolicSolutionL1H T A a b G 0 0 w e z) :
    IsParabolicSolutionL1H T A a b (F - G) k h₀
      (u - w) (g - e) (h - z) := by
  refine ⟨hu.1, ?_, ?_, hu.2.2.2.1.sub hw.2.2.2.1, ?_, ?_⟩
  · have hsub := HasMixedEnergyTimeDerivative.sub T a b u w g e k (fun _ => 0)
      hu.1 (integrable_zero _ _ _) hu.2.1 hw.2.1
    have heq : k - (fun _ => (0 : H)) = k := funext (fun t => sub_zero (k t))
    exact Eq.mp (congrArg
      (fun l : ℝ → H => HasMixedEnergyTimeDerivative T a b (u - w) (g - e) l) heq) hsub
  · calc
      (g - e) + A.timeAction (volume.restrict (Ioo a b)) (u - w) =
          (g + A.timeAction (volume.restrict (Ioo a b)) u) -
            (e + A.timeAction (volume.restrict (Ioo a b)) w) := by
        rw [map_sub]
        abel
      _ = F - G := by rw [hu.2.2.1, hw.2.2.1]
  · filter_upwards [hu.2.2.2.2.1, hw.2.2.2.2.1, Lp.coeFn_sub u w]
      with t ht hz hsub
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, map_sub, ht, hz]
  · change h a - z a = h₀
    rw [hw.2.2.2.2.2]
    simpa using hu.2.2.2.2.2

private theorem independentMixed_tendstoUniformlyOn_sub
    {α H : Type*} [NormedAddCommGroup H]
    {fₙ gₙ : ℕ → α → H} {f g : α → H} {s : Set α}
    (hf : TendstoUniformlyOn fₙ f atTop s)
    (hg : TendstoUniformlyOn gₙ g atTop s) :
    TendstoUniformlyOn (fun n x => fₙ n x - gₙ n x)
      (fun x => f x - g x) atTop s := by
  have hf' :=
    Metric.tendstoUniformlyOn_iff.mp hf
  have hg' :=
    Metric.tendstoUniformlyOn_iff.mp hg
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [hf' (ε / 2) hε2, hg' (ε / 2) hε2] with n hfn hgn
  intro x hx
  calc
    dist (f x - g x) (fₙ n x - gₙ n x) =
        ‖(f x - g x) - (fₙ n x - gₙ n x)‖ := dist_eq_norm _ _
    _ = ‖(f x - fₙ n x) - (g x - gₙ n x)‖ := by congr 1; abel
    _ ≤ ‖f x - fₙ n x‖ + ‖g x - gₙ n x‖ := norm_sub_le _ _
    _ = dist (f x) (fₙ n x) + dist (g x) (gₙ n x) := by
      rw [← dist_eq_norm, ← dist_eq_norm]
    _ < ε := by
      exact (add_lt_add (hfn x hx) (hgn x hx)).trans_eq (by ring)

private theorem independentMixed_sub_solutions_retained
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F G₁ G₂ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H}
    {u w : Lp V 2 (volume.restrict (Ioo a b))}
    {g e : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h z : ℝ → H}
    (hu : IsParabolicSolutionL1H T A a b (F + G₁) k h₀ u g h)
    (hw : IsParabolicSolutionL1H T A a b (0 + G₂) (fun _ => 0) 0 w e z) :
    IsParabolicSolutionL1H T A a b (F + (G₁ - G₂)) k h₀
      (u - w) (g - e) (fun t => h t - z t) := by
  have hw' : IsParabolicSolutionL1H T A a b G₂ (fun _ => 0) 0 w e z :=
    Eq.mp (congrArg
      (fun B => IsParabolicSolutionL1H T A a b B (fun _ => 0) 0 w e z)
      (zero_add G₂)) hw
  have hsub := independentMixed_sub_solutions hu hw'
  exact Eq.mp (congrArg
    (fun B => IsParabolicSolutionL1H T A a b B k h₀
      (u - w) (g - e) (h - z))
    (independentMixed_add_sub_reassociate F G₁ G₂)) hsub

private theorem independentMixed_trace_sub
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure ℝ) (i : V →L[ℝ] H) (u w : Lp V 2 μ) (h z : ℝ → H)
    (hu : h =ᵐ[μ] (fun t => i (u t)))
    (hw : z =ᵐ[μ] (fun t => i (w t))) :
    (fun t => h t - z t) =ᵐ[μ] (fun t => i ((u - w) t)) := by
  filter_upwards [hu, hw, Lp.coeFn_sub u w] with t ht hz hsub
  have hsub' : (u - w) t = u t - w t := hsub
  calc
    h t - z t = i (u t) - i (w t) := congrArg₂ (fun x y : H => x - y) ht hz
    _ = i (u t - w t) := (i.map_sub (u t) (w t)).symm
    _ = i ((u - w) t) := congrArg i hsub'.symm

private theorem independentMixed_initial_sub
    {H : Type*} [AddGroup H] (h z : ℝ → H) (a : ℝ) (h₀ : H)
    (hh : h a = h₀) (hz : z a = 0) : h a - z a = h₀ :=
  (congrArg₂ (fun x y : H => x - y) hh hz).trans (sub_zero h₀)

private theorem independentMixed_integral_pair_sub
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure ℝ) (F G : Lp (V →L[ℝ] ℝ) 2 μ) (W : Lp V 2 μ) :
    (∫ t, (F - G) t (W t) ∂μ) =
      (∫ t, F t (W t) ∂μ) - ∫ t, G t (W t) ∂μ := by
  calc
    (∫ t, (F - G) t (W t) ∂μ) =
        ∫ t, (F t (W t) - G t (W t)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub F G] with t ht
      have ht' : (F - G) t = F t - G t := ht
      exact (congrArg (fun l : V →L[ℝ] ℝ => l (W t)) ht').trans
        (show (F t - G t) (W t) = F t (W t) - G t (W t) from rfl)
    _ = _ := integral_sub (dualPair_integrable F W) (dualPair_integrable G W)

/-- Construct actual bounded-source solves for two strict mixed physical
sources with independent admissible exponent pairs. Subtracting the second
zero-data family from the first preserves the first solve's `F₀`, `k`, and
`h₀`; the two represented source functionals retain their separate norm
limits and physical-source characterizations. -/
theorem independentMixedSource_exists_approximating_tensor_solution_interval
    {d : ℕ} {s a b : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ : ℝ≥0∞) (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (q₂ r₂ : ℝ≥0∞) (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (hab : a < b) (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T)
    (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f₁ f₂ : SpaceTime d → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
    (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
    (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (_hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)),
    ∃ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (G₁ G₂ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (uₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (F₁ₙ F₂ₙ :
        ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (F₁ F₂ : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
      (∀ n, G n = G₁ n - G₂ n) ∧
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
        (uₙ n) (gₙ n) (hₙ n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        G₁ n t v = ∫ x in D,
          boundedSourceApprox (hf₁.mk f₁) n (t, x) *
            (HsZero.toL2Domain s D v) x) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        G₂ n t v = ∫ x in D,
          boundedSourceApprox (hf₂.mk f₂) n (t, x) *
            (HsZero.toL2Domain s D v) x) ∧
      Tendsto uₙ atTop (𝓝 u) ∧
      TendstoUniformlyOn hₙ h atTop (Icc a b) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      h a = h₀ ∧
      Tendsto F₁ₙ atTop (𝓝 F₁) ∧
      Tendsto F₂ₙ atTop (𝓝 F₂) ∧
      (∀ n (W : ParabolicEnergy d s D (Ioo a b)),
        (∫ t in Ioo a b,
          G n t ((W.val.1 : ℝ → HsZero d s D) t)) = F₁ₙ n W - F₂ₙ n W) ∧
      (∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f₁ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F₁ W = ∫ z in Ioo a b ×ˢ D, f₁ z * φ z) ∧
      (∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f₂ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F₂ W = ∫ z in Ioo a b ×ˢ D, f₂ z * φ z) ∧
      (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (hc : HasCompactSupport η)
        (_hηI : tsupport η ⊆ Ioo a b),
        ∀ v : HsZero d s D,
          -(∫ t in Ioo a b,
              deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
            (∫ t in Ioo a b,
              η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
            (∫ t in Ioo a b, η t * F₀ t v) +
              (∫ t in Ioo a b, η t * T.pivot (k t) v) +
              (F₁ - F₂) (EnergyIntersection.smoothTensor
                (V := HsZero d s D)
                (parabolicEnergyInclusion d s D) (Ioo a b) η
                hη.continuous hc v)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk h₀
  have hdata₁ := mixedSource_exists_approximating_tensor_solution_interval
    hs hd q₁ r₁ hq₁ hr₁ hgap₁ hab D hD hbD T A hT f₁ hf₁ hN₁ F₀ k hk h₀
  -- Eliminate the existential witnesses before any algebra. These are abstract
  -- locals, so rewriting cannot expand the nested single-source choice terms.
  rcases hdata₁ with ⟨G₁, U₁, d₁, H₁, u₁, h₁, F₁ₙ, F₁, hresult₁⟩
  have hsol₁ := hresult₁.1
  have hresult₁source := hresult₁.2
  have hsource₁ := hresult₁source.1
  have hresult₁u := hresult₁source.2
  have hu₁ := hresult₁u.1
  have hresult₁trace := hresult₁u.2
  have htrace₁ := hresult₁trace.1
  have hresult₁cont := hresult₁trace.2
  have hcont₁ := hresult₁cont.1
  have hresult₁ae := hresult₁cont.2
  have hae₁ := hresult₁ae.1
  have hresult₁init := hresult₁ae.2
  have hinit₁ := hresult₁init.1
  have hresult₁Fn := hresult₁init.2
  have hF₁tendsto := hresult₁Fn.1
  have hresult₁pair := hresult₁Fn.2
  have hpair₁ := hresult₁pair.1
  have hchar₁ := hresult₁pair.2.1
  have hdata₂ := mixedSource_exists_approximating_tensor_solution_interval
    hs hd q₂ r₂ hq₂ hr₂ hgap₂ hab D hD hbD T A hT f₂ hf₂ hN₂
    (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (fun _ => (0 : Lp ℝ 2 (volume.restrict D)))
    (integrable_zero _ _ _) (0 : Lp ℝ 2 (volume.restrict D))
  rcases hdata₂ with ⟨G₂, U₂, d₂, H₂, u₂, h₂, F₂ₙ, F₂, hresult₂⟩
  have hsol₂ := hresult₂.1
  have hresult₂source := hresult₂.2
  have hsource₂ := hresult₂source.1
  have hresult₂u := hresult₂source.2
  have hu₂ := hresult₂u.1
  have hresult₂trace := hresult₂u.2
  have htrace₂ := hresult₂trace.1
  have hresult₂cont := hresult₂trace.2
  have hcont₂ := hresult₂cont.1
  have hresult₂ae := hresult₂cont.2
  have hae₂ := hresult₂ae.1
  have hresult₂init := hresult₂ae.2
  have hinit₂ := hresult₂init.1
  have hresult₂Fn := hresult₂init.2
  have hF₂tendsto := hresult₂Fn.1
  have hresult₂pair := hresult₂Fn.2
  have hpair₂ := hresult₂pair.1
  have hchar₂ := hresult₂pair.2.1
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    fun n => G₁ n - G₂ n
  let uₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    fun n => U₁ n - U₂ n
  let gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    fun n => d₁ n - d₂ n
  let hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) :=
    fun n t => H₁ n t - H₂ n t
  let u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := u₁ - u₂
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => h₁ t - h₂ t
  have hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
      (uₙ n) (gₙ n) (hₙ n) := by
    intro n
    exact independentMixed_sub_solutions_retained
      (T := T) (A := A) (F := F₀) (G₁ := G₁ n) (G₂ := G₂ n)
      (u := U₁ n) (w := U₂ n) (g := d₁ n) (e := d₂ n)
      (h := H₁ n) (z := H₂ n) (hsol₁ n) (hsol₂ n)
  have hu : Tendsto uₙ atTop (𝓝 u) := by
    change Tendsto (fun n => U₁ n - U₂ n) atTop (𝓝 (u₁ - u₂))
    exact hu₁.sub hu₂
  have htrace : TendstoUniformlyOn hₙ h atTop (Icc a b) := by
    exact independentMixed_tendstoUniformlyOn_sub htrace₁ htrace₂
  have hcont : ContinuousOn h (Icc a b) := hcont₁.sub hcont₂
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (u t)) := by
    exact independentMixed_trace_sub (volume.restrict (Ioo a b))
      T.inclusion u₁ u₂ h₁ h₂ hae₁ hae₂
  have hinit : h a = h₀ :=
    independentMixed_initial_sub h₁ h₂ a h₀ hinit₁ hinit₂
  have hFₙ : Tendsto (fun n => F₁ₙ n - F₂ₙ n) atTop (𝓝 (F₁ - F₂)) :=
    hF₁tendsto.sub hF₂tendsto
  have hpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b,
        G n t ((W.val.1 : ℝ → HsZero d s D) t)) = F₁ₙ n W - F₂ₙ n W := by
    intro n W
    calc
      (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) =
          (∫ t in Ioo a b, G₁ n t ((W.val.1 : ℝ → HsZero d s D) t)) -
            ∫ t in Ioo a b, G₂ n t ((W.val.1 : ℝ → HsZero d s D) t) :=
        independentMixed_integral_pair_sub (volume.restrict (Ioo a b))
          (G₁ n) (G₂ n) W.val.1
      _ = F₁ₙ n W - F₂ₙ n W :=
        congrArg₂ (fun x y : ℝ => x - y) (hpair₁ n W) (hpair₂ n W)
  -- Give the tensor-limit consumer its CLM-valued pairing directly. The
  -- public pairing above deliberately retains the two scalar source terms.
  have hpairDual : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, G n t (W.val.1 t)) = (F₁ₙ n - F₂ₙ n) W := by
    intro n W
    exact (hpair n W).trans
      (show F₁ₙ n W - F₂ₙ n W = (F₁ₙ n - F₂ₙ n) W from rfl)
  refine ⟨G, G₁, G₂, uₙ, gₙ, hₙ, u, h, F₁ₙ, F₂ₙ, F₁, F₂, ?_⟩
  refine ⟨?_, hsol, hsource₁, hsource₂, hu, htrace, hcont, hae, hinit,
    hF₁tendsto, hF₂tendsto, hpair, hchar₁, hchar₂, ?_⟩
  · intro n
    rfl
  · intro η hη hc hηI v
    exact parabolic_energyDual_tensor_equation_limit
      (V := HsZero d s D) (H := Lp ℝ 2 (volume.restrict D))
      (K := Lp ℝ 2 (volume : Measure (Space d))) T A
      (parabolicEnergyInclusion d s D) a b F₀ k h₀ G uₙ gₙ hₙ hsol u hu
      (fun n => F₁ₙ n - F₂ₙ n) (F₁ - F₂) hFₙ hpairDual η hη hc hηI v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
