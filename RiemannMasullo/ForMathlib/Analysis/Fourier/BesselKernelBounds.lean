module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernel

/-!
# Bounds on the Bessel kernel near the origin

Two estimates on `besselKernel σ x = ∫ (1 + τ²)^{-σ} cos (x τ) dτ` (which is `2π` times the
kernel `k(x) = (2π)⁻¹ ∫ (1 + τ²)^{-σ} e^{ixτ} dτ`), both from the subordination formula
`besselKernel_eq_integral_heatKernel`, `k_σ x = Γ(σ)⁻¹ ∫₀^∞ r^{σ-1} e^{-r} q_r(x) dr`:

* `besselKernel_zero_sub_le` (K2): `k(0) - k(r) ≤ C₂ |r|^{2σ-1}` for `1/2 < σ < 3/2`. The
  subordination integrand of the difference is at most `√π r'^{σ-3/2} min(1, r² / 4r')`; split
  at `r' = r²`.
* `besselKernel_sub_shift_ge` (K1): `c₁ h a^{2σ-2} ≤ k(a) - k(a + h)` for `0 < h ≤ a ≤ 1/2` and
  `σ ≤ 3/2`. The subordination integrand of the difference is nonnegative; restrict it to
  `r' ∈ [a², 2a²]` and bound it below there.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set

namespace RiemannMasullo

/-- The difference of two values of the Bessel kernel as one subordination integral. -/
private theorem besselKernel_sub_eq_integral {σ : ℝ} (hσ : 1 / 2 < σ) (x y : ℝ) :
    besselKernel σ x - besselKernel σ y = (Real.Gamma σ)⁻¹ *
      ∫ r in Ioi (0 : ℝ), (r ^ (σ - 1) * Real.exp (-r) * heatKernel r x -
        r ^ (σ - 1) * Real.exp (-r) * heatKernel r y) := by
  rw [besselKernel_eq_integral_heatKernel hσ x, besselKernel_eq_integral_heatKernel hσ y,
    integral_sub (integrableOn_besselKernel_integrand hσ x)
      (integrableOn_besselKernel_integrand hσ y), mul_sub]

/-- The difference of two subordination integrands, written out:
`r^{σ-1} e^{-r} (q_r(x) - q_r(y)) = √π r^{σ-3/2} e^{-r} (e^{-x²/4r} - e^{-y²/4r})`. -/
private theorem heat_integrand_sub {σ r : ℝ} (hr : 0 < r) (x y : ℝ) :
    r ^ (σ - 1) * Real.exp (-r) * heatKernel r x - r ^ (σ - 1) * Real.exp (-r) * heatKernel r y =
      Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) * Real.exp (-r) *
        (Real.exp (-x ^ 2 / (4 * r)) - Real.exp (-y ^ 2 / (4 * r))) := by
  unfold heatKernel
  rw [← rpow_mul_sqrt_pi_div hr]
  ring

/-- (K2) The kernel defect is at most `C₂ |r|^{2σ-1}`, for `1/2 < σ < 3/2`. By subordination,
`k(0) - k(r) = Γ(σ)⁻¹ ∫ √π r'^{σ-3/2} e^{-r'} (1 - e^{-r²/4r'}) dr'`; bound the integrand by
`√π r'^{σ-3/2}` on `(0, r²]` and by `√π (r²/4) r'^{σ-5/2}` beyond. The constant is
`C₂ = Γ(σ)⁻¹ √π (1/(σ - 1/2) + 1/(4 (3/2 - σ)))`. -/
theorem besselKernel_zero_sub_le {σ : ℝ} (h0 : 1 / 2 < σ) (h1 : σ < 3 / 2) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ r : ℝ, besselKernel σ 0 - besselKernel σ r ≤ C₂ * |r| ^ (2 * σ - 1) := by
  have hΓ : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos (by linarith)
  have hp0 : 0 < σ - 1 / 2 := by linarith
  have hp1 : 0 < 3 / 2 - σ := by linarith
  refine ⟨(Real.Gamma σ)⁻¹ * Real.sqrt Real.pi * (1 / (σ - 1 / 2) + 1 / (4 * (3 / 2 - σ))),
    by positivity, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sub_self, abs_zero, Real.zero_rpow (by linarith), mul_zero]
  set b : ℝ := x ^ 2 with hbdef
  have hb : 0 < b := by positivity
  set f : ℝ → ℝ := fun r ↦ r ^ (σ - 1) * Real.exp (-r) * heatKernel r 0 -
    r ^ (σ - 1) * Real.exp (-r) * heatKernel r x
  have hfint : IntegrableOn f (Ioi 0) :=
    (integrableOn_besselKernel_integrand h0 0).sub (integrableOn_besselKernel_integrand h0 x)
  -- the integrand, written out
  have key : ∀ r : ℝ, 0 < r → f r = Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) *
      (Real.exp (-r) * (1 - Real.exp (-x ^ 2 / (4 * r)))) := by
    intro r hr
    have e0 : Real.exp (-(0 : ℝ) ^ 2 / (4 * r)) = 1 := by simp
    rw [show f r = _ from heat_integrand_sub hr 0 x, e0]
    ring
  have hE : ∀ r : ℝ, 0 < r → 0 ≤ 1 - Real.exp (-x ^ 2 / (4 * r)) ∧
      1 - Real.exp (-x ^ 2 / (4 * r)) ≤ x ^ 2 / (4 * r) ∧ 1 - Real.exp (-x ^ 2 / (4 * r)) ≤ 1 := by
    intro r hr
    have h1 : -x ^ 2 / (4 * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have h2 := Real.add_one_le_exp (-x ^ 2 / (4 * r))
    have h3 := Real.exp_pos (-x ^ 2 / (4 * r))
    have h4 : -x ^ 2 / (4 * r) = -(x ^ 2 / (4 * r)) := neg_div _ _
    refine ⟨by linarith [Real.exp_le_one_iff.mpr h1], by linarith, by linarith⟩
  -- the two pieces of the split at `r = b`
  have hint1 : IntegrableOn (fun r : ℝ ↦ Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2)) (Ioc 0 b) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
      (by linarith : -1 < σ - 1 - 1 / 2)).1).const_mul _
  have hint2 : IntegrableOn (fun r : ℝ ↦ Real.sqrt Real.pi * (b / 4) * r ^ (σ - 1 - 1 / 2 - 1))
      (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : σ - 1 - 1 / 2 - 1 < -1) hb).const_mul _
  have hle1 : ∫ r in Ioc 0 b, f r ≤ ∫ r in Ioc 0 b, Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) := by
    refine setIntegral_mono_on (hfint.mono_set Ioc_subset_Ioi_self) hint1 measurableSet_Ioc
      fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    obtain ⟨hE0, -, hE1⟩ := hE r hr0
    rw [key r hr0]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact (mul_le_of_le_one_left hE0 (Real.exp_le_one_iff.mpr (by linarith))).trans hE1
  have hle2 : ∫ r in Ioi b, f r ≤
      ∫ r in Ioi b, Real.sqrt Real.pi * (b / 4) * r ^ (σ - 1 - 1 / 2 - 1) := by
    refine setIntegral_mono_on (hfint.mono_set (Ioi_subset_Ioi hb.le)) hint2 measurableSet_Ioi
      fun r hr ↦ ?_
    have hr0 : 0 < r := hb.trans hr
    obtain ⟨hE0, hE2, -⟩ := hE r hr0
    rw [key r hr0, Real.rpow_sub_one hr0.ne']
    have h3 : Real.exp (-r) * (1 - Real.exp (-x ^ 2 / (4 * r))) ≤ x ^ 2 / (4 * r) :=
      (mul_le_of_le_one_left hE0 (Real.exp_le_one_iff.mpr (by linarith))).trans hE2
    calc Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) *
          (Real.exp (-r) * (1 - Real.exp (-x ^ 2 / (4 * r))))
        ≤ Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) * (x ^ 2 / (4 * r)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Real.sqrt Real.pi * (b / 4) * (r ^ (σ - 1 - 1 / 2) / r) := by
          rw [hbdef]
          field_simp
  -- the values of the two pieces
  have hval1 : ∫ r in Ioc 0 b, Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) =
      Real.sqrt Real.pi * (b ^ (σ - 1 - 1 / 2 + 1) / (σ - 1 - 1 / 2 + 1)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hb.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hval2 : ∫ r in Ioi b, Real.sqrt Real.pi * (b / 4) * r ^ (σ - 1 - 1 / 2 - 1) =
      Real.sqrt Real.pi * (b / 4) * (-b ^ (σ - 1 - 1 / 2 - 1 + 1) / (σ - 1 - 1 / 2 - 1 + 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hb]
  -- `b ^ (σ - 1/2) = |x| ^ (2σ - 1)`
  have hbx : b ^ (σ - 1 - 1 / 2 + 1) = |x| ^ (2 * σ - 1) := by
    rw [hbdef, ← sq_abs x, ← Real.rpow_natCast_mul (abs_nonneg x)]
    congr 1
    push_cast
    ring
  have hbx' : b ^ (σ - 1 - 1 / 2 - 1 + 1) = |x| ^ (2 * σ - 1) / b := by
    rw [← hbx, Real.rpow_add_one hb.ne' (σ - 1 - 1 / 2), sub_add_cancel]
    field_simp
  rw [besselKernel_sub_eq_integral h0 0 x, ← Ioc_union_Ioi_eq_Ioi hb.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hfint.mono_set Ioc_subset_Ioi_self) (hfint.mono_set (Ioi_subset_Ioi hb.le))]
  calc (Real.Gamma σ)⁻¹ * ((∫ r in Ioc 0 b, f r) + ∫ r in Ioi b, f r)
      ≤ (Real.Gamma σ)⁻¹ * (Real.sqrt Real.pi * (b ^ (σ - 1 - 1 / 2 + 1) / (σ - 1 - 1 / 2 + 1)) +
          Real.sqrt Real.pi * (b / 4) *
            (-b ^ (σ - 1 - 1 / 2 - 1 + 1) / (σ - 1 - 1 / 2 - 1 + 1))) := by
        rw [← hval1, ← hval2]
        exact mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (inv_nonneg.mpr hΓ.le)
    _ = (Real.Gamma σ)⁻¹ * Real.sqrt Real.pi * (1 / (σ - 1 / 2) + 1 / (4 * (3 / 2 - σ))) *
          |x| ^ (2 * σ - 1) := by
        rw [hbx, hbx']
        have h2 : σ - 1 - 1 / 2 - 1 + 1 = -(3 / 2 - σ) := by ring
        have h3 : σ - 1 - 1 / 2 + 1 = σ - 1 / 2 := by ring
        rw [h2, h3]
        field_simp

/-- (K1) Lower bound for the drop of the kernel: for `0 < h ≤ a ≤ 1/2`,
`k(a) - k(a + h) ≥ c₁ h a^{2σ-2}`. By subordination the difference is
`Γ(σ)⁻¹ ∫ √π r^{σ-3/2} e^{-r} (e^{-a²/4r} - e^{-(a+h)²/4r}) dr` with a nonnegative integrand.
On `r ∈ [a², 2a²]` we have `r^{σ-3/2} ≥ (2a²)^{σ-3/2}`, `e^{-r} ≥ e^{-1/2}` and
`e^{-u} - e^{-v} ≥ e^{-v} (v - u) ≥ e^{-1} h / 4a` for `u = a²/4r`, `v = (a+h)²/4r`. The
constant is `c₁ = Γ(σ)⁻¹ √π 2^{σ-3/2} e^{-3/2} / 4`. -/
theorem besselKernel_sub_shift_ge {σ : ℝ} (h0 : 1 / 2 < σ) (h1 : σ ≤ 3 / 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ a h : ℝ, 0 < h → h ≤ a → a ≤ 1 / 2 →
      c₁ * h * a ^ (2 * σ - 2) ≤ besselKernel σ a - besselKernel σ (a + h) := by
  have hΓ : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(Real.Gamma σ)⁻¹ * Real.sqrt Real.pi * 2 ^ (σ - 1 - 1 / 2) * Real.exp (-(3 / 2)) / 4,
    by positivity, fun a h hh hha ha ↦ ?_⟩
  have ha0 : 0 < a := hh.trans_le hha
  have hp : σ - 1 - 1 / 2 ≤ 0 := by linarith
  set f : ℝ → ℝ := fun r ↦ r ^ (σ - 1) * Real.exp (-r) * heatKernel r a -
    r ^ (σ - 1) * Real.exp (-r) * heatKernel r (a + h)
  have hfint : IntegrableOn f (Ioi 0) :=
    (integrableOn_besselKernel_integrand h0 a).sub (integrableOn_besselKernel_integrand h0 (a + h))
  have key : ∀ r : ℝ, 0 < r → f r = Real.sqrt Real.pi * r ^ (σ - 1 - 1 / 2) * Real.exp (-r) *
      (Real.exp (-(a ^ 2 / (4 * r))) - Real.exp (-((a + h) ^ 2 / (4 * r)))) := by
    intro r hr
    rw [show f r = _ from heat_integrand_sub hr a (a + h), neg_div, neg_div]
  -- the integrand is nonnegative
  have hnn : ∀ r : ℝ, 0 < r → 0 ≤ f r := by
    intro r hr
    rw [key r hr]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    rw [neg_le_neg_iff]
    gcongr
    linarith
  -- the lower bound of the integrand on `[a², 2a²]`
  set K : ℝ := Real.sqrt Real.pi * (2 * a ^ 2) ^ (σ - 1 - 1 / 2) * Real.exp (-(1 / 2)) *
    (Real.exp (-1) * (h / (4 * a))) with hK
  have hlow : ∀ r ∈ Icc (a ^ 2) (2 * a ^ 2), K ≤ f r := by
    rintro r ⟨hr1, hr2⟩
    have hr0 : 0 < r := (by positivity : 0 < a ^ 2).trans_le hr1
    rw [key r hr0]
    set u := a ^ 2 / (4 * r) with hu
    set v := (a + h) ^ 2 / (4 * r) with hv
    have hv1 : v ≤ 1 := by
      rw [hv, div_le_one (by positivity)]
      nlinarith
    have hvu : h / (4 * a) ≤ v - u := by
      rw [hv, hu, div_sub_div_same, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hh ha0, mul_pos (mul_pos hh ha0) ha0]
    have hexp : Real.exp (-v) * (v - u) ≤ Real.exp (-u) - Real.exp (-v) := by
      have e : Real.exp (-u) = Real.exp (-v) * Real.exp (v - u) := by
        rw [← Real.exp_add]
        ring_nf
      have := Real.add_one_le_exp (v - u)
      have := Real.exp_pos (-v)
      rw [e]
      nlinarith
    have hE : Real.exp (-1) * (h / (4 * a)) ≤ Real.exp (-u) - Real.exp (-v) :=
      (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hvu (by positivity)
        (Real.exp_pos _).le).trans hexp
    have hrp : (2 * a ^ 2) ^ (σ - 1 - 1 / 2) ≤ r ^ (σ - 1 - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos hr0 hr2 hp
    have hr : Real.exp (-(1 / 2)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrp (Real.sqrt_nonneg _)) hr
      (Real.exp_pos _).le (by positivity)) hE (by positivity) (by positivity)
  have hsub : Icc (a ^ 2) (2 * a ^ 2) ⊆ Ioi 0 := fun r hr ↦
    (by positivity : (0 : ℝ) < a ^ 2).trans_le hr.1
  -- the arithmetic of the constant
  have e1 : (2 * a ^ 2) ^ (σ - 1 - 1 / 2) = 2 ^ (σ - 1 - 1 / 2) * a ^ (2 * σ - 3) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul ha0.le]
    congr 2
    push_cast
    ring
  have e2 : a ^ (2 * σ - 2) = a ^ (2 * σ - 3) * a := by
    rw [← Real.rpow_add_one ha0.ne']
    ring_nf
  have e3 : Real.exp (-(3 / 2)) = Real.exp (-(1 / 2)) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  calc (Real.Gamma σ)⁻¹ * Real.sqrt Real.pi * 2 ^ (σ - 1 - 1 / 2) * Real.exp (-(3 / 2)) / 4 * h *
        a ^ (2 * σ - 2)
      = (Real.Gamma σ)⁻¹ * ∫ _ in Icc (a ^ 2) (2 * a ^ 2), K := by
        rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
          max_eq_left (by nlinarith), hK, e1, e2, e3]
        field_simp
        ring
    _ ≤ (Real.Gamma σ)⁻¹ * ∫ r in Icc (a ^ 2) (2 * a ^ 2), f r := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓ.le)
        exact setIntegral_mono_on (integrableOn_const (by simp)) (hfint.mono_set hsub)
          measurableSet_Icc hlow
    _ ≤ (Real.Gamma σ)⁻¹ * ∫ r in Ioi 0, f r := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓ.le)
        refine setIntegral_mono_set hfint ?_ (ae_of_all _ fun r hr ↦ hsub hr)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact hnn r hr
    _ = besselKernel σ a - besselKernel σ (a + h) :=
        (besselKernel_sub_eq_integral h0 a (a + h)).symm

end RiemannMasullo
