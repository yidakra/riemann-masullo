module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-! # Spacing bounds at positive width and on the line

At width `α > 0` the Sobolev space `W(α, s)` is `L²(μ𝔽 · d(L))`, with `L` the logarithm of the
idele class norm and `d(x) = e^{2α|x|} (1 + x²)^{s/2}`, and a simple zero in the interior of the
strip keeps one jet. This file proves `stripSpacing_core`: let `j` and `j'` be jets of order zero
of one angular type `ω`, at points `z = b + iγ` and `z' ≠ z` with `|b| ≤ α/4` and
`|z' - z| ≤ α/8`. If the row of `j` in the geometric kernel of
`Isolated.spectralStripGeometricKernel_blocks_bddAbove` is bounded by `B`, then the derivative at
`z` of the eigenvalue `M(w) = ∫ φ · twist(χ ω)(w)` of convolution is at most `C |z' - z|`, with
`C = 8 B (I₊ / I₋)^{1/2} / α²` depending on `α`, `s` and `B` only. `Sec4b_Isolated` derives from
it that the open statement at positive width implies this bound, and from `stripSpacing_line_core`
the bounds on the line described at the end. This file does not import `Sec4b_Isolated`.

The proof has four parts.
- Riesz vectors. For `|Re w| < α` the pairing `v ↦ ∫ v χ_ω e^{wL}` is the inner product with a
  vector `R_w` of `W(α, s)` whose norm is `(c ∫ e^{2 Re(w) τ} / d)^{1/2}`
  (`stripSpacing_riesz_exp`). It is bounded above for `|Re w| ≤ 3α/4` (`stripSpacing_energy_le`)
  and below for `|Re w| < α` (`stripSpacing_energy_ge`). The functional of the jet at `z` is the
  pairing at `z`, so its norm is at least `‖R_z‖` (`stripSpacing_jet_norm_ge`).
- Convolution. By Fubini, the transform `F_v(w) = ∫ v χ_ω e^{wL}` of `A(φ) v` is `M(w) F_v(w)`
  (`stripSpacing_conv`), and `F_v` is holomorphic on the strip `|Re w| < α`
  (`stripSpacing_transform_differentiableAt`).
- Values. Let `u = S_a x_j` and `y = A(φ) u - M(z) u`. Then `F_u(z) = 1` and `F_u(z') = 0`, by
  biorthogonality (`stripSpacing_coord`), and `G = (M - M(z)) F_u` is the transform of `y`. By the
  row bound, `|G(w)| ≤ ‖R_w‖ ‖y‖ ≤ B ‖R_w‖ / ‖R_z‖` (`stripSpacing_output_le`).
- Schwarz. `G` vanishes at `z` and `z'`, and `G'(z) = M'(z)`. Two applications of the Schwarz
  lemma on the disc of radius `α/2` about `z` give `|M'(z)| ≤ C |z' - z|`
  (`stripSpacing_deriv_le_of_two_zeros`, `stripSpacing_spacing_of_values`).

On the line, at width zero and order `s > 3`, there is no strip to be holomorphic in, and
`stripSpacing_line_core` uses one more derivative instead. Let `j` be a jet of order zero at
ordinate `γ`, and `j' ≠ j` one of the same type at `γ'`, with no condition on the other zeros.
If the row of `j` is bounded by `B` and `∫ τ² |e^{iδτ} - 1|² / d ≤ K |δ|^{2β}` for every `δ`,
then `|m'(γ)| ≤ C |γ' - γ|^β`, where `m(t) = M(it)`.
- The transform `H(t) = ∫ y χ_ω e^{itL} = (m(t) - m(γ)) F_u(t)` is differentiable, and its
  derivative is the pairing of `y` with `iL χ_ω e^{itL}` (`stripSpacing_line_hasDerivAt`). So
  `H'` is Hölder of order `β` with constant `‖y‖ (c K)^{1/2}` (`stripSpacing_line_deriv_sub_le`).
- `H` vanishes at `γ` and `γ'`, and `H'(γ) = m'(γ)`. Rolle's theorem for the real and imaginary
  parts of `H` on `[γ, γ']` gives `|m'(γ)| ≤ 2 ‖y‖ (c K)^{1/2} |γ' - γ|^β` (`stripSpacing_rolle`).
- The Hölder integral holds with `β = 1/2` at `s = 4` (`stripSpacing_line_four_holder`), and with
  every `β ≤ 1` such that `2β < s - 3` (`stripSpacing_line_holder`).
-/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

section Real

/-- The density of the symmetric interval `[-α, α]` is `e^{2α|x|} (1 + x²)^{s/2}` (a copy of the
private `symmIntervalSobolevDensity_eq` of `Sec2`). -/
private theorem stripSpacing_density_eq {α : ℝ} (hα : 0 ≤ α) (s x : ℝ) :
    intervalSobolevDensity (-α) α s x = Real.exp (2 * α * |x|) * (1 + x ^ 2) ^ (s / 2) := by
  rw [intervalSobolevDensity]
  congr 1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [abs_of_nonpos hx, max_eq_left]
    · congr 1
      ring
    · exact Real.exp_le_exp.mpr (by nlinarith)

/-- The density of the symmetric interval is positive (a copy of the private
`lineTwo_intervalSobolevDensity_pos` of `Sec4b_LineTwo`). -/
private theorem stripSpacing_density_pos (α s x : ℝ) : 0 < intervalSobolevDensity (-α) α s x := by
  rw [intervalSobolevDensity]
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- The density of the symmetric interval is measurable. -/
theorem stripSpacing_density_measurable (α s : ℝ) :
    Measurable (intervalSobolevDensity (-α) α s) := by
  unfold intervalSobolevDensity
  fun_prop

/-- `e^{-c|x|} x^{2k}` is integrable for `c > 0` (a copy of the private
`integrable_exp_neg_abs_mul_pow` of `Sec2`). -/
private theorem stripSpacing_integrable_exp_neg_abs_mul_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|) * x ^ (2 * k)) volume := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-c * |x|) * x ^ (2 * k)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul (continuous_id.pow (2 * k))
  let M : ℝ := ((2 * k).factorial : ℝ) / c ^ (2 * k) +
    ((2 * k + 2).factorial : ℝ) / c ^ (2 * k + 2)
  have hdom : Integrable (fun x : ℝ ↦ M * (1 + x ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnonneg : 0 ≤ Real.exp (-c * |x|) * x ^ (2 * k) :=
    mul_nonneg (Real.exp_pos _).le (Even.pow_nonneg (even_two_mul k) x)
  rw [Real.norm_of_nonneg hnonneg]
  have hu : 0 ≤ c * |x| := mul_nonneg hc.le (abs_nonneg x)
  have h1 : (c * |x|) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp (c * |x|) :=
    Real.pow_div_factorial_le_exp (c * |x|) hu (2 * k)
  have h2 : (c * |x|) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) ≤ Real.exp (c * |x|) :=
    Real.pow_div_factorial_le_exp (c * |x|) hu (2 * k + 2)
  have hfac1 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hfac2 : (0 : ℝ) < ((2 * k + 2).factorial : ℝ) := by positivity
  have hc1 : 0 < c ^ (2 * k) := pow_pos hc _
  have hc2 : 0 < c ^ (2 * k + 2) := pow_pos hc _
  have hpow1 : x ^ (2 * k) ≤ (((2 * k).factorial : ℝ) / c ^ (2 * k)) * Real.exp (c * |x|) := by
    have hmul : (c * |x|) ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * Real.exp (c * |x|) := by
      linarith [(div_le_iff₀ hfac1).mp h1]
    have hxa : |x| ^ (2 * k) = x ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [mul_pow, hxa] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hc1]
    linarith
  have hpow2 : x ^ (2 * k) * x ^ 2 ≤
      (((2 * k + 2).factorial : ℝ) / c ^ (2 * k + 2)) * Real.exp (c * |x|) := by
    have hmul : (c * |x|) ^ (2 * k + 2) ≤ ((2 * k + 2).factorial : ℝ) * Real.exp (c * |x|) := by
      linarith [(div_le_iff₀ hfac2).mp h2]
    have hxa : |x| ^ (2 * k + 2) = x ^ (2 * k) * x ^ 2 := by
      rw [pow_add, pow_mul, sq_abs, ← pow_mul]
    rw [mul_pow, hxa] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
    linarith
  have hsum : x ^ (2 * k) * (1 + x ^ 2) ≤ M * Real.exp (c * |x|) := by
    have : x ^ (2 * k) * (1 + x ^ 2) = x ^ (2 * k) + x ^ (2 * k) * x ^ 2 := by ring
    rw [this]
    have : M * Real.exp (c * |x|) =
        (((2 * k).factorial : ℝ) / c ^ (2 * k)) * Real.exp (c * |x|) +
        (((2 * k + 2).factorial : ℝ) / c ^ (2 * k + 2)) * Real.exp (c * |x|) := by
      dsimp only [M]
      ring
    linarith
  have hexp_neg : Real.exp (-c * |x|) = (Real.exp (c * |x|))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hexp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), mul_comm (M * _), ← mul_assoc]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  linarith

/-- For `|σ| ≤ α - δ` the weighted moment `τ^{2k} e^{2στ} / d(τ)` of the reciprocal density is at
most `e^{-2δ|τ|} τ^{2k}`. -/
theorem stripSpacing_weight_le {α s σ δ : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hσ : |σ| ≤ α - δ)
    (k : ℕ) (τ : ℝ) :
    τ ^ (2 * k) * Real.exp (2 * σ * τ) * (intervalSobolevDensity (-α) α s τ)⁻¹ ≤
      Real.exp (-(2 * δ) * |τ|) * τ ^ (2 * k) := by
  rw [stripSpacing_density_eq hα, mul_inv]
  have h1 : ((1 + τ ^ 2) ^ (s / 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg τ]) (by linarith))
  have h1' : 0 ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
  have h2 : Real.exp (2 * σ * τ) * (Real.exp (2 * α * |τ|))⁻¹ ≤ Real.exp (-(2 * δ) * |τ|) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : σ * τ ≤ |σ| * |τ| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg τ, mul_le_mul_of_nonneg_right hσ (abs_nonneg τ)]
  have h0 : 0 ≤ τ ^ (2 * k) := (even_two_mul k).pow_nonneg τ
  calc τ ^ (2 * k) * Real.exp (2 * σ * τ) *
        ((Real.exp (2 * α * |τ|))⁻¹ * ((1 + τ ^ 2) ^ (s / 2))⁻¹)
      = τ ^ (2 * k) * (Real.exp (2 * σ * τ) * (Real.exp (2 * α * |τ|))⁻¹) *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by ring
    _ ≤ τ ^ (2 * k) * Real.exp (-(2 * δ) * |τ|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 h0) h1 h1' (mul_nonneg h0 (Real.exp_pos _).le)
    _ = _ := by ring

/-- For `|σ| < α` the weighted moment `τ^{2k} e^{2στ} / d(τ)` is integrable. -/
theorem stripSpacing_weight_integrable {α s σ : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hσ : |σ| < α)
    (k : ℕ) :
    Integrable (fun τ : ℝ ↦
      τ ^ (2 * k) * Real.exp (2 * σ * τ) * (intervalSobolevDensity (-α) α s τ)⁻¹) := by
  have hδ : 0 < 2 * (α - |σ|) := by linarith
  refine (stripSpacing_integrable_exp_neg_abs_mul_pow hδ k).mono' ?_ (ae_of_all _ fun τ ↦ ?_)
  · exact (((measurable_id.pow_const _).mul (by fun_prop)).mul
      (stripSpacing_density_measurable α s).inv).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ((even_two_mul k).pow_nonneg τ)
      (Real.exp_pos _).le) (inv_nonneg.mpr (stripSpacing_density_pos α s τ).le))]
    exact stripSpacing_weight_le hα hs (le_of_eq (by ring)) k τ

/-- The order-zero case of `stripSpacing_weight_le`. -/
theorem stripSpacing_weight_le' {α s σ δ : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hσ : |σ| ≤ α - δ)
    (τ : ℝ) :
    Real.exp (2 * σ * τ) * (intervalSobolevDensity (-α) α s τ)⁻¹ ≤ Real.exp (-(2 * δ) * |τ|) := by
  simpa using stripSpacing_weight_le hα hs hσ 0 τ

/-- The order-zero case of `stripSpacing_weight_integrable`. -/
theorem stripSpacing_weight_integrable' {α s σ : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hσ : |σ| < α) :
    Integrable (fun τ : ℝ ↦ Real.exp (2 * σ * τ) * (intervalSobolevDensity (-α) α s τ)⁻¹) := by
  simpa using stripSpacing_weight_integrable hα hs hσ 0

/-- `e^{-2δ|τ|}` is integrable for `δ > 0`. -/
theorem stripSpacing_integrable_exp_neg_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun τ : ℝ ↦ Real.exp (-(2 * δ) * |τ|)) := by
  simpa using stripSpacing_integrable_exp_neg_abs_mul_pow (by linarith : 0 < 2 * δ) 0

/-- For `|b| ≤ α`, `e^{2bτ} / d(τ) ≥ e^{-2α|τ|} / d(τ)`. -/
theorem stripSpacing_weight_ge {α s b : ℝ} (hb : |b| ≤ α) (τ : ℝ) :
    Real.exp (-(2 * α) * |τ|) * (intervalSobolevDensity (-α) α s τ)⁻¹ ≤
      Real.exp (2 * b * τ) * (intervalSobolevDensity (-α) α s τ)⁻¹ := by
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (inv_nonneg.mpr (stripSpacing_density_pos α s τ).le)
  have h3 : -(b * τ) ≤ |b| * |τ| := by rw [← abs_mul]; exact neg_le_abs _
  nlinarith [abs_nonneg τ, mul_le_mul_of_nonneg_right hb (abs_nonneg τ)]

/-- The lower energy `∫ e^{-2α|τ|} / d(τ)` is finite and positive, for `α > 0`. -/
theorem stripSpacing_lower_energy {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    Integrable (fun τ : ℝ ↦ Real.exp (-(2 * α) * |τ|) * (intervalSobolevDensity (-α) α s τ)⁻¹) ∧
      0 < ∫ τ : ℝ, Real.exp (-(2 * α) * |τ|) * (intervalSobolevDensity (-α) α s τ)⁻¹ := by
  have hpos (τ : ℝ) : 0 < Real.exp (-(2 * α) * |τ|) * (intervalSobolevDensity (-α) α s τ)⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.mpr (stripSpacing_density_pos α s τ))
  have hint : Integrable (fun τ : ℝ ↦
      Real.exp (-(2 * α) * |τ|) * (intervalSobolevDensity (-α) α s τ)⁻¹) := by
    refine (stripSpacing_integrable_exp_neg_abs hα).mono' ?_ (ae_of_all _ fun τ ↦ ?_)
    · exact ((by fun_prop : Measurable fun τ : ℝ ↦ Real.exp (-(2 * α) * |τ|)).mul
        (stripSpacing_density_measurable α s).inv).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hpos τ).le]
      have h1 : (intervalSobolevDensity (-α) α s τ)⁻¹ ≤ 1 := by
        rw [stripSpacing_density_eq hα.le]
        apply inv_le_one_of_one_le₀
        exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (Real.one_le_rpow (by nlinarith [sq_nonneg τ]) (by linarith))
      calc _ ≤ Real.exp (-(2 * α) * |τ|) * 1 :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = _ := mul_one _
  refine ⟨hint, (integral_pos_iff_support_of_nonneg (fun τ ↦ (hpos τ).le) hint).mpr ?_⟩
  have hsupp : Function.support (fun τ : ℝ ↦
      Real.exp (-(2 * α) * |τ|) * (intervalSobolevDensity (-α) α s τ)⁻¹) = univ :=
    eq_univ_of_forall fun τ ↦ Function.mem_support.mpr (hpos τ).ne'
  rw [hsupp, Real.volume_univ]
  exact ENNReal.zero_lt_top

end Real

section Schwarz

/-- Two applications of the Schwarz lemma. Let `G` be holomorphic on the disc of radius `2r`
about `z` and bounded there by `S`, and let it vanish at `z` and at a point `z' ≠ z` with
`|z' - z| < r`. Then `|G'(z)| ≤ S |z' - z| / (2r²)`. -/
theorem stripSpacing_deriv_le_of_two_zeros {G : ℂ → ℂ} {z z' : ℂ} {r S : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ G (Metric.ball z (2 * r)))
    (hS : ∀ w ∈ Metric.ball z (2 * r), ‖G w‖ ≤ S)
    (hz : G z = 0) (hz' : G z' = 0) (hzz' : ‖z' - z‖ < r) (hne : z' ≠ z) :
    ‖deriv G z‖ ≤ S / (2 * r ^ 2) * ‖z' - z‖ := by
  have h2r : 0 < 2 * r := by linarith
  have hg_le : ∀ w ∈ Metric.ball z (2 * r), ‖dslope G z w‖ ≤ S / (2 * r) := by
    intro w hw
    refine Complex.norm_dslope_le_div_of_mapsTo_ball hd (fun v hv ↦ ?_) hw
    rw [Metric.mem_closedBall, hz, dist_zero_right]
    exact hS v hv
  have hgd : DifferentiableOn ℂ (dslope G z) (Metric.ball z (2 * r)) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds z h2r)).mpr hd
  have hsub : Metric.ball z' r ⊆ Metric.ball z (2 * r) := by
    intro v hv
    rw [Metric.mem_ball] at hv ⊢
    calc dist v z ≤ dist v z' + dist z' z := dist_triangle _ _ _
      _ < r + r := add_lt_add hv (by rwa [dist_eq_norm])
      _ = 2 * r := by ring
  have hgz' : dslope G z z' = 0 := by
    rw [dslope_of_ne _ hne, slope_def_module, hz, hz', sub_self, smul_zero]
  have key := Complex.norm_dslope_le_div_of_mapsTo_ball (hgd.mono hsub)
    (R₂ := S / (2 * r)) (fun v hv ↦ by
      rw [Metric.mem_closedBall, hgz', dist_zero_right]
      exact hg_le v (hsub hv))
    (show z ∈ Metric.ball z' r by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hzz')
  rw [dslope_of_ne _ hne.symm, slope_def_module, hgz', sub_zero, dslope_same, norm_smul,
    norm_inv, norm_sub_rev] at key
  have hpos : 0 < ‖z' - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [inv_mul_le_iff₀ hpos] at key
  calc ‖deriv G z‖ ≤ ‖z' - z‖ * (S / (2 * r) / r) := key
    _ = S / (2 * r ^ 2) * ‖z' - z‖ := by field_simp

end Schwarz

section Holomorphy

/-- Differentiation under the integral sign for exponential moments: if `h ℓ^n e^{σℓ}` is
integrable for every `σ ∈ (α, β)` and every `n`, then `w ↦ ∫ h e^{wℓ}` is complex differentiable
at every point of the strip `α < Re w < β`. A shortened copy of the private
`iteratedDeriv_exp_moment_of_measurable` of `Ch09_HardySobolev/Sec2`. -/
private theorem stripSpacing_differentiableAt_exp_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {h : X → ℂ} {ℓ : X → ℝ} (hℓ : Measurable ℓ) {α β : ℝ}
    (hint : ∀ σ ∈ Ioo α β, ∀ n : ℕ,
      Integrable (fun x ↦ h x * (ℓ x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (ℓ x : ℂ))) μ)
    {z : ℂ} (hz : z.re ∈ Ioo α β) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∫ x, h x * Complex.exp (w * (ℓ x : ℂ)) ∂μ) z := by
  let F : ℕ → ℂ → X → ℂ := fun n w x ↦ h x * (ℓ x : ℂ) ^ n * Complex.exp (w * (ℓ x : ℂ))
  have hℓc : Measurable fun x ↦ (ℓ x : ℂ) := Complex.measurable_ofReal.comp hℓ
  have hexpc : ∀ w : ℂ, Measurable fun x ↦ Complex.exp (w * (ℓ x : ℂ)) := fun w ↦
    Complex.measurable_exp.comp (hℓc.const_mul w)
  have hm : AEStronglyMeasurable h μ := by
    refine ((hint z.re hz 0).aestronglyMeasurable.mul
      (hexpc (-(z.re : ℂ))).aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
    show h x * (ℓ x : ℂ) ^ 0 * Complex.exp ((z.re : ℂ) * (ℓ x : ℂ)) *
      Complex.exp (-(z.re : ℂ) * (ℓ x : ℂ)) = h x
    rw [pow_zero, mul_one, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, mul_one]
  have hFm : ∀ n w, AEStronglyMeasurable (F n w) μ := fun n w ↦
    (hm.mul (hℓc.pow_const n).aestronglyMeasurable).mul (hexpc w).aestronglyMeasurable
  have hnorm : ∀ n (w : ℂ) (x : X),
      ‖F n w x‖ = ‖h x‖ * |ℓ x| ^ n * Real.exp (w.re * ℓ x) := by
    intro n w x
    have hre : (w * (ℓ x : ℂ)).re = w.re * ℓ x := by simp
    show ‖h x * (ℓ x : ℂ) ^ n * Complex.exp (w * (ℓ x : ℂ))‖ = _
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      hre]
  have hFi : ∀ n (w : ℂ), w.re ∈ Ioo α β → Integrable (F n w) μ := fun n w hw ↦
    (hint w.re hw n).mono (hFm n w) (ae_of_all _ fun x ↦ le_of_eq (by
      show ‖F n w x‖ = ‖F n (w.re : ℂ) x‖
      rw [hnorm, hnorm, Complex.ofReal_re]))
  have hderiv : HasDerivAt (fun w ↦ ∫ x, F 0 w x ∂μ) (∫ x, F 1 z x ∂μ) z := by
    obtain ⟨ε, hε, hεa, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ α < z.re - ε ∧ z.re + ε < β := by
      have h0 : 0 < min (z.re - α) (β - z.re) := lt_min (sub_pos.2 hz.1) (sub_pos.2 hz.2)
      have h1 := min_le_left (z.re - α) (β - z.re)
      have h2 := min_le_right (z.re - α) (β - z.re)
      exact ⟨min (z.re - α) (β - z.re) / 2, half_pos h0, by linarith, by linarith⟩
    have hlo : ((z.re - ε : ℝ) : ℂ).re ∈ Ioo α β := by
      rw [Complex.ofReal_re]
      exact ⟨hεa, by linarith⟩
    have hhi : ((z.re + ε : ℝ) : ℂ).re ∈ Ioo α β := by
      rw [Complex.ofReal_re]
      exact ⟨by linarith, hεb⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Eventually.of_forall (hFm 0)) (hFi 0 z hz) (hFm 1 z)
      (ae_of_all _ fun x w' hw' ↦ ?_)
      ((hFi 1 _ hlo).norm.add (hFi 1 _ hhi).norm)
      (ae_of_all _ fun x w' _ ↦ ?_)).2
    · show ‖F 1 w' x‖ ≤ ‖F 1 ((z.re - ε : ℝ) : ℂ) x‖ + ‖F 1 ((z.re + ε : ℝ) : ℂ) x‖
      rw [hnorm, hnorm, hnorm, Complex.ofReal_re, Complex.ofReal_re]
      have h2 : ‖w' - z‖ < ε := by
        rw [← dist_eq_norm]
        exact hw'
      have h1 := (Complex.abs_re_le_norm (w' - z)).trans_lt h2
      rw [Complex.sub_re] at h1
      obtain ⟨hl, hu⟩ := abs_lt.1 h1
      have hexp : Real.exp (w'.re * ℓ x) ≤
          Real.exp ((z.re - ε) * ℓ x) + Real.exp ((z.re + ε) * ℓ x) := by
        rcases le_total 0 (ℓ x) with hx | hx
        · have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ z.re + ε - w'.re) hx
          exact (Real.exp_le_exp.2 (by nlinarith)).trans
            (le_add_of_nonneg_left (Real.exp_pos _).le)
        · have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ w'.re - z.re + ε) (neg_nonneg.2 hx)
          exact (Real.exp_le_exp.2 (by nlinarith)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
      calc ‖h x‖ * |ℓ x| ^ (0 + 1) * Real.exp (w'.re * ℓ x)
          ≤ ‖h x‖ * |ℓ x| ^ (0 + 1) *
            (Real.exp ((z.re - ε) * ℓ x) + Real.exp ((z.re + ε) * ℓ x)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := mul_add _ _ _
    · exact (((hasDerivAt_id' w').mul_const (ℓ x : ℂ)).cexp.const_mul
        (h x * (ℓ x : ℂ) ^ 0)).congr_deriv (by
          show h x * (ℓ x : ℂ) ^ 0 * (Complex.exp (w' * (ℓ x : ℂ)) * (1 * (ℓ x : ℂ))) =
            h x * (ℓ x : ℂ) ^ (0 + 1) * Complex.exp (w' * (ℓ x : ℂ))
          ring)
  have hM : (fun w : ℂ ↦ ∫ x, h x * Complex.exp (w * (ℓ x : ℂ)) ∂μ) =
      fun w ↦ ∫ x, F 0 w x ∂μ := by
    funext w
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    show h x * Complex.exp (w * (ℓ x : ℂ)) = h x * (ℓ x : ℂ) ^ 0 * Complex.exp (w * (ℓ x : ℂ))
    rw [pow_zero, mul_one]
  rw [hM]
  exact hderiv.differentiableAt

end Holomorphy

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "ν𝔽" => canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F)
  (continuousIdeleClassNorm F) ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
local notation "L" => logIdeleClassNorm F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s
local notation "d(" α ", " s ")" => intervalSobolevDensity (-α) α s

local instance stripSpacingCanonicalHaar : (ν𝔽).IsHaarMeasure :=
  (existsUnique_canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F) (continuousIdeleClassNorm F)
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩).exists.choose_spec.1

/-- `logNorm` sends `μ𝔽` to `c • volume` (a copy of the private `lineTwo_log_preserving` of
`Sec4b_LineTwo`). -/
private theorem stripSpacing_log_preserving :
    MeasurePreserving (logIdeleClassNorm F) μ𝔽 (lineTwoScalar F • volume) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ𝔽 ν𝔽]
  exact (orbitalJet_logNorm_measurePreserving (F := F)).smul_measure _

/-- A function of the log norm is integrable when its profile is. -/
theorem stripSpacing_integrable_comp_log {G : ℝ → ℝ} (hG : Integrable G) :
    Integrable (fun y : C𝔽 ↦ G (L y)) μ𝔽 :=
  (stripSpacing_log_preserving (F := F)).integrable_comp_of_integrable
    (hG.smul_measure_nnreal (c := lineTwoScalar F))

/-- The squared norm in `W(α, s)` of a unimodular function times a profile of the log norm is
`c ∫ |U|² d`, with `d` the density of the symmetric interval. -/
theorem stripSpacing_norm_sq {α s : ℝ} (w : W(α, s)) (u : C𝔽 → ℂ) (hu : ∀ y, ‖u y‖ = 1)
    (U : ℝ → ℂ) (hU : Measurable U) (hw : (w : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ u y * U (L y)) :
    ‖w‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖U τ‖ ^ 2 * d(α, s) τ := by
  let ρ : C𝔽 → ℝ := fun y ↦ if (false : Bool) = true
    then (d(α, s) (L y))⁻¹ else d(α, s) (L y)
  have hρ : Measurable ρ := by
    simp only [ρ, Bool.false_eq_true, ite_false]
    exact lineTwo_measurable_density (F := F) α s
  have hρpos (y : C𝔽) : 0 < ρ y := by
    simp only [ρ, Bool.false_eq_true, ite_false]
    exact stripSpacing_density_pos α s _
  have h1 := weightedL2_norm_sq_eq μ𝔽 hρ hρpos w
  rw [h1]
  calc
    _ = ∫ y, ‖U (L y)‖ ^ 2 * d(α, s) (L y) ∂μ𝔽 := by
      refine integral_congr_ae (hw.mono fun y hy ↦ ?_)
      simp only [ρ, Bool.false_eq_true, ite_false, hy, norm_mul, hu, one_mul]
    _ = _ := by
      rw [lineTwo_integral_comp_log (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ)
        ((hU.norm.pow_const 2).mul (stripSpacing_density_measurable α s)).aestronglyMeasurable,
        smul_eq_mul]

/-- A unimodular character times a profile of the log norm with finite energy lies in
`W(α, s)`. -/
theorem stripVec_memLp {α s : ℝ} (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ)) :
    MemLp (fun y : C𝔽 ↦ star (η y : ℂ) * U (L y)) 2
      (intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-α) α s false) := by
  have hm : Measurable (fun y : C𝔽 ↦ star (η y : ℂ) * U (L y)) :=
    ((continuous_star.comp (continuous_subtype_val.comp η.continuous)).measurable).mul
      (hU.comp (lineTwo_measurable_logNorm (F := F)))
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  simp only [intervalSobolevMeasure, Bool.false_eq_true, ite_false]
  rw [integrable_withDensity_iff (lineTwo_measurable_density (F := F) α s).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (stripSpacing_integrable_comp_log hUi).congr (ae_of_all _ fun y ↦ ?_)
  simp only [norm_mul, norm_star, Circle.norm_coe, one_mul,
    ENNReal.toReal_ofReal (stripSpacing_density_pos α s (L y)).le]

/-- The vector `conj η · (U ∘ L)` of `W(α, s)`. -/
noncomputable def stripVec {α s : ℝ} (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ)) : W(α, s) :=
  (stripVec_memLp η U hU hUi).toLp _

/-- The vector is represented by its profile. -/
theorem stripVec_ae {α s : ℝ} (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ)) :
    (stripVec η U hU hUi : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y) :=
  (lineTwo_ac α s).ae_le (stripVec_memLp η U hU hUi).coeFn_toLp

/-- The squared norm of the vector. -/
theorem stripVec_norm_sq {α s : ℝ} (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ)) :
    ‖stripVec η U hU hUi‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖U τ‖ ^ 2 * d(α, s) τ :=
  stripSpacing_norm_sq _ (fun y ↦ star (η y : ℂ)) (fun y ↦ by simp) U hU (stripVec_ae η U hU hUi)

/-- The inner product with the vector is an unweighted integral, which converges. -/
theorem stripVec_inner {α s : ℝ} (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ)) (v : W(α, s)) :
    Integrable (fun g ↦ v g * ((η g : ℂ) * (star (U (L g)) * ((d(α, s) (L g) : ℝ) : ℂ)))) μ𝔽 ∧
    ⟪stripVec η U hU hUi, v⟫_ℂ =
      ∫ g, v g * ((η g : ℂ) * (star (U (L g)) * ((d(α, s) (L g) : ℝ) : ℂ))) ∂μ𝔽 := by
  have hd := lineTwo_measurable_density (F := F) α s
  have hρ : Measurable fun g : C𝔽 ↦ ENNReal.ofReal (if (false : Bool) = true then
      (d(α, s) (L g))⁻¹ else d(α, s) (L g)) := by
    simp only [Bool.false_eq_true, ite_false]; exact hd.ennreal_ofReal
  have hpt : ∀ᵐ g ∂μ𝔽, (ENNReal.ofReal (if (false : Bool) = true then
      (d(α, s) (L g))⁻¹ else d(α, s) (L g))).toReal •
        ⟪(stripVec η U hU hUi : C𝔽 → ℂ) g, (v : C𝔽 → ℂ) g⟫_ℂ =
      v g * ((η g : ℂ) * (star (U (L g)) * ((d(α, s) (L g) : ℝ) : ℂ))) := by
    filter_upwards [stripVec_ae η U hU hUi] with g hg
    simp only [Bool.false_eq_true, ite_false, hg, RCLike.inner_apply,
      Complex.star_def, map_mul, Complex.conj_conj,
      ENNReal.toReal_ofReal (stripSpacing_density_pos α s (L g)).le, Complex.real_smul]
    ring
  have hint := L2.integrable_inner (𝕜 := ℂ) (stripVec η U hU hUi) v
  change Integrable (fun g ↦ ⟪(stripVec η U hU hUi : C𝔽 → ℂ) g, (v : C𝔽 → ℂ) g⟫_ℂ)
    ((μ𝔽).withDensity fun g ↦ ENNReal.ofReal (if (false : Bool) = true then
      (d(α, s) (L g))⁻¹ else d(α, s) (L g))) at hint
  rw [integrable_withDensity_iff_integrable_smul' hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    at hint
  refine ⟨hint.congr hpt, ?_⟩
  rw [L2.inner_def]
  change ∫ g, ⟪(stripVec η U hU hUi : C𝔽 → ℂ) g, (v : C𝔽 → ℂ) g⟫_ℂ ∂((μ𝔽).withDensity fun g ↦
    ENNReal.ofReal (if (false : Bool) = true then (d(α, s) (L g))⁻¹
      else d(α, s) (L g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae hpt

/-- The Riesz vector of the pairing with a character times a profile of the log norm: its inner
product with any vector of `W(α, s)` is the (convergent) unweighted pairing, and its squared norm
is `c ∫ |R|² / d`. -/
theorem stripSpacing_riesz {α s : ℝ} (η : PontryaginDual C𝔽) (R : ℝ → ℂ) (hR : Measurable R)
    (hRi : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * (d(α, s) τ)⁻¹)) :
    ∃ r : W(α, s), ‖r‖ = Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, ‖R τ‖ ^ 2 * (d(α, s) τ)⁻¹) ∧
      ∀ v : W(α, s), Integrable (fun g ↦ v g * ((η g : ℂ) * R (L g))) μ𝔽 ∧
        ⟪r, v⟫_ℂ = ∫ g, v g * ((η g : ℂ) * R (L g)) ∂μ𝔽 := by
  let U : ℝ → ℂ := fun τ ↦ star (R τ) * (((d(α, s) τ)⁻¹ : ℝ) : ℂ)
  have hU : Measurable U := (continuous_star.measurable.comp hR).mul
    (Complex.measurable_ofReal.comp (stripSpacing_density_measurable α s).inv)
  have hpt (τ : ℝ) : ‖U τ‖ ^ 2 * d(α, s) τ = ‖R τ‖ ^ 2 * (d(α, s) τ)⁻¹ := by
    have h0 := stripSpacing_density_pos α s τ
    simp only [U, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
    field_simp
  have hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(α, s) τ) := by
    simp_rw [hpt]; exact hRi
  refine ⟨stripVec η U hU hUi, ?_, fun v ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (stripVec η U hU hUi)), stripVec_norm_sq]
    simp_rw [hpt]
  · obtain ⟨hint, hinner⟩ := stripVec_inner η U hU hUi v
    have hfun : (fun g ↦ v g * ((η g : ℂ) * (star (U (L g)) * ((d(α, s) (L g) : ℝ) : ℂ)))) =
        fun g ↦ v g * ((η g : ℂ) * R (L g)) := by
      funext g
      have h0 : ((d(α, s) (L g) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (stripSpacing_density_pos α s (L g)).ne'
      simp only [U, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      push_cast
      field_simp
    rw [hfun] at hint hinner
    exact ⟨hint, hinner⟩

/-- Cauchy–Schwarz for the pairing of a vector of `W(α, s)` with a character times a profile of
the log norm. -/
theorem stripSpacing_pairing_le {α s : ℝ} (η : PontryaginDual C𝔽) (R : ℝ → ℂ)
    (hR : Measurable R) (hRi : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * (d(α, s) τ)⁻¹)) (v : W(α, s)) :
    Integrable (fun g ↦ v g * ((η g : ℂ) * R (L g))) μ𝔽 ∧
    ‖∫ g, v g * ((η g : ℂ) * R (L g)) ∂μ𝔽‖ ≤
      ‖v‖ * Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, ‖R τ‖ ^ 2 * (d(α, s) τ)⁻¹) := by
  obtain ⟨r, hrn, hr⟩ := stripSpacing_riesz η R hR hRi
  refine ⟨(hr v).1, ?_⟩
  rw [← (hr v).2, ← hrn, mul_comm]
  exact norm_inner_le_norm _ _

/-- The squared modulus of `e^{wτ}` is `e^{2 Re(w) τ}`. -/
theorem stripSpacing_norm_exp_sq (w : ℂ) (τ : ℝ) :
    ‖Complex.exp (w * (τ : ℂ))‖ ^ 2 = Real.exp (2 * w.re * τ) := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- The squared modulus of `τ^n e^{wτ}` is `τ^{2n} e^{2 Re(w) τ}`. -/
theorem stripSpacing_norm_moment_sq (w : ℂ) (n : ℕ) (τ : ℝ) :
    ‖(τ : ℂ) ^ n * Complex.exp (w * (τ : ℂ))‖ ^ 2 = τ ^ (2 * n) * Real.exp (2 * w.re * τ) := by
  rw [norm_mul, mul_pow, stripSpacing_norm_exp_sq, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  calc (|τ| ^ n) ^ 2 = (|τ| ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
    _ = (τ ^ 2) ^ n := by rw [sq_abs]
    _ = τ ^ (2 * n) := (pow_mul _ _ _).symm

/-- The norm twist as a character times an exponential of the log norm. -/
theorem stripSpacing_twist_eq (ψ : PontryaginDual C𝔽) (w : ℂ) (g : C𝔽) :
    ideleClassNormTwist ψ w g = (ψ g : ℂ) * Complex.exp (w * (L g : ℂ)) := by
  have hp : (0 : ℝ) < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change (ψ g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^ w = _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
  congr 2
  exact mul_comm _ _

/-- The jet of order zero at `(b, t)` is the character times `e^{(b + it) L}`. -/
theorem stripSpacing_jet_eq (η : PontryaginDual C𝔽) (b t : ℝ) (g : C𝔽) :
    spectralZeroJet η b t 0 g =
      (η g : ℂ) * Complex.exp ((((b : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (L g : ℂ)) := by
  change ideleClassNormTwist η (((b : ℝ) : ℂ) + (t : ℂ) * Complex.I) g * (L g : ℂ) ^ 0 = _
  rw [pow_zero, mul_one, stripSpacing_twist_eq]

/-- The pairing of a vector of `W(α, s)` with a retained jet is its coordinate. -/
theorem stripSpacing_functional_apply (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a α s) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2)) (y : W(α, s)) :
    Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      ∫ g, y g * spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2 g ∂μ𝔽 := by
  have h1 : Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      spectralSobolevPairing y (spectralSobolevDualEmbedding F a hI hs Λ) :=
    (spectralSobolevPairing_dual hI hs (Λ.comp (globalThetaSobolev F a hI hs).mkQL) y).2
  rw [h1, hΛ, spectralSobolevPairing]
  have hrep : ((spectralStripJet_memLp χ hα hs l).toLp _ : C𝔽 → ℂ) =ᵐ[μ𝔽]
      spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2 :=
    (lineTwo_dual_ac (F := F) α s).ae_le (spectralStripJet_memLp χ hα hs l).coeFn_toLp
  refine integral_congr_ae (hrep.mono fun g hg ↦ ?_)
  dsimp only
  rw [hg]

/-- `logNorm` turns products into sums. -/
theorem stripSpacing_logNorm_mul (x y : C𝔽) : L (x * y) = L x + L y := by
  have hx : (0 : ℝ) < ((ideleClassNorm F x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hy : (0 : ℝ) < ((ideleClassNorm F y).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change Real.log ((ideleClassNorm F (x * y)).val : ℝ) =
    Real.log ((ideleClassNorm F x).val : ℝ) + Real.log ((ideleClassNorm F y).val : ℝ)
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul hx.ne' hy.ne']

/-- The Riesz vector of the pairing with `ψ · e^{wL}`, when `e^{2 Re(w) τ} / d` is integrable. -/
theorem stripSpacing_riesz_exp_of_integrable {α s : ℝ} (ψ : PontryaginDual C𝔽) {w : ℂ}
    (hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * w.re * τ) * (d(α, s) τ)⁻¹)) :
    ∃ r : W(α, s), ‖r‖ = Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ, Real.exp (2 * w.re * τ) * (d(α, s) τ)⁻¹) ∧
      ∀ v : W(α, s), Integrable (fun g ↦ v g * ((ψ g : ℂ) * Complex.exp (w * (L g : ℂ)))) μ𝔽 ∧
        ⟪r, v⟫_ℂ = ∫ g, v g * ((ψ g : ℂ) * Complex.exp (w * (L g : ℂ))) ∂μ𝔽 := by
  have hRi : Integrable (fun τ : ℝ ↦ ‖Complex.exp (w * (τ : ℂ))‖ ^ 2 * (d(α, s) τ)⁻¹) := by
    simp_rw [stripSpacing_norm_exp_sq]
    exact hw
  obtain ⟨r, hrn, hr⟩ := stripSpacing_riesz (F := F) ψ (fun τ : ℝ ↦ Complex.exp (w * (τ : ℂ)))
    (by fun_prop) hRi
  simp_rw [stripSpacing_norm_exp_sq] at hrn
  exact ⟨r, hrn, hr⟩

/-- The Riesz vector of the pairing with `ψ · e^{wL}`, for `|Re w| < α`. -/
theorem stripSpacing_riesz_exp {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (ψ : PontryaginDual C𝔽)
    {w : ℂ} (hw : |w.re| < α) :
    ∃ r : W(α, s), ‖r‖ = Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ, Real.exp (2 * w.re * τ) * (d(α, s) τ)⁻¹) ∧
      ∀ v : W(α, s), Integrable (fun g ↦ v g * ((ψ g : ℂ) * Complex.exp (w * (L g : ℂ)))) μ𝔽 ∧
        ⟪r, v⟫_ℂ = ∫ g, v g * ((ψ g : ℂ) * Complex.exp (w * (L g : ℂ))) ∂μ𝔽 :=
  stripSpacing_riesz_exp_of_integrable ψ (stripSpacing_weight_integrable' hα hs hw)

/-- Convolution by the test multiplies the transform `∫ v ψ e^{wL}` of any vector of `W(α, s)`
by the Mellin transform of the test, when `e^{2 Re(w) τ} / d` is integrable (Fubini). -/
theorem stripSpacing_conv_of_integrable {α s : ℝ} (hI : -α ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) {w : ℂ}
    (hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * w.re * τ) * (d(α, s) τ)⁻¹)) (v : W(α, s)) :
    ∫ y, (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ v) y *
        ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 =
      (∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) *
        ∫ y, v y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 := by
  have : (μ𝔽).Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  let e : C𝔽 → ℂ := fun y ↦ (ψ y : ℂ) * Complex.exp (w * (L y : ℂ))
  have he (y z : C𝔽) : e (y * z) = e y * e z := by
    simp only [e, map_mul, Circle.coe_mul, stripSpacing_logNorm_mul]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  have hec : Continuous e :=
    (continuous_subtype_val.comp ψ.continuous).mul (by
      have := lineTwo_continuous_logNorm (F := F)
      fun_prop)
  have hφc : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hφe : Integrable (fun y ↦ φ.val y * e y) μ𝔽 :=
    (hφc.mul hec).integrable_of_hasCompactSupport
      ((show HasCompactSupport φ.val from φ.property.2).mul_right)
  obtain ⟨r, -, hr⟩ := stripSpacing_riesz_exp_of_integrable (F := F) ψ hw
  have hve : Integrable (fun y ↦ (v : C𝔽 → ℂ) y * e y) μ𝔽 := (hr v).1
  have hA := hardySobolevTestAction_apply (ideleClassTamagawaMeasure F) (continuousIdeleClassNorm F)
    (-α) α s hI hs φ v
  have hconv (x : C𝔽) : lcaConvolution μ𝔽 (fun y ↦ φ.val y * e y) (fun y ↦ (v : C𝔽 → ℂ) y * e y) x =
      lcaConvolution μ𝔽 φ.val v x * e x := by
    unfold lcaConvolution
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h2 : e x = e y * e (y⁻¹ * x) := by rw [← he, mul_inv_cancel_left]
    rw [h2]
    ring
  calc ∫ y, (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ v) y * e y ∂μ𝔽
      = ∫ y, lcaConvolution μ𝔽 (fun y ↦ φ.val y * e y) (fun y ↦ (v : C𝔽 → ℂ) y * e y) y ∂μ𝔽 := by
        refine integral_congr_ae (hA.mono fun y hy ↦ ?_)
        exact (congrArg (· * e y) hy).trans (hconv y).symm
    _ = (∫ y, φ.val y * e y ∂μ𝔽) * ∫ y, (v : C𝔽 → ℂ) y * e y ∂μ𝔽 :=
        integral_lcaConvolution μ𝔽 hφe hve
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [e, stripSpacing_twist_eq]

/-- Convolution by the test multiplies the transform `∫ v ψ e^{wL}` of any vector of `W(α, s)`
by the Mellin transform of the test, for `|Re w| < α`. -/
theorem stripSpacing_conv {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) {w : ℂ} (hw : |w.re| < α)
    (v : W(α, s)) :
    ∫ y, (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ v) y *
        ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 =
      (∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) *
        ∫ y, v y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 :=
  stripSpacing_conv_of_integrable hI hs φ ψ (stripSpacing_weight_integrable' hα hs hw) v

/-- The transform `w ↦ ∫ v ψ e^{wL}` of a vector of `W(α, s)` is complex differentiable on the
open strip `|Re w| < α`. -/
theorem stripSpacing_transform_differentiableAt {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (ψ : PontryaginDual C𝔽) (v : W(α, s)) {w : ℂ} (hw : |w.re| < α) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∫ y, v y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽)
      w := by
  have hfun : (fun w : ℂ ↦ ∫ y, v y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽) =
      fun w : ℂ ↦ ∫ y, (v y * (ψ y : ℂ)) * Complex.exp (w * (L y : ℂ)) ∂μ𝔽 := by
    funext w
    exact integral_congr_ae (ae_of_all _ fun y ↦ (mul_assoc _ _ _).symm)
  rw [hfun]
  refine stripSpacing_differentiableAt_exp_integral (lineTwo_measurable_logNorm (F := F))
    (fun σ hσ n ↦ ?_) (abs_lt.mp hw)
  have hσ' : |σ| < α := abs_lt.mpr hσ
  have hRi : Integrable (fun τ : ℝ ↦
      ‖(τ : ℂ) ^ n * Complex.exp ((σ : ℂ) * (τ : ℂ))‖ ^ 2 * (d(α, s) τ)⁻¹) := by
    simp_rw [stripSpacing_norm_moment_sq, Complex.ofReal_re]
    exact stripSpacing_weight_integrable hα hs hσ' n
  have h := (stripSpacing_pairing_le (F := F) ψ
    (fun τ : ℝ ↦ (τ : ℂ) ^ n * Complex.exp ((σ : ℂ) * (τ : ℂ))) (by fun_prop) hRi v).1
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  ring

end Adelic

section Core

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s
local notation "d(" α ", " s ")" => intervalSobolevDensity (-α) α s

/-- The coordinate of a vector of `W(α, s)` at a jet of order zero is its transform
`∫ v χ_ω e^{wL}` at the point `w = b + iγ` of the jet. -/
theorem stripSpacing_coord (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a α s) (hl0 : l.val.2.2.2 = 0) (y : W(α, s)) :
    f l ((globalThetaSobolev F a hI hs).mkQ y) =
      ∫ g, y g * (((χ l.val.1) g : ℂ) * Complex.exp
        ((((l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 := by
  rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hf l) y]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [hl0, stripSpacing_jet_eq]

/-- The functional of an order-zero jet at a point `b + iγ` with `e^{2bτ} / d` integrable,
pulled back to `W(α, s)`, has norm at least `(c ∫ e^{2bτ} / d)^{1/2}`, the norm of its Riesz
vector. -/
theorem stripSpacing_jet_norm_ge_of_integrable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α)
    (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a α s) (hl0 : l.val.2.2.2 = 0)
    (hlb : Integrable (fun τ : ℝ ↦ Real.exp (2 * l.val.2.1 * τ) * (d(α, s) τ)⁻¹)) :
    Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, Real.exp (2 * l.val.2.1 * τ) * (d(α, s) τ)⁻¹) ≤
      ‖(f l).comp (globalThetaSobolev F a hI hs).mkQL‖ := by
  have hzre : ((((l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I) : ℂ).re = l.val.2.1 := by
    simp
  obtain ⟨r, hrn, hr⟩ := stripSpacing_riesz_exp_of_integrable (F := F) (χ l.val.1)
    (w := ((l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I) (by rw [hzre]; exact hlb)
  rw [hzre] at hrn
  rw [← hrn]
  have hval : (f l).comp (globalThetaSobolev F a hI hs).mkQL r = (‖r‖ : ℂ) ^ 2 := by
    change f l ((globalThetaSobolev F a hI hs).mkQ r) = _
    rw [stripSpacing_coord a hα hI hs χ f hf l hl0 r, ← (hr r).2, inner_self_eq_norm_sq_to_K]
    rfl
  have h := ((f l).comp (globalThetaSobolev F a hI hs).mkQL).le_opNorm r
  rw [hval, norm_pow, Complex.norm_real, norm_norm] at h
  rcases (norm_nonneg r).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

/-- The functional of an order-zero jet at a point `b + iγ` with `|b| < α`, pulled back to
`W(α, s)`, has norm at least `(c ∫ e^{2bτ} / d)^{1/2}`, the norm of its Riesz vector. -/
theorem stripSpacing_jet_norm_ge (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a α s) (hl0 : l.val.2.2.2 = 0) (hlb : |l.val.2.1| < α) :
    Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, Real.exp (2 * l.val.2.1 * τ) * (d(α, s) τ)⁻¹) ≤
      ‖(f l).comp (globalThetaSobolev F a hI hs).mkQL‖ :=
  stripSpacing_jet_norm_ge_of_integrable a hα hI hs χ f hf l hl0
    (stripSpacing_weight_integrable' hα hs hlb)

/-- The transform of the output: `(M(w) - M(z₀)) ∫ u ψ e^{wL}` is the transform of
`A(φ) u - M(z₀) u`, so it is at most the norm of that output times the norm of a Riesz vector. -/
theorem stripSpacing_output_le {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) (z₀ : ℂ) {w : ℂ} (hw : |w.re| < α)
    (u : W(α, s)) :
    ‖((∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) -
          ∫ g, φ.val g * ideleClassNormTwist ψ z₀ g ∂μ𝔽) *
        ∫ y, u y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽‖ ≤
      ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ u -
          (∫ g, φ.val g * ideleClassNormTwist ψ z₀ g ∂μ𝔽) • u‖ *
        Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, Real.exp (2 * w.re * τ) * (d(α, s) τ)⁻¹) := by
  obtain ⟨r, hrn, hr⟩ := stripSpacing_riesz_exp (F := F) hα hs ψ hw
  obtain ⟨Au, hAu⟩ : ∃ Au : W(α, s),
      Au = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ u := ⟨_, rfl⟩
  have hconv : ∫ y, Au y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 =
      (∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) *
        ∫ y, u y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 := by
    rw [hAu]; exact stripSpacing_conv hα hI hs φ ψ hw u
  have hY : ⟪r, Au - (∫ g, φ.val g * ideleClassNormTwist ψ z₀ g ∂μ𝔽) • u⟫_ℂ =
      ((∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) -
          ∫ g, φ.val g * ideleClassNormTwist ψ z₀ g ∂μ𝔽) *
        ∫ y, u y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 := by
    rw [inner_sub_right, inner_smul_right, (hr Au).2, (hr u).2, hconv]
    ring
  rw [← hY, ← hrn, ← hAu, mul_comm]
  exact norm_inner_le_norm _ _

/-- The energies `∫ e^{2στ} / d` are bounded above on `|σ| ≤ α - δ`. -/
theorem stripSpacing_energy_le {α s δ σ : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hδ : 0 < δ)
    (hσ : |σ| ≤ α - δ) :
    ∫ τ, Real.exp (2 * σ * τ) * (d(α, s) τ)⁻¹ ≤ ∫ τ, Real.exp (-(2 * δ) * |τ|) :=
  integral_mono (stripSpacing_weight_integrable' hα hs (by linarith))
    (stripSpacing_integrable_exp_neg_abs hδ) (fun τ ↦ stripSpacing_weight_le' hα hs hσ τ)

/-- The energies `∫ e^{2bτ} / d` are bounded below on `|b| < α`, for `α > 0`. -/
theorem stripSpacing_energy_ge {α s b : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hb : |b| < α) :
    ∫ τ, Real.exp (-(2 * α) * |τ|) * (d(α, s) τ)⁻¹ ≤ ∫ τ, Real.exp (2 * b * τ) * (d(α, s) τ)⁻¹ :=
  integral_mono (stripSpacing_lower_energy hα hs).1 (stripSpacing_weight_integrable' hα.le hs hb)
    (fun τ ↦ stripSpacing_weight_ge hb.le τ)

/-- The analytic step. Let `u ∈ W(α, s)` have transform `F(w) = ∫ u ψ e^{wL}` with `F(z) = 1`
and `F(z') = 0`, where `|Re z| ≤ α/4` and `0 < |z' - z| ≤ α/8`, and let
`(c I₋)^{1/2} ‖A(φ) u - M(z) u‖ ≤ B`, where `I₋ = ∫ e^{-2α|τ|} / d`. Then
`|M'(z)| ≤ 8 B (I₊ / I₋)^{1/2} |z' - z| / α²`, with `I₊ = ∫ e^{-α|τ|/2}`. The function
`G = (M - M(z)) F` is holomorphic on the disc of radius `α/2` about `z`, bounded there by
`B (I₊ / I₋)^{1/2}` (`stripSpacing_output_le`), vanishes at `z` and `z'`, and has `G'(z) = M'(z)`;
the Schwarz lemma does the rest (`stripSpacing_deriv_le_of_two_zeros`). -/
theorem stripSpacing_spacing_of_values {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hpos : 0 < α) (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) (u : W(α, s))
    {z z' : ℂ} {B : ℝ} (hzre : |z.re| ≤ α / 4) (hclose : ‖z' - z‖ ≤ α / 8) (hne : z' ≠ z)
    (hF1 : ∫ y, u y * ((ψ y : ℂ) * Complex.exp (z * (L y : ℂ))) ∂μ𝔽 = 1)
    (hF0 : ∫ y, u y * ((ψ y : ℂ) * Complex.exp (z' * (L y : ℂ))) ∂μ𝔽 = 0)
    (hrow : Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ, Real.exp (-(2 * α) * |τ|) * (d(α, s) τ)⁻¹) *
      ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ u -
          (∫ g, φ.val g * ideleClassNormTwist ψ z g ∂μ𝔽) • u‖ ≤ B) :
    ‖deriv (fun w : ℂ ↦ ∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) z‖ ≤
      B * Real.sqrt ((∫ τ, Real.exp (-(2 * (α / 4)) * |τ|)) /
          ∫ τ, Real.exp (-(2 * α) * |τ|) * (d(α, s) τ)⁻¹) / (2 * (α / 4) ^ 2) *
        ‖z' - z‖ := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  obtain ⟨y, hy⟩ : ∃ y : W(α, s),
      y = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ u -
        (∫ g, φ.val g * ideleClassNormTwist ψ z g ∂μ𝔽) • u := ⟨_, rfl⟩
  rw [← hy] at hrow
  obtain ⟨Imin, hImin⟩ : ∃ I : ℝ, I = ∫ τ, Real.exp (-(2 * α) * |τ|) * (d(α, s) τ)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨Imax, hImax⟩ : ∃ I : ℝ, I = ∫ τ, Real.exp (-(2 * (α / 4)) * |τ|) := ⟨_, rfl⟩
  rw [← hImin] at hrow ⊢
  rw [← hImax]
  have hImin_pos : 0 < Imin := hImin ▸ (stripSpacing_lower_energy hpos hs).2
  have hImax_nn : 0 ≤ Imax := hImax ▸ integral_nonneg fun τ ↦ (Real.exp_pos _).le
  obtain ⟨M, hM⟩ : ∃ M : ℂ → ℂ, M = fun w ↦ ∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽 :=
    ⟨_, rfl⟩
  obtain ⟨Fu, hFu⟩ : ∃ Fu : ℂ → ℂ,
      Fu = fun w ↦ ∫ y, u y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 := ⟨_, rfl⟩
  rw [← hM]
  have hF1' : Fu z = 1 := by rw [hFu]; exact hF1
  have hF0' : Fu z' = 0 := by rw [hFu]; exact hF0
  have hball : ∀ w ∈ Metric.ball z (2 * (α / 4)), |w.re| ≤ α - α / 4 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    rw [Complex.sub_re] at h1
    have h2 := abs_sub_abs_le_abs_sub w.re z.re
    linarith
  have hMd : Differentiable ℂ M := hM ▸ (spectralStripTest_mellin_iteratedDeriv ψ φ).1
  have hFd : ∀ w : ℂ, |w.re| < α → DifferentiableAt ℂ Fu w := fun w hw ↦
    hFu ▸ stripSpacing_transform_differentiableAt hα hs ψ u hw
  have hGd : DifferentiableOn ℂ (fun w ↦ (M w - M z) * Fu w) (Metric.ball z (2 * (α / 4))) :=
    fun w hw ↦ (((hMd w).sub_const (M z)).mul
      (hFd w (by linarith [hball w hw]))).differentiableWithinAt
  have hsq : Real.sqrt ((lineTwoScalar F : ℝ) * Imax) =
      Real.sqrt (Imax / Imin) * Real.sqrt ((lineTwoScalar F : ℝ) * Imin) := by
    rw [← Real.sqrt_mul (div_nonneg hImax_nn hImin_pos.le)]
    congr 1
    field_simp
  have hS : ∀ w ∈ Metric.ball z (2 * (α / 4)),
      ‖(M w - M z) * Fu w‖ ≤ B * Real.sqrt (Imax / Imin) := by
    intro w hw
    have hw' := hball w hw
    have h1 := stripSpacing_output_le hα hI hs φ ψ z (by linarith : |w.re| < α) u
    rw [← hy] at h1
    have hGw : (M w - M z) * Fu w = ((∫ g, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽) -
          ∫ g, φ.val g * ideleClassNormTwist ψ z g ∂μ𝔽) *
        ∫ y, u y * ((ψ y : ℂ) * Complex.exp (w * (L y : ℂ))) ∂μ𝔽 := by rw [hM, hFu]
    rw [hGw]
    have h2 : Real.sqrt ((lineTwoScalar F : ℝ) *
          ∫ τ, Real.exp (2 * w.re * τ) * (d(α, s) τ)⁻¹) ≤
        Real.sqrt ((lineTwoScalar F : ℝ) * Imax) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (hImax ▸ stripSpacing_energy_le hα hs (by linarith : 0 < α / 4) hw') hc.le)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg y)).trans ?_)
    rw [hsq]
    calc ‖y‖ * (Real.sqrt (Imax / Imin) * Real.sqrt ((lineTwoScalar F : ℝ) * Imin))
        = Real.sqrt (Imax / Imin) * (Real.sqrt ((lineTwoScalar F : ℝ) * Imin) * ‖y‖) := by ring
      _ ≤ Real.sqrt (Imax / Imin) * B := mul_le_mul_of_nonneg_left hrow (Real.sqrt_nonneg _)
      _ = B * Real.sqrt (Imax / Imin) := mul_comm _ _
  have hderiv : deriv (fun w ↦ (M w - M z) * Fu w) z = deriv M z := by
    have h : HasDerivAt (fun w ↦ (M w - M z) * Fu w)
        (deriv M z * Fu z + (M z - M z) * deriv Fu z) z :=
      ((hMd z).hasDerivAt.sub_const (M z)).mul (hFd z (by linarith)).hasDerivAt
    rw [h.deriv, hF1', sub_self, zero_mul, add_zero, mul_one]
  have key := stripSpacing_deriv_le_of_two_zeros (by linarith : 0 < α / 4) hGd hS
    (by simp only [sub_self, zero_mul]) (by simp only [hF0', mul_zero])
    (by linarith : ‖z' - z‖ < α / 4) hne
  rw [hderiv] at key
  exact key

/-- The completed `L`-function of a unitary character has finite order at every point (a copy of
the private `lineTwo_order_ne_top` of `Sec4b_LineTwo`, itself a copy of a private lemma of
`Sec3_BasepointChoice`). -/
private theorem stripSpacing_order_ne_top (ψ : PontryaginDual C𝔽) (z : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) z ≠ ⊤ := by
  obtain ⟨hΛ, hval⟩ := continuedCompletedHeckeL_spec ψ
  have h2 : meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) (2 : ℂ) ≠ ⊤ := fun htop ↦ by
    have hbad := completedHeckeL_continuation_zeros ψ _ hΛ hval (by norm_num : 0 < (2 : ℂ).re)
      (by rw [htop]; exact WithTop.coe_lt_top 0)
    norm_num at hbad
  exact hΛ.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ _) (mem_univ z) h2

/-- At an interior point of the strip, every zero of the completed `L`-function keeps its jet of
order zero. -/
theorem stripSpacing_zero_lt_multiplicity (ψ : PontryaginDual C𝔽) {α s b : ℝ}
    (hb : b ∈ Ioo (-α) α) {w : ℂ}
    (hw : 0 < meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) w) :
    0 < spectralStripMultiplicity α s b
      (meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) w).untop₀.toNat := by
  rw [spectralStripMultiplicity_interior hb]
  have hne := stripSpacing_order_ne_top ψ w
  revert hw hne
  cases meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) w with
  | top => intro _ h; exact absurd rfl h
  | coe n =>
    intro h _
    rw [WithTop.untop₀_coe]
    have : 0 < n := by exact_mod_cast h
    omega

/-- The core of the spacing bound at positive width. Let `j` and `j'` be jets of order zero of
one angular type `ω`, at points `z = b + iγ` and `z' ≠ z` with `|b| ≤ α/4` and `|z' - z| ≤ α/8`.
If the row of `j` in the geometric kernel is bounded by `B`, that is
`‖f_j ∘ q‖ · ‖A(φ) S_a x_j - M(z) S_a x_j‖ ≤ B`, then `|M'(z)| ≤ C |z' - z|`, where
`M(w) = ∫ φ · twist(χ ω)(w)` and `C = 8 B (I₊ / I₋)^{1/2} / α²`, with `I₊ = ∫ e^{-α|τ|/2}` and
`I₋ = ∫ e^{-2α|τ|} / d`. So `C` depends on `α`, `s` and `B` only. -/
theorem stripSpacing_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hpos : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (B : ℝ) :
    ∃ C : ℝ, ∀ j j' : SpectralStripJetIndex χ a α s, j'.val.1 = j.val.1 →
      j.val.2.2.2 = 0 → j'.val.2.2.2 = 0 →
      (((j'.val.2.1 : ℝ) : ℂ) + (j'.val.2.2.1 : ℂ) * Complex.I) ≠
        (((j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I) →
      |j.val.2.1| ≤ α / 4 →
      ‖(((j'.val.2.1 : ℝ) : ℂ) + (j'.val.2.2.1 : ℂ) * Complex.I) -
        (((j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I)‖ ≤ α / 8 →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          (∫ g, φ.val g * ideleClassNormTwist (χ j.val.1)
            (((j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I) g ∂μ𝔽) •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ‖deriv (fun w : ℂ ↦ ∫ g, φ.val g * ideleClassNormTwist (χ j.val.1) w g ∂μ𝔽)
          (((j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I)‖ ≤
        C * ‖(((j'.val.2.1 : ℝ) : ℂ) + (j'.val.2.2.1 : ℂ) * Complex.I) -
          (((j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I)‖ := by
  refine ⟨B * Real.sqrt ((∫ τ, Real.exp (-(2 * (α / 4)) * |τ|)) /
      ∫ τ, Real.exp (-(2 * α) * |τ|) * (d(α, s) τ)⁻¹) / (2 * (α / 4) ^ 2),
    fun j j' hsame hj0 hj'0 hne hb4 hclose hrow ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : W(α, s),
      u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hrow
  have hsec : (globalThetaSobolev F a hI hs).mkQ u = x j := by
    rw [hu]
    exact ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal_symm_eq_mk _
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).property).symm.trans
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal.symm_apply_apply (x j))
  have hF1 := stripSpacing_coord a hα hI hs χ f hb.2 j hj0 u
  rw [hsec, hb.1.1 j] at hF1
  have hjj' : j ≠ j' := fun h ↦ hne (by rw [h])
  have hF0 := stripSpacing_coord a hα hI hs χ f hb.2 j' hj'0 u
  rw [hsec, hb.1.2.1 j j' hjj', hsame] at hF0
  have hb' : |j.val.2.1| < α := by linarith
  have hlow : Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ, Real.exp (-(2 * α) * |τ|) * (d(α, s) τ)⁻¹) ≤
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (stripSpacing_energy_ge hpos hs hb')
      lineTwoScalar_pos.le)).trans (stripSpacing_jet_norm_ge a hα hI hs χ f hb.2 j hj0 hb')
  have hzre : |((((j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I) : ℂ).re| ≤ α / 4 := by
    simpa using hb4
  exact stripSpacing_spacing_of_values hα hI hs hpos φ (χ j.val.1) u hzre hclose hne hF1.symm
    hF0.symm ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow)

end Core


section Line

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s
local notation "d(" α ", " s ")" => intervalSobolevDensity (-α) α s

/-- At width zero the density is `(1 + x²)^{s/2}`. -/
theorem stripSpacing_line_density (s x : ℝ) :
    intervalSobolevDensity (-0) 0 s x = (1 + x ^ 2) ^ (s / 2) := by
  rw [stripSpacing_density_eq le_rfl]
  simp

/-- At width zero and order four the density is `(1 + x²)²`. -/
theorem stripSpacing_line_density_four (x : ℝ) :
    intervalSobolevDensity (-0) 0 4 x = (1 + x ^ 2) ^ 2 := by
  rw [intervalSobolevDensity]
  norm_num

/-- At width zero `1 / d` is integrable for `s > 1`. -/
theorem stripSpacing_line_integrable {s : ℝ} (hs : 1 < s) :
    Integrable (fun τ : ℝ ↦ (d(0, s) τ)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := s)
    (by simpa using hs)
  refine h.congr (ae_of_all _ fun τ ↦ ?_)
  simp only [stripSpacing_line_density, Real.norm_eq_abs, sq_abs]
  rw [neg_div, Real.rpow_neg (by positivity)]

/-- At width zero `τ² / d` is integrable for `s > 3`. -/
theorem stripSpacing_line_integrable_sq {s : ℝ} (hs : 3 < s) :
    Integrable (fun τ : ℝ ↦ τ ^ 2 * (d(0, s) τ)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := s - 2)
    (by simp; linarith)
  refine h.mono' ((measurable_id.pow_const 2).mul
    (stripSpacing_density_measurable 0 s).inv).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
  have hp : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hq : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
  rw [stripSpacing_line_density, Real.norm_of_nonneg (mul_nonneg (sq_nonneg τ) hq),
    Real.norm_eq_abs, sq_abs, show -(s - 2) / 2 = 1 + -(s / 2) by ring, Real.rpow_add hp,
    Real.rpow_one, Real.rpow_neg hp.le]
  exact mul_le_mul_of_nonneg_right (by linarith) hq

/-- The modulus of `e^{(tI) x}` is one. -/
theorem stripSpacing_norm_exp_line (t x : ℝ) :
    ‖Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- On the line `|e^{itx} - 1| ≤ min(2, |t x|)`. -/
theorem stripSpacing_norm_exp_line_sub_one (t x : ℝ) :
    ‖Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)) - 1‖ ≤ 2 ∧
      ‖Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)) - 1‖ ≤ |t * x| := by
  refine ⟨(norm_sub_le _ _).trans (by rw [stripSpacing_norm_exp_line, norm_one]; norm_num), ?_⟩
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * x)
  rw [Real.norm_eq_abs] at h
  rwa [show ((t : ℂ) * Complex.I) * (x : ℂ) = Complex.I * ((t * x : ℝ) : ℂ) by push_cast; ring]

/-- On the line the transform `t ↦ ∫ v ψ e^{itL}` of a vector of `W(0, s)`, `s > 3`, is
differentiable, with derivative `∫ v ψ (iL) e^{itL}`, which converges. -/
theorem stripSpacing_line_hasDerivAt {s : ℝ} (hs : 3 < s) (ψ : PontryaginDual C𝔽)
    (v : W(0, s)) (ξ : ℝ) :
    Integrable (fun y ↦ v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
        Complex.exp (((ξ : ℂ) * Complex.I) * (L y : ℂ))))) μ𝔽 ∧
    HasDerivAt (fun t : ℝ ↦ ∫ y, v y * ((ψ y : ℂ) *
        Complex.exp (((t : ℂ) * Complex.I) * (L y : ℂ))) ∂μ𝔽)
      (∫ y, v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
        Complex.exp (((ξ : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽) ξ := by
  have hint0 (t : ℝ) : Integrable (fun y ↦ v y * ((ψ y : ℂ) *
      Complex.exp (((t : ℂ) * Complex.I) * (L y : ℂ)))) μ𝔽 := by
    have hRi : Integrable (fun τ : ℝ ↦
        ‖Complex.exp (((t : ℂ) * Complex.I) * (τ : ℂ))‖ ^ 2 * (d(0, s) τ)⁻¹) := by
      simp_rw [stripSpacing_norm_exp_line, one_pow, one_mul]
      exact stripSpacing_line_integrable (by linarith)
    exact (stripSpacing_pairing_le (F := F) ψ
      (fun τ : ℝ ↦ Complex.exp (((t : ℂ) * Complex.I) * (τ : ℂ))) (by fun_prop) hRi v).1
  have hint1 : Integrable (fun y ↦ v y * ((ψ y : ℂ) * (L y : ℂ))) μ𝔽 := by
    have hRi : Integrable (fun τ : ℝ ↦ ‖(τ : ℂ)‖ ^ 2 * (d(0, s) τ)⁻¹) := by
      simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact stripSpacing_line_integrable_sq hs
    exact (stripSpacing_pairing_le (F := F) ψ (fun τ : ℝ ↦ (τ : ℂ)) (by fun_prop) hRi v).1
  have hint2 : Integrable (fun y ↦ v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
      Complex.exp (((ξ : ℂ) * Complex.I) * (L y : ℂ))))) μ𝔽 := by
    refine hint1.norm.mono' ?_ (ae_of_all _ fun y ↦ le_of_eq ?_)
    · have hRi : Integrable (fun τ : ℝ ↦ ‖(Complex.I * (τ : ℂ)) *
          Complex.exp (((ξ : ℂ) * Complex.I) * (τ : ℂ))‖ ^ 2 * (d(0, s) τ)⁻¹) := by
        simp_rw [norm_mul, Complex.norm_I, stripSpacing_norm_exp_line, one_mul, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact stripSpacing_line_integrable_sq hs
      exact (stripSpacing_pairing_le (F := F) ψ (fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) *
          Complex.exp (((ξ : ℂ) * Complex.I) * (τ : ℂ))) (by fun_prop) hRi v).1.aestronglyMeasurable
    · simp only [norm_mul, Circle.norm_coe, Complex.norm_I, stripSpacing_norm_exp_line, one_mul,
        mul_one]
  refine ⟨hint2, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := ξ)
    (F' := fun t y ↦ v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
      Complex.exp (((t : ℂ) * Complex.I) * (L y : ℂ))))) univ_mem
    (Eventually.of_forall fun t ↦ (hint0 t).aestronglyMeasurable) (hint0 ξ)
    hint2.aestronglyMeasurable (ae_of_all _ fun y t _ ↦ le_of_eq ?_) hint1.norm
    (ae_of_all _ fun y t _ ↦ ?_)).2⟩
  · simp only [norm_mul, Circle.norm_coe, Complex.norm_I, stripSpacing_norm_exp_line, one_mul,
      mul_one]
  · have h1 : HasDerivAt (fun w : ℂ ↦ w * Complex.I * (L y : ℂ)) (1 * Complex.I * (L y : ℂ))
        (t : ℂ) := ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).mul_const (L y : ℂ)
    have h2 := (h1.cexp.const_mul (v y * (ψ y : ℂ))).comp_ofReal (z := t)
    refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun t' ↦ ?_)
    · ring
    · dsimp only
      ring

/-- On the line, the difference of two values of the derivative of the transform of `v` is
at most `‖v‖ (c ∫ τ² |e^{i(ξ - ξ')τ} - 1|² / d)^{1/2}`. -/
theorem stripSpacing_line_deriv_sub_le {s : ℝ} (hs : 3 < s) (ψ : PontryaginDual C𝔽)
    (v : W(0, s)) (ξ ξ' : ℝ) :
    ‖(∫ y, v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
        Complex.exp (((ξ : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽) -
      ∫ y, v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
        Complex.exp (((ξ' : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽‖ ≤
      ‖v‖ * Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, τ ^ 2 *
        ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(0, s) τ)⁻¹) := by
  let R : ℝ → ℂ := fun τ ↦ (Complex.I * (τ : ℂ)) *
    (Complex.exp (((ξ : ℂ) * Complex.I) * (τ : ℂ)) - Complex.exp (((ξ' : ℂ) * Complex.I) * (τ : ℂ)))
  have hR (τ : ℝ) : ‖R τ‖ ^ 2 =
      τ ^ 2 * ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 := by
    have he : Complex.exp (((ξ : ℂ) * Complex.I) * (τ : ℂ)) -
        Complex.exp (((ξ' : ℂ) * Complex.I) * (τ : ℂ)) =
        Complex.exp (((ξ' : ℂ) * Complex.I) * (τ : ℂ)) *
          (Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [R, he, norm_mul, Complex.norm_I, stripSpacing_norm_exp_line, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hRi : Integrable (fun τ : ℝ ↦ ‖R τ‖ ^ 2 * (d(0, s) τ)⁻¹) := by
    refine ((stripSpacing_line_integrable_sq hs).const_mul 4).mono' ?_ (ae_of_all _ fun τ ↦ ?_)
    · exact ((by fun_prop : Measurable R).norm.pow_const 2 |>.mul
        (stripSpacing_density_measurable 0 s).inv).aestronglyMeasurable
    · have hq : (0 : ℝ) ≤ (d(0, s) τ)⁻¹ := inv_nonneg.mpr (stripSpacing_density_pos 0 s τ).le
      have h2 := (stripSpacing_norm_exp_line_sub_one (ξ - ξ') τ).1
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq), hR]
      have h4 : ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1)]
      calc τ ^ 2 * ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
            (d(0, s) τ)⁻¹ ≤ τ ^ 2 * 4 * (d(0, s) τ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (sq_nonneg τ)) hq
        _ = 4 * (τ ^ 2 * (d(0, s) τ)⁻¹) := by ring
  have hle := (stripSpacing_pairing_le (F := F) ψ R (by fun_prop) hRi v).2
  simp_rw [hR] at hle
  refine le_of_eq_of_le ?_ hle
  rw [← integral_sub (stripSpacing_line_hasDerivAt hs ψ v ξ).1
    (stripSpacing_line_hasDerivAt hs ψ v ξ').1]
  congr 2
  funext y
  simp only [R]
  ring

/-- Rolle's theorem for the real and imaginary parts. Let `H` vanish at `a < b` and have a
derivative `H'` with `|H'(x) - H'(y)| ≤ A |x - y|^β`. Then `|H'(γ)| ≤ 2 A (b - a)^β` at either
endpoint `γ`. -/
theorem stripSpacing_rolle {H H' : ℝ → ℂ} (hH : ∀ x, HasDerivAt H (H' x) x) {a b γ A β : ℝ}
    (hab : a < b) (ha : H a = 0) (hb : H b = 0) (hγ : γ = a ∨ γ = b) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hhol : ∀ x y, ‖H' x - H' y‖ ≤ A * |x - y| ^ β) :
    ‖H' γ‖ ≤ 2 * A * (b - a) ^ β := by
  have hc : ContinuousOn H (Icc a b) := fun x _ ↦ (hH x).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, h₁⟩ := exists_hasDerivAt_eq_zero (f := fun x ↦ (H x).re)
    (f' := fun x ↦ (H' x).re) hab (Complex.continuous_re.comp_continuousOn hc)
    (by simp only [ha, hb]) fun x _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hH x)
  obtain ⟨ξ₂, hξ₂, h₂⟩ := exists_hasDerivAt_eq_zero (f := fun x ↦ (H x).im)
    (f' := fun x ↦ (H' x).im) hab (Complex.continuous_im.comp_continuousOn hc)
    (by simp only [ha, hb]) fun x _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hH x)
  have hdist (ξ : ℝ) (hξ : ξ ∈ Ioo a b) : |γ - ξ| ^ β ≤ (b - a) ^ β := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ
    rcases hγ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [hξ.1, hξ.2]
  have hre : |(H' γ).re| ≤ A * (b - a) ^ β := by
    have h := (Complex.abs_re_le_norm (H' γ - H' ξ₁)).trans (hhol γ ξ₁)
    rw [Complex.sub_re, h₁, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdist ξ₁ hξ₁) hA)
  have him : |(H' γ).im| ≤ A * (b - a) ^ β := by
    have h := (Complex.abs_im_le_norm (H' γ - H' ξ₂)).trans (hhol γ ξ₂)
    rw [Complex.sub_im, h₂, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdist ξ₂ hξ₂) hA)
  calc ‖H' γ‖ ≤ |(H' γ).re| + |(H' γ).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ A * (b - a) ^ β + A * (b - a) ^ β := add_le_add hre him
    _ = 2 * A * (b - a) ^ β := by ring

/-- The Hölder integral at order four: `∫ τ² |e^{iδτ} - 1|² / (1 + τ²)² ≤ 5π |δ|`. -/
theorem stripSpacing_line_four_holder (δ : ℝ) :
    ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(0, 4) τ)⁻¹ ≤
      5 * Real.pi * |δ| := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  have hpt (τ : ℝ) : τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
      (d(0, 4) τ)⁻¹ ≤ 5 * δ ^ 2 * (1 + (δ * τ) ^ 2)⁻¹ := by
    obtain ⟨h2, h1⟩ := stripSpacing_norm_exp_line_sub_one δ τ
    set E := ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ with hE
    have hE0 : 0 ≤ E := norm_nonneg _
    have hE4 : E ^ 2 ≤ 4 := by nlinarith
    have hEd : E ^ 2 ≤ δ ^ 2 * τ ^ 2 := by
      have := pow_le_pow_left₀ hE0 h1 2
      rwa [sq_abs, mul_pow] at this
    rw [stripSpacing_line_density_four, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hτ : 0 ≤ τ ^ 2 := sq_nonneg τ
    nlinarith [mul_le_mul_of_nonneg_left hEd hτ, mul_le_mul_of_nonneg_left hE4
      (mul_nonneg hτ (mul_nonneg (sq_nonneg δ) hτ)), sq_nonneg δ, mul_nonneg (sq_nonneg δ) hτ,
      mul_nonneg (sq_nonneg δ) (mul_nonneg hτ hτ)]
  have hint : Integrable (fun τ : ℝ ↦ 5 * δ ^ 2 * (1 + (δ * τ) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq).comp_mul_left' hδ).const_mul _
  calc _ ≤ ∫ τ : ℝ, 5 * δ ^ 2 * (1 + (δ * τ) ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun τ ↦ ?_) hint (ae_of_all _ hpt)
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (inv_nonneg.mpr (stripSpacing_density_pos 0 4 τ).le)
    _ = 5 * δ ^ 2 * (|δ⁻¹| * Real.pi) := by
        rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) δ,
          integral_univ_inv_one_add_sq, smul_eq_mul]
    _ = 5 * Real.pi * |δ| := by
        rw [abs_inv, ← sq_abs δ]
        have : 0 < |δ| := abs_pos.mpr hδ
        field_simp

/-- The Hölder integral at order `s`: for `0 ≤ β ≤ 1` with `2β < s - 3` there is `K` with
`∫ τ² |e^{iδτ} - 1|² / (1 + τ²)^{s/2} ≤ K |δ|^{2β}` for every `δ`. -/
theorem stripSpacing_line_holder {s β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβs : 2 * β < s - 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 *
        ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(0, s) τ)⁻¹ ≤
      K * |δ| ^ (2 * β) := by
  have hint : Integrable (fun τ : ℝ ↦ ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(s - 2 - 2 * β) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; linarith)
  refine ⟨(4 : ℝ) ^ (1 - β) * ∫ τ : ℝ, ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(s - 2 - 2 * β) / 2),
    mul_nonneg (by positivity) (integral_nonneg fun τ ↦ by positivity), fun δ ↦ ?_⟩
  have hpt (τ : ℝ) : τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
      (d(0, s) τ)⁻¹ ≤
      (4 : ℝ) ^ (1 - β) * |δ| ^ (2 * β) * ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(s - 2 - 2 * β) / 2) := by
    obtain ⟨h2, h1⟩ := stripSpacing_norm_exp_line_sub_one δ τ
    set E := ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ with hE
    have hE0 : 0 ≤ E := norm_nonneg _
    have hE4 : E ^ 2 ≤ 4 := by nlinarith
    have hEd : E ^ 2 ≤ δ ^ 2 * τ ^ 2 := by
      have := pow_le_pow_left₀ hE0 h1 2
      rwa [sq_abs, mul_pow] at this
    have hp : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hE' : E ^ 2 ≤ (4 : ℝ) ^ (1 - β) * (δ ^ 2 * τ ^ 2) ^ β := by
      have hsplit : E ^ 2 = (E ^ 2) ^ β * (E ^ 2) ^ (1 - β) := by
        rw [← Real.rpow_add' (sq_nonneg E) (by rw [add_sub_cancel]; norm_num), add_sub_cancel,
          Real.rpow_one]
      rw [hsplit, mul_comm]
      exact mul_le_mul (Real.rpow_le_rpow (sq_nonneg E) hE4 (by linarith))
        (Real.rpow_le_rpow (sq_nonneg E) hEd hβ0) (Real.rpow_nonneg (sq_nonneg E) _)
        (by positivity)
    have hdτ : (δ ^ 2 * τ ^ 2) ^ β = |δ| ^ (2 * β) * (τ ^ 2) ^ β := by
      rw [Real.mul_rpow (sq_nonneg δ) (sq_nonneg τ), ← sq_abs δ, ← Real.rpow_natCast |δ| 2,
        ← Real.rpow_mul (abs_nonneg δ)]
      norm_num
    have hτ : τ ^ 2 * (τ ^ 2) ^ β ≤ (1 + τ ^ 2) ^ (1 + β) := by
      rw [Real.rpow_add hp, Real.rpow_one]
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow (sq_nonneg τ) (by linarith) hβ0)
        (Real.rpow_nonneg (sq_nonneg τ) _) hp.le
    have hd : (1 + τ ^ 2) ^ (1 + β) * (d(0, s) τ)⁻¹ =
        ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(s - 2 - 2 * β) / 2) := by
      rw [stripSpacing_line_density, Real.norm_eq_abs, sq_abs, ← Real.rpow_neg hp.le,
        ← Real.rpow_add hp]
      congr 1
      ring
    have hq : 0 ≤ (d(0, s) τ)⁻¹ := inv_nonneg.mpr (stripSpacing_density_pos 0 s τ).le
    calc τ ^ 2 * E ^ 2 * (d(0, s) τ)⁻¹
        ≤ τ ^ 2 * ((4 : ℝ) ^ (1 - β) * (|δ| ^ (2 * β) * (τ ^ 2) ^ β)) * (d(0, s) τ)⁻¹ := by
          rw [← hdτ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE' (sq_nonneg τ)) hq
      _ = (4 : ℝ) ^ (1 - β) * |δ| ^ (2 * β) * ((τ ^ 2 * (τ ^ 2) ^ β) * (d(0, s) τ)⁻¹) := by ring
      _ ≤ (4 : ℝ) ^ (1 - β) * |δ| ^ (2 * β) * ((1 + τ ^ 2) ^ (1 + β) * (d(0, s) τ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ hq) (by positivity)
      _ = _ := by rw [hd]
  calc _ ≤ ∫ τ : ℝ, (4 : ℝ) ^ (1 - β) * |δ| ^ (2 * β) *
          ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(s - 2 - 2 * β) / 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun τ ↦ ?_) (hint.const_mul _)
          (ae_of_all _ hpt)
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (inv_nonneg.mpr (stripSpacing_density_pos 0 s τ).le)
    _ = _ := by rw [integral_const_mul]; ring

/-- `stripSpacing_line_four_holder` for an arbitrary width and order, at `α = 0` and `s = 4`, with
the exponent written as `2 · (1/2)`. -/
theorem stripSpacing_line_four_holder' {α s : ℝ} (hα0 : α = 0) (hs4 : s = 4) (δ : ℝ) :
    ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(α, s) τ)⁻¹ ≤
      5 * Real.pi * |δ| ^ (2 * ((1 : ℝ) / 2)) := by
  subst hα0
  subst hs4
  rw [show 2 * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  exact stripSpacing_line_four_holder δ

/-- `stripSpacing_line_holder` for an arbitrary width, at `α = 0`. -/
theorem stripSpacing_line_holder' {α s β : ℝ} (hα0 : α = 0) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβs : 2 * β < s - 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 *
        ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(α, s) τ)⁻¹ ≤
      K * |δ| ^ (2 * β) := by
  subst hα0
  exact stripSpacing_line_holder hβ0 hβ1 hβs

/-- At an endpoint of the strip, for `s > 1`, every zero of the completed `L`-function keeps its
jet of order zero. -/
theorem stripSpacing_zero_lt_multiplicity_boundary (ψ : PontryaginDual C𝔽) {α s b : ℝ}
    (hα : 0 ≤ α) (hb : b = -α ∨ b = α) (hs : 1 < s) {w : ℂ}
    (hw : 0 < meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) w) :
    0 < spectralStripMultiplicity α s b
      (meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) w).untop₀.toNat := by
  rw [spectralStripMultiplicity_boundary hα hb, spectralBoundaryMultiplicity]
  have hne := stripSpacing_order_ne_top ψ w
  have hc : 0 < Nat.ceil ((s - 1) / 2) := Nat.ceil_pos.mpr (by linarith)
  revert hw hne
  cases meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) w with
  | top => intro _ h; exact absurd rfl h
  | coe n =>
    intro h _
    rw [WithTop.untop₀_coe]
    have : 0 < n := by exact_mod_cast h
    exact lt_min (by omega) hc

/-- The analytic step on the line. Let `u ∈ W(0, s)`, `s > 3`, have transform
`F(t) = ∫ u ψ e^{itL}` with `F(γ) = 1` and `F(γ') = 0` for `γ' ≠ γ`, let
`(c I₀)^{1/2} ‖A(φ) u - m(γ) u‖ ≤ B` with `I₀ = ∫ 1 / d`, and let
`∫ τ² |e^{iδτ} - 1|² / d ≤ K |δ|^{2β}` for every `δ`. Then
`|m'(γ)| ≤ 2 B (K / I₀)^{1/2} |γ' - γ|^β`, where `m(t) = ∫ φ · twist(ψ)(it)`. The transform
`H(t) = (m(t) - m(γ)) F(t)` of `A(φ) u - m(γ) u` vanishes at `γ` and `γ'`, has `H'(γ) = m'(γ)`, and
`H'` is Hölder of order `β` (`stripSpacing_line_deriv_sub_le`); Rolle's theorem for its real and
imaginary parts does the rest (`stripSpacing_rolle`). -/
theorem stripSpacing_line_spacing_of_values {α s : ℝ} (hI : -α ≤ α) (hs : 0 ≤ s) (hα0 : α = 0)
    (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) (u : W(α, s))
    {γ γ' B K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (hne : γ' ≠ γ)
    (hF1 : ∫ y, u y * ((ψ y : ℂ) * Complex.exp (((γ : ℂ) * Complex.I) * (L y : ℂ))) ∂μ𝔽 = 1)
    (hF0 : ∫ y, u y * ((ψ y : ℂ) * Complex.exp (((γ' : ℂ) * Complex.I) * (L y : ℂ))) ∂μ𝔽 = 0)
    (hrow : Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, (d(α, s) τ)⁻¹) *
      ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ u -
          (∫ g, φ.val g * ideleClassNormTwist ψ ((γ : ℂ) * Complex.I) g ∂μ𝔽) • u‖ ≤ B)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
        (d(α, s) τ)⁻¹ ≤ K * |δ| ^ (2 * β)) :
    ‖deriv (fun t : ℝ ↦ ∫ g, φ.val g * ideleClassNormTwist ψ ((t : ℂ) * Complex.I) g ∂μ𝔽) γ‖ ≤
      2 * B * Real.sqrt (K / ∫ τ : ℝ, (d(α, s) τ)⁻¹) * |γ' - γ| ^ β := by
  subst hα0
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  obtain ⟨y, hy⟩ : ∃ y : W(0, s),
      y = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ u -
        (∫ g, φ.val g * ideleClassNormTwist ψ ((γ : ℂ) * Complex.I) g ∂μ𝔽) • u := ⟨_, rfl⟩
  rw [← hy] at hrow
  obtain ⟨I₀, hI₀⟩ : ∃ I : ℝ, I = ∫ τ : ℝ, (d(0, s) τ)⁻¹ := ⟨_, rfl⟩
  rw [← hI₀] at hrow ⊢
  have hI₀pos : 0 < I₀ := by
    rw [hI₀]
    have hint := stripSpacing_line_integrable (s := s) (by linarith)
    have hpos (τ : ℝ) : 0 < (d(0, s) τ)⁻¹ := inv_pos.mpr (stripSpacing_density_pos 0 s τ)
    refine (integral_pos_iff_support_of_nonneg (fun τ ↦ (hpos τ).le) hint).mpr ?_
    have hsupp : Function.support (fun τ : ℝ ↦ (d(0, s) τ)⁻¹) = univ :=
      eq_univ_of_forall fun τ ↦ Function.mem_support.mpr (hpos τ).ne'
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℂ,
      m = fun t : ℝ ↦ ∫ g, φ.val g * ideleClassNormTwist ψ ((t : ℂ) * Complex.I) g ∂μ𝔽 :=
    ⟨_, rfl⟩
  obtain ⟨Fu, hFu⟩ : ∃ Fu : ℝ → ℂ, Fu = fun t : ℝ ↦
      ∫ y, u y * ((ψ y : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L y : ℂ))) ∂μ𝔽 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ, H = fun t : ℝ ↦
      ∫ g, y g * ((ψ g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ H' : ℝ → ℂ, H' = fun t : ℝ ↦
      ∫ g, y g * ((ψ g : ℂ) * ((Complex.I * (L g : ℂ)) *
        Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ)))) ∂μ𝔽 := ⟨_, rfl⟩
  have hmγ : m γ = ∫ g, φ.val g * ideleClassNormTwist ψ ((γ : ℂ) * Complex.I) g ∂μ𝔽 := by
    rw [hm]
  rw [← hm]
  have hHd (t : ℝ) : HasDerivAt H (H' t) t := by
    rw [hH, hH']
    exact (stripSpacing_line_hasDerivAt hs3 ψ y t).2
  have hconv (t : ℝ) : H t = (m t - m γ) * Fu t := by
    have hw : Integrable (fun τ : ℝ ↦
        Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) * (d(0, s) τ)⁻¹) := by
      simpa using stripSpacing_line_integrable (s := s) (by linarith)
    obtain ⟨r, -, hr⟩ := stripSpacing_riesz_exp_of_integrable (F := F) ψ hw
    obtain ⟨Au, hAu⟩ : ∃ Au : W(0, s),
        Au = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ u :=
      ⟨_, rfl⟩
    have hAconv : ∫ g, Au g * ((ψ g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 =
        m t * Fu t := by
      rw [hAu, hm, hFu]
      exact stripSpacing_conv_of_integrable hI hs φ ψ hw u
    have hY : ⟪r, Au - m γ • u⟫_ℂ = (m t - m γ) * Fu t := by
      rw [inner_sub_right, inner_smul_right, (hr Au).2, (hr u).2, hAconv, hFu]
      ring
    rw [hH]
    beta_reduce
    rw [← (hr y).2, hy, ← hAu, ← hmγ, hY]
  have hH0 : H γ = 0 := by rw [hconv, sub_self, zero_mul]
  have hF0' : Fu γ' = 0 := by rw [hFu]; exact hF0
  have hH1 : H γ' = 0 := by rw [hconv, hF0', mul_zero]
  have hmd (t : ℝ) : DifferentiableAt ℝ m t := by
    obtain ⟨hd, -⟩ := spectralStripTest_mellin_iteratedDeriv ψ φ
    rw [hm]
    have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
    exact ((hd ((t : ℂ) * Complex.I)).hasDerivAt.comp (t : ℂ) h2).comp_ofReal.differentiableAt
  have hderiv : H' γ = deriv m γ := by
    have hFd := (stripSpacing_line_hasDerivAt hs3 ψ u γ).2
    rw [← hFu] at hFd
    have h1 : HasDerivAt (fun t ↦ (m t - m γ) * Fu t)
        (deriv m γ * Fu γ + (m γ - m γ) * ∫ y, u y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) *
          Complex.exp (((γ : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽) γ :=
      ((hmd γ).hasDerivAt.sub_const (m γ)).mul hFd
    rw [← funext hconv] at h1
    rw [(hHd γ).unique h1, show Fu γ = 1 by rw [hFu]; exact hF1, sub_self, zero_mul, add_zero,
      mul_one]
  have hhol' (x x' : ℝ) : ‖H' x - H' x'‖ ≤
      (‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K)) * |x - x'| ^ β := by
    have h := stripSpacing_line_deriv_sub_le hs3 ψ y x x'
    have hpow : |x - x'| ^ (2 * β) = (|x - x'| ^ β) ^ 2 := by
      rw [← Real.rpow_natCast (|x - x'| ^ β) 2, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
      ring_nf
    calc ‖H' x - H' x'‖ ≤ ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, τ ^ 2 *
          ‖Complex.exp ((((x - x' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
            (d(0, s) τ)⁻¹) := by rw [hH']; exact h
      _ ≤ ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (K * |x - x'| ^ (2 * β))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_left (hhol (x - x')) hc.le)) (norm_nonneg _)
      _ = (‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K)) * |x - x'| ^ β := by
          rw [hpow, ← mul_assoc, Real.sqrt_mul (mul_nonneg hc.le hK),
            Real.sqrt_sq (Real.rpow_nonneg (abs_nonneg _) _)]
          ring
  have hA : 0 ≤ ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hrolle : ‖H' γ‖ ≤ 2 * (‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K)) * |γ' - γ| ^ β := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := stripSpacing_rolle hHd hlt hH1 hH0 (Or.inr rfl) hA hβ hhol'
      rwa [← abs_of_pos (sub_pos.mpr hlt), abs_sub_comm] at h
    · have h := stripSpacing_rolle hHd hgt hH0 hH1 (Or.inl rfl) hA hβ hhol'
      rwa [← abs_of_pos (sub_pos.mpr hgt)] at h
  have hsq : Real.sqrt ((lineTwoScalar F : ℝ) * K) =
      Real.sqrt (K / I₀) * Real.sqrt ((lineTwoScalar F : ℝ) * I₀) := by
    rw [← Real.sqrt_mul (div_nonneg hK hI₀pos.le)]
    congr 1
    field_simp
  rw [← hderiv]
  refine hrolle.trans ?_
  rw [hsq]
  calc 2 * (‖y‖ * (Real.sqrt (K / I₀) * Real.sqrt ((lineTwoScalar F : ℝ) * I₀))) * |γ' - γ| ^ β
      = 2 * Real.sqrt (K / I₀) * (Real.sqrt ((lineTwoScalar F : ℝ) * I₀) * ‖y‖) *
          |γ' - γ| ^ β := by ring
    _ ≤ 2 * Real.sqrt (K / I₀) * B * |γ' - γ| ^ β := by
        gcongr
    _ = 2 * B * Real.sqrt (K / I₀) * |γ' - γ| ^ β := by ring


/-- The core of the spacing bound on the line. Let `j` and `j'` be jets of order zero of one
angular type, at ordinates `γ' ≠ γ` on the line, at width zero and order `s > 3`. If the row of
`j` in the geometric kernel is bounded by `B`, that is
`‖f_j ∘ q‖ · ‖A(φ) S_a x_j - m(γ) S_a x_j‖ ≤ B`, and the Hölder integral satisfies
`∫ τ² |e^{iδτ} - 1|² / d ≤ K |δ|^{2β}`, then `|m'(γ)| ≤ C |γ' - γ|^β`, where
`m(t) = ∫ φ · twist(χ ω)(it)` and `C = 2 B (K / I₀)^{1/2}` with `I₀ = ∫ 1 / d`. -/
theorem stripSpacing_line_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (B K β : ℝ) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
        (d(α, s) τ)⁻¹ ≤ K * |δ| ^ (2 * β)) :
    ∃ C : ℝ, ∀ j j' : SpectralStripJetIndex χ a α s, j'.val.1 = j.val.1 →
      j.val.2.2.2 = 0 → j'.val.2.2.2 = 0 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          (∫ g, φ.val g * ideleClassNormTwist (χ j.val.1)
            ((j.val.2.2.1 : ℂ) * Complex.I) g ∂μ𝔽) •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ‖deriv (fun t : ℝ ↦ ∫ g, φ.val g * ideleClassNormTwist (χ j.val.1)
          ((t : ℂ) * Complex.I) g ∂μ𝔽) j.val.2.2.1‖ ≤
        C * |j'.val.2.2.1 - j.val.2.2.1| ^ β := by
  refine ⟨2 * B * Real.sqrt (K / ∫ τ : ℝ, (d(α, s) τ)⁻¹),
    fun j j' hsame hj0 hj'0 hne hrow ↦ ?_⟩
  have hb0 (l : SpectralStripJetIndex χ a α s) : l.val.2.1 = 0 := by
    have h := (l.mem_strip_order_pos hα).1
    rw [mem_Icc] at h
    linarith [h.1, h.2]
  obtain ⟨u, hu⟩ : ∃ u : W(α, s),
      u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hrow
  have hsec : (globalThetaSobolev F a hI hs).mkQ u = x j := by
    rw [hu]
    exact ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal_symm_eq_mk _
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).property).symm.trans
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal.symm_apply_apply (x j))
  have hpt (l : SpectralStripJetIndex χ a α s) :
      (((l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I) = (l.val.2.2.1 : ℂ) * Complex.I := by
    rw [hb0 l, Complex.ofReal_zero, zero_add]
  have hF1 := stripSpacing_coord a hα hI hs χ f hb.2 j hj0 u
  rw [hsec, hb.1.1 j, hpt j] at hF1
  have hjj' : j ≠ j' := fun h ↦ hne (by rw [h])
  have hF0 := stripSpacing_coord a hα hI hs χ f hb.2 j' hj'0 u
  rw [hsec, hb.1.2.1 j j' hjj', hsame, hpt j'] at hF0
  have hlow : Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, (d(α, s) τ)⁻¹) ≤
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ := by
    have hint : Integrable (fun τ : ℝ ↦ Real.exp (2 * j.val.2.1 * τ) * (d(α, s) τ)⁻¹) := by
      rw [hb0 j]
      simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
      rw [hα0]
      exact stripSpacing_line_integrable (by linarith)
    have h := stripSpacing_jet_norm_ge_of_integrable a hα hI hs χ f hb.2 j hj0 hint
    rw [hb0 j] at h
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul] at h
    exact h
  exact stripSpacing_line_spacing_of_values hI hs hα0 hs3 φ (χ j.val.1) u hK hβ hne hF1.symm
    hF0.symm ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow) hhol

end Line

end RiemannMasullo
