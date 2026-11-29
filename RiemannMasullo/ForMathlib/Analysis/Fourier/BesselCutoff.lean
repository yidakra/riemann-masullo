module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxSynthPendingDepth 3

/-! # Derivatives of the Bessel kernel off the origin, and cut-off Bessel tails

* `besselKernel_deriv_bounds`: the smoothness of the Bessel kernel
  away from the origin and the exponential decay of its first three derivatives. The derivatives
  are computed by differentiating the subordination integral
  `k_σ x = Γ(σ)⁻¹ ∫ r^{σ-1} e^{-r} √(π/r) e^{-x²/(4r)} dr` under the integral sign: the `l`-th
  space derivative of `e^{-x²/(4r)}` is `P_l(x, 1/r) e^{-x²/(4r)}` for an explicit polynomial
  `P_l`, and `e^{-r} e^{-x²/(4r)} ≤ e^{-r/2} e^{-|x|/2} e^{-x²/(8r)}` with
  `|P_l(x, 1/r)| e^{-x²/(8r)}` bounded for `|x| ≥ c > 0`.
* `lineMidTail_bounds`: the `H²` bound on the cut-off tail of a Bessel dipole and a Bessel pair,
  `‖ψ‖² + 2‖ψ'‖² + ‖ψ''‖² ≤ (|A| Ce |h| + |B| Cs)²`, used by `Sec4b_LineMid` for the spacing
  obstruction of #7406 at width zero and order `2 < s < 3`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace RiemannMasullo

/-! ## Derivatives of the Bessel kernel away from the origin -/

section KernelDerivatives

/-- The polynomial factor of the `l`-th space derivative of the Gaussian `e^{-x²/(4r)}`, written
in `x` and `r⁻¹`, for `l ≤ 3` (and zero beyond). -/
private def heatPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, x, r => -(x * r⁻¹) / 2
  | 2, x, r => x ^ 2 * r⁻¹ ^ 2 / 4 - r⁻¹ / 2
  | 3, x, r => -(x ^ 3 * r⁻¹ ^ 3) / 8 + 3 * x * r⁻¹ ^ 2 / 4
  | _, _, _ => 0

/-- The space derivative of the Gaussian `e^{-x²/(4r)}`. -/
private theorem hasDerivAt_heatGauss (r x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / (4 * r)))
      (Real.exp (-x ^ 2 / (4 * r)) * (-(x * r⁻¹) / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * r)) (-(x * r⁻¹) / 2) x := by
    have := (hasDerivAt_pow 2 x).const_mul (-(4 * r)⁻¹)
    convert this using 1
    · funext y; ring
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact h1.exp

/-- The derivative of `P_l(x, r⁻¹) e^{-x²/(4r)}` is `P_{l+1}(x, r⁻¹) e^{-x²/(4r)}`. -/
private theorem hasDerivAt_heatPoly_mul {l : ℕ} (hl : l < 3) (r x : ℝ) :
    HasDerivAt (fun y ↦ heatPoly l y r * Real.exp (-y ^ 2 / (4 * r)))
      (heatPoly (l + 1) x r * Real.exp (-x ^ 2 / (4 * r))) x := by
  have hE := hasDerivAt_heatGauss r x
  interval_cases l
  · show HasDerivAt (fun y ↦ (1 : ℝ) * Real.exp (-y ^ 2 / (4 * r)))
      (-(x * r⁻¹) / 2 * Real.exp (-x ^ 2 / (4 * r))) x
    refine ((hasDerivAt_const x (1 : ℝ)).fun_mul hE).congr_deriv ?_
    ring
  · show HasDerivAt (fun y ↦ -(y * r⁻¹) / 2 * Real.exp (-y ^ 2 / (4 * r)))
      ((x ^ 2 * r⁻¹ ^ 2 / 4 - r⁻¹ / 2) * Real.exp (-x ^ 2 / (4 * r))) x
    have hP : HasDerivAt (fun y : ℝ ↦ -(y * r⁻¹) / 2) (-(1 * r⁻¹) / 2) x :=
      (((hasDerivAt_id x).mul_const r⁻¹).neg).div_const 2
    refine (hP.fun_mul hE).congr_deriv ?_
    ring
  · show HasDerivAt (fun y ↦ (y ^ 2 * r⁻¹ ^ 2 / 4 - r⁻¹ / 2) * Real.exp (-y ^ 2 / (4 * r)))
      ((-(x ^ 3 * r⁻¹ ^ 3) / 8 + 3 * x * r⁻¹ ^ 2 / 4) * Real.exp (-x ^ 2 / (4 * r))) x
    have hP : HasDerivAt (fun y : ℝ ↦ y ^ 2 * r⁻¹ ^ 2 / 4 - r⁻¹ / 2)
        ((2 * x) * r⁻¹ ^ 2 / 4) x := by
      have := (((hasDerivAt_pow 2 x).mul_const (r⁻¹ ^ 2)).div_const 4).sub_const (r⁻¹ / 2)
      simpa using this
    refine (hP.fun_mul hE).congr_deriv ?_
    ring

/-- The polynomial factor is measurable in the time variable. -/
private theorem measurable_heatPoly (l : ℕ) (x : ℝ) : Measurable (heatPoly l x) := by
  match l with
  | 0 => exact measurable_const
  | 1 => exact (by fun_prop : Measurable fun r : ℝ ↦ -(x * r⁻¹) / 2)
  | 2 => exact (by fun_prop : Measurable fun r : ℝ ↦ x ^ 2 * r⁻¹ ^ 2 / 4 - r⁻¹ / 2)
  | 3 => exact (by fun_prop : Measurable fun r : ℝ ↦ -(x ^ 3 * r⁻¹ ^ 3) / 8 + 3 * x * r⁻¹ ^ 2 / 4)
  | _ + 4 => exact measurable_const

/-- The polynomial factor is continuous in the space variable. -/
private theorem continuous_heatPoly (l : ℕ) (r : ℝ) : Continuous fun x ↦ heatPoly l x r := by
  match l with
  | 0 => exact continuous_const
  | 1 => exact (by fun_prop : Continuous fun x : ℝ ↦ -(x * r⁻¹) / 2)
  | 2 => exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * r⁻¹ ^ 2 / 4 - r⁻¹ / 2)
  | 3 => exact (by fun_prop : Continuous fun x : ℝ ↦ -(x ^ 3 * r⁻¹ ^ 3) / 8 + 3 * x * r⁻¹ ^ 2 / 4)
  | _ + 4 => exact continuous_const

/-- The subordination integrand of the `l`-th derivative of the Bessel kernel. -/
private def besselDerivIntegrand (σ : ℝ) (l : ℕ) (x r : ℝ) : ℝ :=
  r ^ (σ - 1) * Real.exp (-r) * Real.sqrt (Real.pi / r) *
    (heatPoly l x r * Real.exp (-x ^ 2 / (4 * r)))

/-- The `l`-th derivative of the Bessel kernel off the origin, as a subordination integral. -/
private def besselDeriv (σ : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (Real.Gamma σ)⁻¹ * ∫ r in Ioi (0 : ℝ), besselDerivIntegrand σ l x r

/-- The Bessel kernel is the subordination integral of order zero. -/
private theorem besselKernel_eq_besselDeriv_zero {σ : ℝ} (hσ : 1 / 2 < σ) :
    besselKernel σ = besselDeriv σ 0 := by
  funext x
  rw [besselKernel_eq_integral_heatKernel hσ x]
  unfold besselDeriv besselDerivIntegrand heatKernel
  simp only [heatPoly, one_mul, mul_assoc]

/-- The subordination integrand is measurable in time. -/
private theorem measurable_besselDerivIntegrand (σ : ℝ) (l : ℕ) (x : ℝ) :
    Measurable (besselDerivIntegrand σ l x) :=
  (by fun_prop : Measurable fun r : ℝ ↦ r ^ (σ - 1) * Real.exp (-r) * Real.sqrt (Real.pi / r)).mul
    ((measurable_heatPoly l x).mul (by fun_prop))

/-- The subordination integrand is continuous in space. -/
private theorem continuous_besselDerivIntegrand (σ : ℝ) (l : ℕ) (r : ℝ) :
    Continuous fun x ↦ besselDerivIntegrand σ l x r :=
  continuous_const.mul ((continuous_heatPoly l r).mul (by fun_prop))

/-- `r ^ (σ - 1) e^{-b r} √(π / r)` is integrable on `(0, ∞)` for `σ > 1/2` and `b > 0`. -/
private theorem integrableOn_rpow_mul_exp_mul_sqrt_aux {σ : ℝ} (hσ : 1 / 2 < σ) {b : ℝ}
    (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ r ^ (σ - 1) * Real.exp (-(b * r)) * Real.sqrt (Real.pi / r))
      (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul (s := σ - 1 - 1 / 2) (by linarith) hb).const_mul
    (Real.sqrt Real.pi)
  refine IntegrableOn.congr_fun h (fun r hr ↦ ?_) measurableSet_Ioi
  rw [mul_right_comm, rpow_mul_sqrt_pi_div hr]
  ring

/-- The bound for `|P_l(x, r⁻¹)| e^{-x² r⁻¹/8}`, `l ≤ 3`, `|x| ≥ c`. -/
private def heatPolyBound (c : ℝ) : ℝ := 1 + 4 / c + 36 / c ^ 2 + 480 / c ^ 3

/-- `|P_l(x, r⁻¹)| e^{-x² r⁻¹/8} ≤ K(c)` for `l ≤ 3`, `r > 0` and `|x| ≥ c > 0`: every monomial
`|x|^k r^{-m}` of `P_l` has `k ≤ m ≤ 3`, so it is at most `8^m v^m / c^{2m-k}` with
`v = x² r⁻¹/8`, and `v^m e^{-v} ≤ m!`. -/
private theorem abs_heatPoly_mul_exp_le {c x r : ℝ} (hc : 0 < c) (hx : c ≤ |x|) (hr : 0 < r)
    {l : ℕ} (hl : l ≤ 3) :
    |heatPoly l x r| * Real.exp (-(x ^ 2 * r⁻¹ / 8)) ≤ heatPolyBound c := by
  have hu : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hax : 0 ≤ |x| := abs_nonneg x
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  set u := r⁻¹ with hu_def
  set v := x ^ 2 * u / 8 with hv_def
  have hv : 0 ≤ v := by positivity
  have em : ∀ m : ℕ, v ^ m * Real.exp (-v) ≤ m.factorial := by
    intro m
    have h := Real.pow_div_factorial_le_exp v hv m
    rw [div_le_iff₀ (by positivity)] at h
    calc v ^ m * Real.exp (-v) ≤ Real.exp v * m.factorial * Real.exp (-v) := by gcongr
      _ = m.factorial := by rw [mul_right_comm, ← Real.exp_add]; simp
  have e0 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e1 : v * Real.exp (-v) ≤ 1 := by simpa using em 1
  have e2 : v ^ 2 * Real.exp (-v) ≤ 2 := by simpa using em 2
  have e3 : v ^ 3 * Real.exp (-v) ≤ 6 := by simpa [Nat.factorial] using em 3
  have hc2 : c ^ 2 ≤ x ^ 2 := by rw [hx2]; exact pow_le_pow_left₀ hc.le hx 2
  have hc3 : c ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ hc.le hx 3
  have hK1 : 0 ≤ 4 / c := by positivity
  have hK2 : 0 ≤ 36 / c ^ 2 := by positivity
  have hK3 : 0 ≤ 480 / c ^ 3 := by positivity
  have hEp : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
  unfold heatPolyBound
  interval_cases l
  · simp only [heatPoly, abs_one, one_mul]
    linarith
  · have hk : |x| * u ≤ 8 * v / c := by
      rw [le_div_iff₀ hc]
      calc |x| * u * c = (|x| * c) * u := by ring
        _ ≤ (|x| * |x|) * u := by gcongr
        _ = 8 * v := by rw [hv_def, hx2]; ring
    have hP : |heatPoly 1 x r| = |x| * u / 2 := by
      simp only [heatPoly]
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hu, abs_two]
    rw [hP]
    calc |x| * u / 2 * Real.exp (-v) ≤ 8 * v / c / 2 * Real.exp (-v) := by gcongr
      _ = 4 / c * (v * Real.exp (-v)) := by ring
      _ ≤ 4 / c * 1 := by gcongr
      _ ≤ _ := by linarith
  · have hk1 : x ^ 2 * u ^ 2 ≤ 64 * v ^ 2 / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc x ^ 2 * u ^ 2 * c ^ 2 ≤ x ^ 2 * u ^ 2 * x ^ 2 := by gcongr
        _ = 64 * v ^ 2 := by rw [hv_def]; ring
    have hk2 : u ≤ 8 * v / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc u * c ^ 2 ≤ u * x ^ 2 := by gcongr
        _ = 8 * v := by rw [hv_def]; ring
    have hP : |heatPoly 2 x r| ≤ x ^ 2 * u ^ 2 / 4 + u / 2 := by
      simp only [heatPoly]
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc |heatPoly 2 x r| * Real.exp (-v) ≤ (x ^ 2 * u ^ 2 / 4 + u / 2) * Real.exp (-v) := by
          gcongr
      _ ≤ (64 * v ^ 2 / c ^ 2 / 4 + 8 * v / c ^ 2 / 2) * Real.exp (-v) := by gcongr
      _ = 16 / c ^ 2 * (v ^ 2 * Real.exp (-v)) + 4 / c ^ 2 * (v * Real.exp (-v)) := by ring
      _ ≤ 16 / c ^ 2 * 2 + 4 / c ^ 2 * 1 := by gcongr
      _ = 36 / c ^ 2 := by ring
      _ ≤ _ := by linarith
  · have hk1 : |x| ^ 3 * u ^ 3 ≤ 512 * v ^ 3 / c ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc |x| ^ 3 * u ^ 3 * c ^ 3 ≤ |x| ^ 3 * u ^ 3 * |x| ^ 3 := by gcongr
        _ = 512 * v ^ 3 := by rw [hv_def, hx2]; ring
    have hk2 : |x| * u ^ 2 ≤ 64 * v ^ 2 / c ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc |x| * u ^ 2 * c ^ 3 ≤ |x| * u ^ 2 * |x| ^ 3 := by gcongr
        _ = 64 * v ^ 2 := by rw [hv_def, hx2]; ring
    have hP : |heatPoly 3 x r| ≤ |x| ^ 3 * u ^ 3 / 8 + 3 * (|x| * u ^ 2) / 4 := by
      simp only [heatPoly]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_neg, abs_mul, abs_pow, abs_pow, abs_of_nonneg hu, abs_div, abs_mul,
        abs_mul, abs_pow, abs_of_nonneg hu]
      norm_num
      ring
    calc |heatPoly 3 x r| * Real.exp (-v)
        ≤ (|x| ^ 3 * u ^ 3 / 8 + 3 * (|x| * u ^ 2) / 4) * Real.exp (-v) := by gcongr
      _ ≤ (512 * v ^ 3 / c ^ 3 / 8 + 3 * (64 * v ^ 2 / c ^ 3) / 4) * Real.exp (-v) := by gcongr
      _ = 64 / c ^ 3 * (v ^ 3 * Real.exp (-v)) + 48 / c ^ 3 * (v ^ 2 * Real.exp (-v)) := by ring
      _ ≤ 64 / c ^ 3 * 6 + 48 / c ^ 3 * 2 := by gcongr
      _ = 480 / c ^ 3 := by ring
      _ ≤ _ := by linarith

/-- `e^{-r} e^{-x²/(4r)} ≤ e^{-r/2} e^{-|x|/2} e^{-x²/(8r)}`, from `r/2 + x²/(8r) ≥ |x|/2`. -/
private theorem exp_neg_mul_exp_neg_le {r x : ℝ} (hr : 0 < r) :
    Real.exp (-r) * Real.exp (-x ^ 2 / (4 * r)) ≤
      Real.exp (-(1 / 2 * r)) * Real.exp (-|x| / 2) * Real.exp (-(x ^ 2 * r⁻¹ / 8)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : |x| / 2 - r / 2 ≤ x ^ 2 / (8 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs x, sq_nonneg (|x| - 2 * r)]
  have e1 : -x ^ 2 / (4 * r) = -(2 * (x ^ 2 / (8 * r))) := by field_simp; ring
  have e2 : x ^ 2 * r⁻¹ / 8 = x ^ 2 / (8 * r) := by field_simp
  rw [e1, e2]
  linarith

/-- The pointwise bound for the subordination integrand of the `l`-th derivative, `l ≤ 3`,
`|x| ≥ c > 0`. -/
private theorem abs_besselDerivIntegrand_le {σ c x r : ℝ} (hc : 0 < c) (hx : c ≤ |x|)
    (hr : 0 < r) {l : ℕ} (hl : l ≤ 3) :
    |besselDerivIntegrand σ l x r| ≤
      heatPolyBound c * (r ^ (σ - 1) * Real.exp (-(1 / 2 * r)) * Real.sqrt (Real.pi / r)) *
        Real.exp (-|x| / 2) := by
  unfold besselDerivIntegrand
  rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := abs_heatPoly_mul_exp_le hc hx hr hl
  have hs := exp_neg_mul_exp_neg_le (x := x) hr
  have hA : 0 ≤ r ^ (σ - 1) * Real.sqrt (Real.pi / r) := by positivity
  calc r ^ (σ - 1) * Real.exp (-r) * Real.sqrt (Real.pi / r) *
        (|heatPoly l x r| * Real.exp (-x ^ 2 / (4 * r)))
      = r ^ (σ - 1) * Real.sqrt (Real.pi / r) * |heatPoly l x r| *
          (Real.exp (-r) * Real.exp (-x ^ 2 / (4 * r))) := by ring
    _ ≤ r ^ (σ - 1) * Real.sqrt (Real.pi / r) * |heatPoly l x r| *
          (Real.exp (-(1 / 2 * r)) * Real.exp (-|x| / 2) * Real.exp (-(x ^ 2 * r⁻¹ / 8))) := by
        gcongr
    _ = r ^ (σ - 1) * Real.sqrt (Real.pi / r) * Real.exp (-(1 / 2 * r)) *
          Real.exp (-|x| / 2) * (|heatPoly l x r| * Real.exp (-(x ^ 2 * r⁻¹ / 8))) := by ring
    _ ≤ r ^ (σ - 1) * Real.sqrt (Real.pi / r) * Real.exp (-(1 / 2 * r)) *
          Real.exp (-|x| / 2) * heatPolyBound c := by gcongr
    _ = _ := by ring

/-- The subordination integrand of the `l`-th derivative is integrable for `|x| ≥ c > 0`. -/
private theorem integrableOn_besselDerivIntegrand {σ c x : ℝ} (hσ : 1 / 2 < σ) (hc : 0 < c)
    (hx : c ≤ |x|) {l : ℕ} (hl : l ≤ 3) :
    IntegrableOn (besselDerivIntegrand σ l x) (Ioi 0) := by
  refine (((integrableOn_rpow_mul_exp_mul_sqrt_aux hσ (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (heatPolyBound c)).mul_const (Real.exp (-|x| / 2))).mono'
    (measurable_besselDerivIntegrand σ l x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs]
  exact abs_besselDerivIntegrand_le hc hx hr hl

/-- Points of the ball of radius `|x| - c` about `x` have modulus at least `c`. -/
private theorem le_abs_of_mem_ball {c x y : ℝ} (hy : y ∈ Metric.ball x (|x| - c)) : c ≤ |y| := by
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have h1 := abs_sub_abs_le_abs_sub x y
  rw [abs_sub_comm] at hy
  linarith

/-- Differentiation under the subordination integral: for `|x| > c > 0` and `l < 3`, the
derivative of the `l`-th subordination integral is the `(l+1)`-th. -/
private theorem hasDerivAt_besselDeriv {σ c x : ℝ} (hσ : 1 / 2 < σ) (hc : 0 < c)
    (hx : c < |x|) {l : ℕ} (hl : l < 3) :
    HasDerivAt (besselDeriv σ l) (besselDeriv σ (l + 1) x) x := by
  have hε : 0 < |x| - c := sub_pos.mpr hx
  have hbint := (integrableOn_rpow_mul_exp_mul_sqrt_aux hσ
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (heatPolyBound c)
  have h_bound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ Metric.ball x (|x| - c),
      ‖besselDerivIntegrand σ (l + 1) y r‖ ≤ heatPolyBound c *
        (r ^ (σ - 1) * Real.exp (-(1 / 2 * r)) * Real.sqrt (Real.pi / r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y hy
    have hr' : 0 < r := hr
    have h := abs_besselDerivIntegrand_le (σ := σ) hc (le_abs_of_mem_ball hy) hr' (l := l + 1)
      (by omega)
    rw [Real.norm_eq_abs]
    refine h.trans (mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.mpr ?_))
    · have : 0 ≤ heatPolyBound c := by unfold heatPolyBound; positivity
      positivity
    · linarith [abs_nonneg y]
  have h_diff : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ Metric.ball x (|x| - c),
      HasDerivAt (fun y ↦ besselDerivIntegrand σ l y r) (besselDerivIntegrand σ (l + 1) y r) y := by
    filter_upwards with r y _
    exact (hasDerivAt_heatPoly_mul hl r y).const_mul
      (r ^ (σ - 1) * Real.exp (-r) * Real.sqrt (Real.pi / r))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun y r ↦ besselDerivIntegrand σ l y r)
    (F' := fun y r ↦ besselDerivIntegrand σ (l + 1) y r) (x₀ := x)
    (Metric.ball_mem_nhds x hε)
    (Eventually.of_forall fun y ↦ (measurable_besselDerivIntegrand σ l y).aestronglyMeasurable)
    (integrableOn_besselDerivIntegrand hσ hc hx.le (by omega))
    (measurable_besselDerivIntegrand σ (l + 1) x).aestronglyMeasurable h_bound hbint h_diff
  exact key.2.const_mul (Real.Gamma σ)⁻¹

/-- The subordination integrals are continuous off the origin. -/
private theorem continuousAt_besselDeriv {σ c x : ℝ} (hσ : 1 / 2 < σ) (hc : 0 < c)
    (hx : c < |x|) {l : ℕ} (hl : l ≤ 3) : ContinuousAt (besselDeriv σ l) x := by
  have hε : 0 < |x| - c := sub_pos.mpr hx
  have hbint := ((integrableOn_rpow_mul_exp_mul_sqrt_aux hσ
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (heatPolyBound c))
  refine continuousAt_const.mul (continuousAt_of_dominated
    (F := fun y r ↦ besselDerivIntegrand σ l y r)
    (Eventually.of_forall fun y ↦ (measurable_besselDerivIntegrand σ l y).aestronglyMeasurable)
    ?_ hbint (Eventually.of_forall fun r ↦ (continuous_besselDerivIntegrand σ l r).continuousAt))
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have h := abs_besselDerivIntegrand_le (σ := σ) hc (le_abs_of_mem_ball hy) hr' hl
  rw [Real.norm_eq_abs]
  refine h.trans (mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.mpr ?_))
  · have : 0 ≤ heatPolyBound c := by unfold heatPolyBound; positivity
    positivity
  · linarith [abs_nonneg y]

/-- The zeroth subordination integral is `C³` on `{|x| > c}`. -/
private theorem contDiffOn_besselDeriv {σ c : ℝ} (hσ : 1 / 2 < σ) (hc : 0 < c) :
    ContDiffOn ℝ 3 (besselDeriv σ 0) {x | c < |x|} := by
  have hU : IsOpen {x : ℝ | c < |x|} := isOpen_lt continuous_const continuous_abs
  have hd : ∀ l < 3, DifferentiableOn ℝ (besselDeriv σ l) {x | c < |x|} := fun l hl x hx ↦
    (hasDerivAt_besselDeriv hσ hc hx hl).differentiableAt.differentiableWithinAt
  have he : ∀ l < 3, ∀ x ∈ {x : ℝ | c < |x|}, deriv (besselDeriv σ l) x = besselDeriv σ (l + 1) x :=
    fun l hl x hx ↦ (hasDerivAt_besselDeriv hσ hc hx hl).deriv
  have h3 : ContDiffOn ℝ 0 (besselDeriv σ 3) {x | c < |x|} :=
    contDiffOn_zero.mpr fun x hx ↦ (continuousAt_besselDeriv hσ hc hx le_rfl).continuousWithinAt
  have h2 : ContDiffOn ℝ 1 (besselDeriv σ 2) {x | c < |x|} := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hd 2 (by norm_num), by simp, h3.congr (he 2 (by norm_num))⟩
  have h1 : ContDiffOn ℝ 2 (besselDeriv σ 1) {x | c < |x|} := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hd 1 (by norm_num), by simp, h2.congr (he 1 (by norm_num))⟩
  rw [show (3 : ℕ∞ω) = 2 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
  exact ⟨hd 0 (by norm_num), by simp, h1.congr (he 0 (by norm_num))⟩

/-- Off the origin, the iterated derivatives of the Bessel kernel are the subordination
integrals. -/
private theorem iteratedDeriv_besselKernel_eq {σ c : ℝ} (hσ : 1 / 2 < σ) (hc : 0 < c) :
    ∀ l ≤ 3, ∀ x, c < |x| → iteratedDeriv l (besselKernel σ) x = besselDeriv σ l x := by
  have hU : IsOpen {x : ℝ | c < |x|} := isOpen_lt continuous_const continuous_abs
  intro l
  induction l with
  | zero => intro _ x _; simp [besselKernel_eq_besselDeriv_zero hσ]
  | succ l ih =>
    intro hl x hx
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv l (besselKernel σ) =ᶠ[𝓝 x] besselDeriv σ l :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ ih (by omega) y hy
    rw [heq.deriv_eq]
    exact (hasDerivAt_besselDeriv hσ hc hx (by omega)).deriv

/-- Smoothness and exponential decay of the first three derivatives of the Bessel kernel away
from the origin. It gives the `H²` bounds of `lineMidTail_bounds`. -/
theorem besselKernel_deriv_bounds {σ : ℝ} (h0 : 1 / 2 < σ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ κ : ℝ, ∀ x : ℝ, x₀ ≤ |x| → ContDiffAt ℝ 3 (besselKernel σ) x ∧
      ∀ l ≤ 3, |iteratedDeriv l (besselKernel σ) x| ≤ κ * Real.exp (-|x| / 2) := by
  have hc : 0 < x₀ / 2 := by positivity
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos (by linarith)
  have hb := integrableOn_rpow_mul_exp_mul_sqrt_aux h0 (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨(Real.Gamma σ)⁻¹ * (heatPolyBound (x₀ / 2) * ∫ r in Ioi (0 : ℝ),
    r ^ (σ - 1) * Real.exp (-(1 / 2 * r)) * Real.sqrt (Real.pi / r)),
    fun x hx ↦ ⟨?_, fun l hl ↦ ?_⟩⟩
  · have hcx : x₀ / 2 < |x| := by linarith
    rw [besselKernel_eq_besselDeriv_zero h0]
    exact (contDiffOn_besselDeriv h0 hc).contDiffAt
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hcx)
  · have hcx : x₀ / 2 < |x| := by linarith
    rw [iteratedDeriv_besselKernel_eq h0 hc l hl x hcx]
    unfold besselDeriv
    rw [abs_mul, abs_of_pos (inv_pos.mpr hG), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)
    calc |∫ r in Ioi (0 : ℝ), besselDerivIntegrand σ l x r|
        ≤ ∫ r in Ioi (0 : ℝ), heatPolyBound (x₀ / 2) *
            (r ^ (σ - 1) * Real.exp (-(1 / 2 * r)) * Real.sqrt (Real.pi / r)) *
              Real.exp (-|x| / 2) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((hb.const_mul _).mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          rw [Real.norm_eq_abs]
          exact abs_besselDerivIntegrand_le hc hcx.le hr hl
      _ = _ := by rw [integral_mul_const, integral_const_mul]

end KernelDerivatives

/-! ## The cut-off tails -/

section Cutoff

/-- The cutoff profile: a smooth bump equal to one on `[-δ/4, δ/4]` and supported in
`(-δ/2, δ/2)`. -/
def lineMidBump {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 4, δ / 2, by positivity, by linarith⟩

/-- The tail outside the cutoff, centred at the pair `γ, γ + h`, of a real combination of the
dipole `d_h = k(· - γ) - k(· - γ - h)` and the sum `e_h = k(· - γ) + k(· - γ - h)` of Bessel
kernels: `t ↦ (1 - χ(t - γ - h/2)) (A d_h(t) + B e_h(t))`, as a complex function. -/
def lineMidTail (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) (h A B γ : ℝ) (t : ℝ) : ℂ :=
  (((1 - lineMidBump hδ (t - γ - h / 2)) *
    (A * (besselKernel σ (t - γ) - besselKernel σ (t - γ - h)) +
      B * (besselKernel σ (t - γ) + besselKernel σ (t - γ - h))) : ℝ) : ℂ)

/-- The cutoff is one within `|h|/2 + δ/8` of the midpoint `h/2`, for `|h| ≤ δ/4`. -/
theorem lineMidBump_eq_one {δ : ℝ} (hδ : 0 < δ) {h t : ℝ} (hh : |h| ≤ δ / 4)
    (ht : |t - h / 2| ≤ |h| / 2 + δ / 8) : lineMidBump hδ (t - h / 2) = 1 := by
  refine (lineMidBump hδ).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  change |t - h / 2| ≤ δ / 4
  linarith

/-- The cutoff vanishes at distance `δ` or more from `0`, for `|h| ≤ δ/4`. -/
theorem lineMidBump_eq_zero {δ : ℝ} (hδ : 0 < δ) {h t : ℝ} (hh : |h| ≤ δ / 4) (ht : δ ≤ |t|) :
    lineMidBump hδ (t - h / 2) = 0 := by
  refine Function.notMem_support.mp fun hs ↦ ?_
  rw [(lineMidBump hδ).support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  change |t - h / 2| < δ / 2 at hs
  have h1 := abs_sub_abs_le_abs_sub t (h / 2)
  have h2 : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
  linarith

/-- On `(-δ/4, δ/4)` the cutoff is identically one, so it is one there and its first two
derivatives vanish. -/
private theorem lineMidBump_inner {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x| < δ / 4) :
    lineMidBump hδ x = 1 ∧ deriv (lineMidBump hδ) x = 0 ∧
      deriv (deriv (lineMidBump hδ)) x = 0 := by
  have hU : IsOpen {y : ℝ | |y| < δ / 4} := isOpen_lt continuous_abs continuous_const
  have hev : ∀ y : ℝ, |y| < δ / 4 → ⇑(lineMidBump hδ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := fun y hy ↦
    (lineMidBump hδ).eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hy)
  have h1 : ∀ y : ℝ, |y| < δ / 4 → deriv (lineMidBump hδ) y = 0 := fun y hy ↦ by
    rw [(hev y hy).deriv_eq]; exact deriv_const y 1
  refine ⟨(hev x hx).eq_of_nhds, h1 x hx, ?_⟩
  have : deriv (lineMidBump hδ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) h1
  rw [this.deriv_eq]
  exact deriv_const x 0

/-- The first two derivatives of the cutoff are bounded, by some `X ≥ 1`. -/
private theorem exists_lineMidBump_deriv_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x, |deriv (lineMidBump hδ) x| ≤ X ∧
      |deriv (deriv (lineMidBump hδ)) x| ≤ X := by
  have hβ : ContDiff ℝ ∞ (lineMidBump hδ) := (lineMidBump hδ).contDiff
  have hβ' : ContDiff ℝ ∞ (deriv (lineMidBump hδ)) := (contDiff_infty_iff_deriv.mp hβ).2
  have hcs : HasCompactSupport (lineMidBump hδ) := (lineMidBump hδ).hasCompactSupport
  obtain ⟨C1, hC1⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support hcs.deriv
  obtain ⟨C2, hC2⟩ :=
    (hβ'.continuous_deriv (by simp)).bounded_above_of_compact_support hcs.deriv.deriv
  refine ⟨max 1 (max C1 C2), le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← Real.norm_eq_abs]
    exact (hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The Bessel kernel facts used for the cutoff: on `|y| ≥ δ/8` the kernel is `C³`, its first
three iterated derivatives are differentiable with the next one as derivative, and its first
four iterated derivatives are at most `κ e^{-|y|/2}`. From `besselKernel_deriv_bounds` at
`x₀ = δ/16`, which gives `C³` on the open set `|y| > δ/16`. -/
private theorem besselKernel_cutoff_facts {σ δ : ℝ} (h0 : 1 / 2 < σ) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      (∀ y, δ / 8 ≤ |y| → ContDiffAt ℝ 3 (besselKernel σ) y) ∧
      (∀ j < 3, ∀ y, δ / 8 ≤ |y| → HasDerivAt (iteratedDeriv j (besselKernel σ))
        (iteratedDeriv (j + 1) (besselKernel σ) y) y) ∧
      (∀ j ≤ 3, ∀ y, δ / 8 ≤ |y| →
        |iteratedDeriv j (besselKernel σ) y| ≤ κ * Real.exp (-|y| / 2)) := by
  obtain ⟨κ, hκ⟩ := besselKernel_deriv_bounds h0 (x₀ := δ / 16) (by positivity)
  have hU : IsOpen {y : ℝ | δ / 16 < |y|} := isOpen_lt continuous_const continuous_abs
  have hcd : ContDiffOn ℝ 3 (besselKernel σ) {y | δ / 16 < |y|} := fun y hy ↦
    (hκ y (le_of_lt hy)).1.contDiffWithinAt
  refine ⟨|κ|, abs_nonneg κ, fun y hy ↦ (hκ y (by linarith)).1, fun j hj y hy ↦ ?_,
    fun j hj y hy ↦ ?_⟩
  · have hy' : y ∈ {y : ℝ | δ / 16 < |y|} := by show δ / 16 < |y|; linarith
    have hdiff := (hcd.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj)
      hU.uniqueDiffOn y hy').differentiableAt (hU.mem_nhds hy')
    have heq : iteratedDerivWithin j (besselKernel σ) {y | δ / 16 < |y|} =ᶠ[𝓝 y]
        iteratedDeriv j (besselKernel σ) :=
      Filter.eventually_of_mem (hU.mem_nhds hy') fun z hz ↦ iteratedDerivWithin_of_isOpen hU hz
    rw [iteratedDeriv_succ]
    exact (hdiff.congr_of_eventuallyEq heq.symm).hasDerivAt
  · have h := (hκ y (by linarith)).2 j hj
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self κ) (Real.exp_pos _).le)

/-- Off the `δ/4`-neighbourhood of the midpoint `γ + h/2`, every point `γ + θ h` of the segment
of the pair is at distance at least `δ/8` from `t`, and
`e^{-|t - γ - θh|/2} ≤ e^{δ/8} e^{-|t - γ|/2}`, for `|h| ≤ δ/4` and `θ ∈ [0, 1]`. -/
private theorem cutoff_outer {δ h γ t θ : ℝ} (hh : |h| ≤ δ / 4) (ht : δ / 4 ≤ |t - γ - h / 2|)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    δ / 8 ≤ |t - γ - θ * h| ∧
      Real.exp (-|t - γ - θ * h| / 2) ≤ Real.exp (δ / 8) * Real.exp (-|t - γ| / 2) := by
  have h1 : |θ * h - h / 2| ≤ |h| / 2 := by
    rw [show θ * h - h / 2 = (θ - 1 / 2) * h by ring, abs_mul]
    have : |θ - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    nlinarith [abs_nonneg h, abs_nonneg (θ - 1 / 2)]
  have h2 : |t - γ - h / 2| ≤ |t - γ - θ * h| + |θ * h - h / 2| := by
    calc |t - γ - h / 2| = |(t - γ - θ * h) + (θ * h - h / 2)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have h3 : |t - γ| ≤ |t - γ - θ * h| + |θ * h| := by
    calc |t - γ| = |(t - γ - θ * h) + θ * h| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have h4 : |θ * h| ≤ |h| := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    nlinarith [abs_nonneg h, hθ.2]
  refine ⟨by linarith, ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The combination `A (g(t-γ) - g(t-γ-h)) + B (g(t-γ) + g(t-γ-h))` of a function `g` with
derivative `g'`, both at most `κ e^{-|y|/2}` on `|y| ≥ δ/8`, is at most
`κ e^{δ/8} (|A| |h| + 2 |B|) e^{-|t-γ|/2}` off the `δ/4`-neighbourhood of the midpoint. The
dipole part is bounded by the mean value theorem on the segment of the pair. -/
private theorem cutoff_comb_le {δ κ h γ t A B : ℝ} {g g' : ℝ → ℝ} (hκ : 0 ≤ κ)
    (hh : |h| ≤ δ / 4) (ht : δ / 4 ≤ |t - γ - h / 2|)
    (hd : ∀ y, δ / 8 ≤ |y| → HasDerivAt g (g' y) y)
    (hg : ∀ y, δ / 8 ≤ |y| → |g y| ≤ κ * Real.exp (-|y| / 2))
    (hg' : ∀ y, δ / 8 ≤ |y| → |g' y| ≤ κ * Real.exp (-|y| / 2)) :
    |A * (g (t - γ) - g (t - γ - h)) + B * (g (t - γ) + g (t - γ - h))| ≤
      κ * Real.exp (δ / 8) * (|A| * |h| + 2 * |B|) * Real.exp (-|t - γ| / 2) := by
  have hout := fun θ (hθ : θ ∈ Icc (0 : ℝ) 1) ↦ cutoff_outer (θ := θ) hh ht hθ
  obtain ⟨a0, b0⟩ := hout 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨a1, b1⟩ := hout 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_mul, sub_zero, one_mul] at a0 b0 a1 b1
  have hD : |g (t - γ) - g (t - γ - h)| ≤
      |h| * (κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2)) := by
    have hf : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun θ ↦ g (t - γ - θ * h))
        (g' (t - γ - θ * h) * (-h)) (Icc 0 1) θ := by
      intro θ hθ
      have hin : HasDerivAt (fun θ : ℝ ↦ t - γ - θ * h) (-h) θ := by
        simpa using ((hasDerivAt_id θ).mul_const h).const_sub (t - γ)
      exact ((hd _ (hout θ hθ).1).comp θ hin).hasDerivWithinAt
    have hb : ∀ θ ∈ Ico (0 : ℝ) 1, ‖g' (t - γ - θ * h) * (-h)‖ ≤
        |h| * (κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2)) := by
      intro θ hθ
      have hθ' : θ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hθ
      rw [Real.norm_eq_abs, abs_mul, abs_neg, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      calc |g' (t - γ - θ * h)| ≤ κ * Real.exp (-|t - γ - θ * h| / 2) := hg' _ (hout θ hθ').1
        _ ≤ κ * (Real.exp (δ / 8) * Real.exp (-|t - γ| / 2)) :=
          mul_le_mul_of_nonneg_left (hout θ hθ').2 hκ
        _ = _ := by ring
    have := norm_image_sub_le_of_norm_deriv_le_segment_01' hf hb
    simp only [one_mul, zero_mul, sub_zero, Real.norm_eq_abs] at this
    rwa [abs_sub_comm] at this
  have hS : |g (t - γ) + g (t - γ - h)| ≤
      2 * (κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2)) := by
    have e0 : |g (t - γ)| ≤ κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2) := by
      calc |g (t - γ)| ≤ κ * Real.exp (-|t - γ| / 2) := hg _ a0
        _ ≤ κ * (Real.exp (δ / 8) * Real.exp (-|t - γ| / 2)) := mul_le_mul_of_nonneg_left b0 hκ
        _ = _ := by ring
    have e1 : |g (t - γ - h)| ≤ κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2) := by
      calc |g (t - γ - h)| ≤ κ * Real.exp (-|t - γ - h| / 2) := hg _ a1
        _ ≤ κ * (Real.exp (δ / 8) * Real.exp (-|t - γ| / 2)) := mul_le_mul_of_nonneg_left b1 hκ
        _ = _ := by ring
    linarith [abs_add_le (g (t - γ)) (g (t - γ - h))]
  calc |A * (g (t - γ) - g (t - γ - h)) + B * (g (t - γ) + g (t - γ - h))|
      ≤ |A| * |g (t - γ) - g (t - γ - h)| + |B| * |g (t - γ) + g (t - γ - h)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul]
    _ ≤ |A| * (|h| * (κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2))) +
        |B| * (2 * (κ * Real.exp (δ / 8) * Real.exp (-|t - γ| / 2))) := by gcongr
    _ = _ := by ring

/-- `x ↦ f (x - a - b)` has derivative `f' (t - a - b)` at `t`. -/
private theorem hasDerivAt_comp_sub_sub {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (a b t : ℝ) : HasDerivAt (fun s ↦ f (s - a - b)) (f' (t - a - b)) t := by
  have := (hf (t - (a + b))).comp_sub_const t (a + b)
  simpa only [sub_sub] using this

/-- The cut-off tail of a combination of a dipole and a pair of translates of a kernel `k`, for
a cutoff `β` with `0 ≤ β ≤ 1` equal to one on `(-δ/4, δ/4)`. If `k` is `C²` on `|y| ≥ δ/8`
with derivatives `k₁, k₂, k₃` there, all at most `κ e^{-|y|/2}`, and the first two derivatives
of `β` are at most `X ≥ 1`, then the tail is `C²` and its derivatives of order `≤ 2` are real
and at most `4 X κ e^{δ/8} (|A| |h| + 2 |B|) e^{-|t-γ|/2}`. Near the pair the tail vanishes
identically; elsewhere this is the Leibniz rule and `cutoff_comb_le`. -/
private theorem cutoffTail_deriv_le {δ κ X h A B γ : ℝ} {k k1 k2 k3 β : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hκ : 0 ≤ κ) (hX : 1 ≤ X) (hh : |h| ≤ δ / 4)
    (hkC : ∀ y, δ / 8 ≤ |y| → ContDiffAt ℝ 2 k y)
    (hd0 : ∀ y, δ / 8 ≤ |y| → HasDerivAt k (k1 y) y)
    (hd1 : ∀ y, δ / 8 ≤ |y| → HasDerivAt k1 (k2 y) y)
    (hd2 : ∀ y, δ / 8 ≤ |y| → HasDerivAt k2 (k3 y) y)
    (hb0 : ∀ y, δ / 8 ≤ |y| → |k y| ≤ κ * Real.exp (-|y| / 2))
    (hb1 : ∀ y, δ / 8 ≤ |y| → |k1 y| ≤ κ * Real.exp (-|y| / 2))
    (hb2 : ∀ y, δ / 8 ≤ |y| → |k2 y| ≤ κ * Real.exp (-|y| / 2))
    (hb3 : ∀ y, δ / 8 ≤ |y| → |k3 y| ≤ κ * Real.exp (-|y| / 2))
    (hβC : ContDiff ℝ 2 β) (hβ1 : ∀ x, HasDerivAt β (deriv β x) x)
    (hβ2 : ∀ x, HasDerivAt (deriv β) (deriv (deriv β) x) x)
    (hβ01 : ∀ x, 0 ≤ β x ∧ β x ≤ 1)
    (hβX : ∀ x, |deriv β x| ≤ X ∧ |deriv (deriv β) x| ≤ X)
    (hβin : ∀ x, |x| < δ / 4 → β x = 1 ∧ deriv β x = 0 ∧ deriv (deriv β) x = 0)
    (hψ : ∀ t, ψ t = (((1 - β (t - γ - h / 2)) *
      (A * (k (t - γ) - k (t - γ - h)) + B * (k (t - γ) + k (t - γ - h))) : ℝ) : ℂ)) :
    ContDiff ℝ 2 ψ ∧ ∀ l ≤ 2, ∃ φ : ℝ → ℝ, iteratedDeriv l ψ = (fun t ↦ (φ t : ℂ)) ∧
      ∀ t, |φ t| ≤ 4 * X * (κ * Real.exp (δ / 8) * (|A| * |h| + 2 * |B|)) *
        Real.exp (-|t - γ| / 2) := by
  set Q := κ * Real.exp (δ / 8) * (|A| * |h| + 2 * |B|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  let E : ℝ → ℝ := fun t ↦ Real.exp (-|t - γ| / 2)
  let ρ0 : ℝ → ℝ := fun t ↦ 1 - β (t - γ - h / 2)
  let ρ1 : ℝ → ℝ := fun t ↦ -deriv β (t - γ - h / 2)
  let ρ2 : ℝ → ℝ := fun t ↦ -deriv (deriv β) (t - γ - h / 2)
  let K : (ℝ → ℝ) → ℝ → ℝ := fun g t ↦
    A * (g (t - γ) - g (t - γ - h)) + B * (g (t - γ) + g (t - γ - h))
  let φ0 : ℝ → ℝ := fun t ↦ ρ0 t * K k t
  let φ1 : ℝ → ℝ := fun t ↦ ρ1 t * K k t + ρ0 t * K k1 t
  let φ2 : ℝ → ℝ := fun t ↦ ρ2 t * K k t + 2 * (ρ1 t * K k1 t) + ρ0 t * K k2 t
  have hψφ : ψ = fun t ↦ (φ0 t : ℂ) := funext hψ
  have hU : IsOpen {t : ℝ | |t - γ - h / 2| < δ / 4} :=
    isOpen_lt (continuous_abs.comp ((continuous_id.sub continuous_const).sub continuous_const))
      continuous_const
  have hin : ∀ t, |t - γ - h / 2| < δ / 4 → ρ0 t = 0 ∧ ρ1 t = 0 ∧ ρ2 t = 0 := by
    intro t ht
    obtain ⟨e0, e1, e2⟩ := hβin _ ht
    simp only [ρ0, ρ1, ρ2, e0, e1, e2, sub_self, neg_zero, and_self]
  have hout0 : ∀ t, δ / 4 ≤ |t - γ - h / 2| → δ / 8 ≤ |t - γ| ∧ δ / 8 ≤ |t - γ - h| := by
    intro t ht
    have a0 := (cutoff_outer (θ := 0) hh ht ⟨le_rfl, zero_le_one⟩).1
    have a1 := (cutoff_outer (θ := 1) hh ht ⟨zero_le_one, le_rfl⟩).1
    simp only [zero_mul, sub_zero, one_mul] at a0 a1
    exact ⟨a0, a1⟩
  have hKd : ∀ g g' : ℝ → ℝ, (∀ y, δ / 8 ≤ |y| → HasDerivAt g (g' y) y) →
      ∀ t, δ / 4 ≤ |t - γ - h / 2| → HasDerivAt (K g) (K g' t) t := by
    intro g g' hg t ht
    obtain ⟨a0, a1⟩ := hout0 t ht
    have e0 : HasDerivAt (fun s ↦ g (s - γ)) (g' (t - γ)) t := (hg _ a0).comp_sub_const t γ
    have e1 : HasDerivAt (fun s ↦ g (s - γ - h)) (g' (t - γ - h)) t := by
      have := HasDerivAt.comp_sub_const t (γ + h) (by rw [← sub_sub]; exact hg _ a1)
      simpa only [sub_sub] using this
    exact ((e0.fun_sub e1).const_mul A).fun_add ((e0.fun_add e1).const_mul B)
  have hρ0 : ∀ t, HasDerivAt ρ0 (ρ1 t) t := fun t ↦
    (hasDerivAt_comp_sub_sub hβ1 γ (h / 2) t).const_sub 1
  have hρ1 : ∀ t, HasDerivAt ρ1 (ρ2 t) t := fun t ↦
    (hasDerivAt_comp_sub_sub hβ2 γ (h / 2) t).fun_neg
  have hev : ∀ t, |t - γ - h / 2| < δ / 4 →
      (φ0 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ)) ∧ (φ1 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ)) := by
    intro t ht
    have hmem := hU.mem_nhds ht
    constructor
    · filter_upwards [hmem] with s hs
      obtain ⟨e0, -, -⟩ := hin s hs
      simp only [φ0, e0, zero_mul]
    · filter_upwards [hmem] with s hs
      obtain ⟨e0, e1, -⟩ := hin s hs
      simp only [φ1, e0, e1, zero_mul, add_zero]
  have hφ0 : ∀ t, HasDerivAt φ0 (φ1 t) t := by
    intro t
    rcases lt_or_ge (|t - γ - h / 2|) (δ / 4) with ht | ht
    · obtain ⟨e0, e1, -⟩ := hin t ht
      have : φ1 t = 0 := by simp only [φ1, e0, e1, zero_mul, add_zero]
      rw [this]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev t ht).1
    · exact (hρ0 t).fun_mul (hKd k k1 hd0 t ht)
  have hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t := by
    intro t
    rcases lt_or_ge (|t - γ - h / 2|) (δ / 4) with ht | ht
    · obtain ⟨e0, e1, e2⟩ := hin t ht
      have : φ2 t = 0 := by simp only [φ2, e0, e1, e2, zero_mul, mul_zero, add_zero]
      rw [this]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev t ht).2
    · have := ((hρ1 t).fun_mul (hKd k k1 hd0 t ht)).fun_add
        ((hρ0 t).fun_mul (hKd k1 k2 hd1 t ht))
      refine this.congr_deriv ?_
      simp only [φ2]
      ring
  have hd1ψ : deriv ψ = fun t ↦ (φ1 t : ℂ) := by
    rw [hψφ]; funext t; exact ((hφ0 t).ofReal_comp).deriv
  have hd2ψ : deriv (deriv ψ) = fun t ↦ (φ2 t : ℂ) := by
    rw [hd1ψ]; funext t; exact ((hφ1 t).ofReal_comp).deriv
  have hφC : ContDiff ℝ 2 φ0 := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge (|t - γ - h / 2|) (δ / 4) with ht | ht
    · exact contDiffAt_const.congr_of_eventuallyEq (hev t ht).1
    · obtain ⟨a0, a1⟩ := hout0 t ht
      have hρC : ContDiffAt ℝ 2 ρ0 t :=
        (contDiff_const.sub (hβC.comp ((contDiff_id.sub contDiff_const).sub
          contDiff_const))).contDiffAt
      have hk0 : ContDiffAt ℝ 2 (fun s ↦ k (s - γ)) t :=
        (hkC (t - γ) a0).comp t (contDiffAt_id.sub contDiffAt_const)
      have hk1 : ContDiffAt ℝ 2 (fun s ↦ k (s - γ - h)) t :=
        (hkC (t - γ - h) a1).comp t ((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const)
      exact hρC.mul ((contDiffAt_const.mul (hk0.sub hk1)).add
        (contDiffAt_const.mul (hk0.add hk1)))
  have hρb : ∀ t, |ρ0 t| ≤ X ∧ |ρ1 t| ≤ X ∧ |ρ2 t| ≤ X := by
    intro t
    obtain ⟨b0, b1⟩ := hβ01 (t - γ - h / 2)
    refine ⟨?_, ?_, ?_⟩
    · simp only [ρ0]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [ρ1, abs_neg]
      exact (hβX _).1
    · simp only [ρ2, abs_neg]
      exact (hβX _).2
  have hφb : ∀ t, |φ0 t| ≤ 4 * X * Q * E t ∧ |φ1 t| ≤ 4 * X * Q * E t ∧
      |φ2 t| ≤ 4 * X * Q * E t := by
    intro t
    have hE0 : 0 ≤ E t := (Real.exp_pos _).le
    have hXQ : 0 ≤ X * (Q * E t) := by
      have : 0 ≤ X := by linarith
      positivity
    rcases lt_or_ge (|t - γ - h / 2|) (δ / 4) with ht | ht
    · obtain ⟨e0, e1, e2⟩ := hin t ht
      have z0 : φ0 t = 0 := by simp only [φ0, e0, zero_mul]
      have z1 : φ1 t = 0 := by simp only [φ1, e0, e1, zero_mul, add_zero]
      have z2 : φ2 t = 0 := by simp only [φ2, e0, e1, e2, zero_mul, mul_zero, add_zero]
      rw [z0, z1, z2, abs_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨r0, r1, r2⟩ := hρb t
      have c0 : |K k t| ≤ Q * E t := cutoff_comb_le hκ hh ht hd0 hb0 hb1
      have c1 : |K k1 t| ≤ Q * E t := cutoff_comb_le hκ hh ht hd1 hb1 hb2
      have c2 : |K k2 t| ≤ Q * E t := cutoff_comb_le hκ hh ht hd2 hb2 hb3
      have m : ∀ a b : ℝ, |a| ≤ X → |b| ≤ Q * E t → |a * b| ≤ X * (Q * E t) :=
        fun a b ha hb ↦ by
          rw [abs_mul]
          exact mul_le_mul ha hb (abs_nonneg _) (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · calc |φ0 t| = |ρ0 t * K k t| := rfl
          _ ≤ X * (Q * E t) := m _ _ r0 c0
          _ ≤ 4 * X * Q * E t := by linarith
      · calc |φ1 t| ≤ |ρ1 t * K k t| + |ρ0 t * K k1 t| := abs_add_le _ _
          _ ≤ X * (Q * E t) + X * (Q * E t) := add_le_add (m _ _ r1 c0) (m _ _ r0 c1)
          _ ≤ 4 * X * Q * E t := by linarith
      · calc |φ2 t| ≤ |ρ2 t * K k t| + |2 * (ρ1 t * K k1 t)| + |ρ0 t * K k2 t| :=
              abs_add_three _ _ _
          _ = |ρ2 t * K k t| + 2 * |ρ1 t * K k1 t| + |ρ0 t * K k2 t| := by
              rw [abs_mul 2, abs_two]
          _ ≤ X * (Q * E t) + 2 * (X * (Q * E t)) + X * (Q * E t) := by
              gcongr
              · exact m _ _ r2 c0
              · exact m _ _ r1 c1
              · exact m _ _ r0 c2
          _ = 4 * X * Q * E t := by ring
  refine ⟨?_, fun l hl ↦ ?_⟩
  · have : (fun t ↦ (φ0 t : ℂ)) = Complex.ofRealCLM ∘ φ0 := by
      funext t; simp
    rw [hψφ, this]
    exact Complex.ofRealCLM.contDiff.comp hφC
  · interval_cases l
    · exact ⟨φ0, by rw [iteratedDeriv_zero, hψφ], fun t ↦ (hφb t).1⟩
    · exact ⟨φ1, by rw [iteratedDeriv_one, hd1ψ], fun t ↦ (hφb t).2.1⟩
    · exact ⟨φ2, by rw [iteratedDeriv_succ, iteratedDeriv_one, hd2ψ], fun t ↦ (hφb t).2.2⟩

/-- `e^{-|t|/2}` is integrable. -/
private theorem integrable_exp_neg_abs_div_two :
    Integrable fun t : ℝ ↦ Real.exp (-|t| / 2) := by
  refine (integrable_inv_one_add_sq.const_mul 8).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-|t| / 2)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_abs_div_two_le t

/-- A continuous function dominated by `M e^{-|t-γ|/2}` is integrable and square integrable,
with `∫ ‖f‖² ≤ M² ∫ e^{-|t|/2}`. -/
private theorem integrable_memLp_of_le_exp {f : ℝ → ℂ} (hf : Continuous f) {M γ : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ M * Real.exp (-|t - γ| / 2)) :
    Integrable f ∧ MemLp f 2 ∧ ∫ t, ‖f t‖ ^ 2 ≤ M ^ 2 * ∫ t : ℝ, Real.exp (-|t| / 2) := by
  have hEγ : Integrable fun t : ℝ ↦ Real.exp (-|t - γ| / 2) :=
    integrable_exp_neg_abs_div_two.comp_sub_right γ
  have hsq : ∀ t, ‖f t‖ ^ 2 ≤ M ^ 2 * Real.exp (-|t - γ| / 2) := by
    intro t
    have e1 : Real.exp (-|t - γ| / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (t - γ)])
    have e0 : 0 ≤ Real.exp (-|t - γ| / 2) := (Real.exp_pos _).le
    calc ‖f t‖ ^ 2 ≤ (M * Real.exp (-|t - γ| / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
      _ = M ^ 2 * (Real.exp (-|t - γ| / 2) * Real.exp (-|t - γ| / 2)) := by ring
      _ ≤ M ^ 2 * (Real.exp (-|t - γ| / 2) * 1) := by gcongr
      _ = _ := by ring
  have hsqint : Integrable fun t ↦ ‖f t‖ ^ 2 :=
    (hEγ.const_mul (M ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hsq t)
  refine ⟨(hEγ.const_mul M).mono' hf.aestronglyMeasurable (ae_of_all _ hb), ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hsqint
  · calc ∫ t, ‖f t‖ ^ 2 ≤ ∫ t, M ^ 2 * Real.exp (-|t - γ| / 2) :=
          integral_mono hsqint (hEγ.const_mul _) hsq
      _ = M ^ 2 * ∫ t : ℝ, Real.exp (-|t| / 2) := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ Real.exp (-|t| / 2)) γ]

/-- The `H²` bound on the cut-off tails, in the combined form used by `Sec4b_LineMid`. There
are `Ce, Cs`, depending on `σ` and `δ` only, such that for `0 < |h| ≤ δ/4`, every `γ` and all
real `A, B`, the tail `ψ = lineMidTail σ hδ h A B γ` is `C²`, its derivatives of order `≤ 2` are in
`L¹ ∩ L²`, and `‖ψ‖² + 2‖ψ'‖² + ‖ψ''‖² ≤ (|A| Ce |h| + |B| Cs)²`. -/
theorem lineMidTail_bounds {σ δ : ℝ} (h0 : 1 / 2 < σ) (hδ : 0 < δ) :
    ∃ Ce Cs : ℝ, 0 ≤ Ce ∧ 0 ≤ Cs ∧ ∀ h A B γ : ℝ, 0 < |h| → |h| ≤ δ / 4 →
      ContDiff ℝ 2 (lineMidTail σ hδ h A B γ) ∧
      (∀ l ≤ 2, Integrable (iteratedDeriv l (lineMidTail σ hδ h A B γ))) ∧
      (∀ l ≤ 2, MemLp (iteratedDeriv l (lineMidTail σ hδ h A B γ)) 2) ∧
      (∫ t, ‖lineMidTail σ hδ h A B γ t‖ ^ 2) +
          2 * (∫ t, ‖deriv (lineMidTail σ hδ h A B γ) t‖ ^ 2) +
          (∫ t, ‖iteratedDeriv 2 (lineMidTail σ hδ h A B γ) t‖ ^ 2) ≤
        (|A| * Ce * |h| + |B| * Cs) ^ 2 := by
  obtain ⟨κ, hκ0, hkC, hkD, hkB⟩ := besselKernel_cutoff_facts h0 hδ
  obtain ⟨X, hX1, hX⟩ := exists_lineMidBump_deriv_bound hδ
  have hβC : ContDiff ℝ ∞ (lineMidBump hδ) := (lineMidBump hδ).contDiff
  have hβd : Differentiable ℝ (lineMidBump hδ) := hβC.differentiable (by simp)
  have hβd' : Differentiable ℝ (deriv (lineMidBump hδ)) :=
    (contDiff_infty_iff_deriv.mp hβC).2.differentiable (by simp)
  set IE := ∫ t : ℝ, Real.exp (-|t| / 2) with hIE
  have hIE0 : 0 ≤ IE := integral_nonneg fun t ↦ (Real.exp_pos _).le
  set W := 4 * X * (κ * Real.exp (δ / 8)) with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ X := by linarith
    positivity
  refine ⟨2 * Real.sqrt IE * W, 2 * (2 * Real.sqrt IE * W), by positivity, by positivity,
    fun h A B γ _ hh ↦ ?_⟩
  obtain ⟨hC, hD⟩ := cutoffTail_deriv_le (ψ := lineMidTail σ hδ h A B γ) (k := besselKernel σ)
    (k1 := iteratedDeriv 1 (besselKernel σ)) (k2 := iteratedDeriv 2 (besselKernel σ))
    (k3 := iteratedDeriv 3 (besselKernel σ)) (β := lineMidBump hδ) (A := A) (B := B)
    hκ0 hX1 hh
    (fun y hy ↦ (hkC y hy).of_le (by norm_num))
    (fun y hy ↦ by have := hkD 0 (by norm_num) y hy; rwa [iteratedDeriv_zero] at this)
    (fun y hy ↦ hkD 1 (by norm_num) y hy)
    (fun y hy ↦ hkD 2 (by norm_num) y hy)
    (fun y hy ↦ by have := hkB 0 (by norm_num) y hy; rwa [iteratedDeriv_zero] at this)
    (fun y hy ↦ hkB 1 (by norm_num) y hy) (fun y hy ↦ hkB 2 (by norm_num) y hy)
    (fun y hy ↦ hkB 3 le_rfl y hy)
    (hβC.of_le (by simp)) (fun x ↦ (hβd x).hasDerivAt) (fun x ↦ (hβd' x).hasDerivAt)
    (fun x ↦ ⟨(lineMidBump hδ).nonneg, (lineMidBump hδ).le_one⟩) hX
    (fun x hx ↦ lineMidBump_inner hδ hx) (fun t ↦ rfl)
  set M := W * (|A| * |h| + 2 * |B|) with hM
  have hall : ∀ l ≤ 2, Integrable (iteratedDeriv l (lineMidTail σ hδ h A B γ)) ∧
      MemLp (iteratedDeriv l (lineMidTail σ hδ h A B γ)) 2 ∧
      ∫ t, ‖iteratedDeriv l (lineMidTail σ hδ h A B γ) t‖ ^ 2 ≤ M ^ 2 * IE := by
    intro l hl
    obtain ⟨φ, heq, hφ⟩ := hD l hl
    refine integrable_memLp_of_le_exp (hC.continuous_iteratedDeriv l (by exact_mod_cast hl))
      (γ := γ) fun t ↦ ?_
    simp only [heq, Complex.norm_real, Real.norm_eq_abs]
    refine (hφ t).trans (le_of_eq ?_)
    rw [hM, hW]
    ring
  refine ⟨hC, fun l hl ↦ (hall l hl).1, fun l hl ↦ (hall l hl).2.1, ?_⟩
  have i0 := (hall 0 (by norm_num)).2.2
  have i1 := (hall 1 (by norm_num)).2.2
  have i2 := (hall 2 le_rfl).2.2
  rw [iteratedDeriv_zero] at i0
  rw [iteratedDeriv_one] at i1
  have hsq : Real.sqrt IE ^ 2 = IE := Real.sq_sqrt hIE0
  calc (∫ t, ‖lineMidTail σ hδ h A B γ t‖ ^ 2) +
        2 * (∫ t, ‖deriv (lineMidTail σ hδ h A B γ) t‖ ^ 2) +
        (∫ t, ‖iteratedDeriv 2 (lineMidTail σ hδ h A B γ) t‖ ^ 2)
      ≤ M ^ 2 * IE + 2 * (M ^ 2 * IE) + M ^ 2 * IE := by linarith
    _ = (|A| * (2 * Real.sqrt IE * W) * |h| + |B| * (2 * (2 * Real.sqrt IE * W))) ^ 2 := by
      rw [hM]
      linear_combination (-(4 * W ^ 2 * (|A| * |h| + 2 * |B|) ^ 2)) * hsq

end Cutoff

end RiemannMasullo
