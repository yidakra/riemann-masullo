module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernel

/-!
# The Bessel energy and the key identity

For `0 < σ < 1` the Bessel energy of a function `G` on the frequency side is
`𝓔(G) = ∫ |G|² + ½ ∫∫ |G t - G u|² J(t - u)`, with the jump kernel `J = jumpKernel σ`. The key
identity `lintegral_weight_eq_besselEnergy` says that for `G ∈ L¹ ∩ L²`, with inverse transform
`U τ = (2π)⁻¹ ∫ G ξ e^{-iξτ} dξ`,

  `∫ (1 + τ²)^σ |U τ|² dτ = (2π)⁻¹ 𝓔(G)` in `ℝ≥0∞`.

The proof writes `(1 + τ²)^σ = 1 + σ/Γ(1-σ) ∫ (1 - e^{-r τ²}) e^{-r} r^{-1-σ} dr`
(`lintegral_bernstein`), computes for each `r > 0` the slice
`∫ |U|² (1 - e^{-r τ²}) = (2π)⁻² · ½ ∫∫ |G t - G u|² q_r(t - u)` by Plancherel and a Fubini
argument on `ℝ³` with the Gaussian transform, and integrates over `r` by Tonelli.

Corollaries: when the energy is finite, the weighted integral is a real identity, `U` is
integrable for `σ > 1/2`, and for continuous `G` the transform of `U` is `G`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace RiemannMasullo

/-- A3. The Bessel energy (Dirichlet form) on the frequency side, in `ℝ≥0∞`. -/
def besselEnergy (σ : ℝ) (F : ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ, ‖F ξ‖ₑ ^ 2) + 2⁻¹ * ∫⁻ t, ∫⁻ u, ‖F t - F u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel σ (t - u))

/-- The inverse angular transform of an integrable function is continuous. -/
theorem continuous_integral_mul_cexp_neg {G : ℝ → ℂ} (hG : Integrable G) :
    Continuous fun τ : ℝ ↦ ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
  refine continuous_of_dominated (bound := fun ξ ↦ ‖G ξ‖)
    (fun τ ↦ hG.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (↑(-(ξ * τ)) * Complex.I)).aestronglyMeasurable)
    (fun τ ↦ ae_of_all _ fun ξ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    hG.norm (ae_of_all _ fun ξ ↦ by fun_prop)

/-- `ofReal ‖z‖² = ‖z‖ₑ²`. -/
theorem ofReal_norm_sq_eq_enorm_sq {E : Type*} [SeminormedAddGroup E] (z : E) :
    ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For a square-integrable function, `∫⁻ ‖f‖ₑ² = ofReal (∫ ‖f‖²)`. -/
theorem lintegral_enorm_sq_eq_ofReal_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [ofReal_norm_sq_eq_enorm_sq]

section KeyIdentity

variable {G : ℝ → ℂ}

/-- The normalised inverse angular transform `U_G τ = (2π)⁻¹ ∫ G ξ e^{-iξτ} dξ`. -/
private def angInv (G : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)

private theorem norm_two_pi_inv : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem continuous_angInv (hG : Integrable G) : Continuous (angInv G) :=
  continuous_const.mul (continuous_integral_mul_cexp_neg hG)

private theorem angInv_norm_sq (τ : ℝ) :
    ‖angInv G τ‖ ^ 2 = ((2 * Real.pi) ^ 2)⁻¹ *
      ‖∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 := by
  rw [angInv, norm_mul, mul_pow, norm_two_pi_inv, inv_pow]

private theorem integrable_angInv_norm_sq (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    Integrable fun τ ↦ ‖angInv G τ‖ ^ 2 := by
  have h := ((plancherel_angular_neg hG₁ hG₂).1.integrable_norm_pow two_ne_zero).const_mul
    ((2 * Real.pi) ^ 2)⁻¹
  exact h.congr (ae_of_all _ fun τ ↦ (angInv_norm_sq τ).symm)

private theorem integral_angInv_norm_sq (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    ∫ τ, ‖angInv G τ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ξ, ‖G ξ‖ ^ 2 := by
  simp_rw [angInv_norm_sq]
  rw [integral_const_mul, (plancherel_angular_neg hG₁ hG₂).2]
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  field_simp

/-- The pointwise product formula `|U τ|² = (2π)⁻² ∫∫ G t conj (G u) e^{-i(t-u)τ}`. -/
private theorem angInv_norm_sq_eq_integral (τ : ℝ) :
    ((‖angInv G τ‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ p : ℝ × ℝ, G p.1 * conj (G p.2) *
        Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I) ∂(volume.prod volume) := by
  have hz : ((‖angInv G τ‖ ^ 2 : ℝ) : ℂ) = angInv G τ * conj (angInv G τ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz, angInv, map_mul, ← integral_conj]
  have hc : conj ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  rw [hc, mul_mul_mul_comm, ← integral_prod_mul, ← inv_pow, sq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [map_mul]
  rw [← Complex.exp_conj]
  have hE : Complex.exp (↑(-(p.1 * τ)) * Complex.I) *
      Complex.exp (conj (↑(-(p.2 * τ)) * Complex.I)) =
      Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I) := by
    rw [← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  calc G p.1 * Complex.exp (↑(-(p.1 * τ)) * Complex.I) *
        (conj (G p.2) * Complex.exp (conj (↑(-(p.2 * τ)) * Complex.I)))
      = G p.1 * conj (G p.2) * (Complex.exp (↑(-(p.1 * τ)) * Complex.I) *
        Complex.exp (conj (↑(-(p.2 * τ)) * Complex.I))) := by ring
    _ = _ := by rw [hE]

private theorem integrable_mul_conj_mul_heatKernel (hG₁ : Integrable G) (hGm : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ ↦ G p.1 * conj (G p.2) * (heatKernel r (p.1 - p.2) : ℂ))
      (volume.prod volume) := by
  have hq : Measurable fun p : ℝ × ℝ ↦ heatKernel r (p.1 - p.2) :=
    measurable_heatKernel.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  refine ((hG₁.norm.mul_prod hG₁.norm).const_mul (Real.sqrt (Real.pi / r))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  calc ‖G p.1‖ * ‖G p.2‖ * heatKernel r (p.1 - p.2)
      ≤ ‖G p.1‖ * ‖G p.2‖ * Real.sqrt (Real.pi / r) :=
        mul_le_mul_of_nonneg_left (heatKernel_le hr _) (by positivity)
    _ = _ := by ring

/-- The Gaussian-weighted Plancherel identity:
`∫ e^{-rτ²} |U τ|² = (2π)⁻² ∫∫ Re (G t conj (G u)) q_r(t - u)`. -/
private theorem integral_gaussian_mul_angInv (hG₁ : Integrable G) (hGm : Measurable G) {r : ℝ}
    (hr : 0 < r) :
    ∫ τ, Real.exp (-r * τ ^ 2) * ‖angInv G τ‖ ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, (G p.1 * conj (G p.2)).re * heatKernel r (p.1 - p.2)
        ∂(volume.prod volume) := by
  set F : ℝ → ℝ × ℝ → ℂ := fun τ p ↦ (Real.exp (-r * τ ^ 2) : ℂ) *
    (G p.1 * conj (G p.2) * Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I)) with hF
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    refine ((integrable_exp_neg_mul_sq hr).mul_prod (hG₁.norm.mul_prod hG₁.norm)).mono'
      (Measurable.aestronglyMeasurable (by simp only [hF]; fun_prop)) (ae_of_all _ fun z ↦ ?_)
    simp only [hF, Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
  have hcplx : ∫ τ, ((Real.exp (-r * τ ^ 2) * ‖angInv G τ‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, G p.1 * conj (G p.2) *
        (heatKernel r (p.1 - p.2) : ℂ) ∂(volume.prod volume) := by
    have h1 : ∀ τ : ℝ, ((Real.exp (-r * τ ^ 2) * ‖angInv G τ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, F τ p ∂(volume.prod volume) := by
      intro τ
      rw [Complex.ofReal_mul, angInv_norm_sq_eq_integral, mul_left_comm, ← integral_const_mul]
    simp_rw [h1]
    rw [integral_const_mul, integral_integral_swap hint]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [hF]
    have : ∀ τ : ℝ, (Real.exp (-r * τ ^ 2) : ℂ) *
        (G p.1 * conj (G p.2) * Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I)) =
        G p.1 * conj (G p.2) * ((Real.exp (-r * τ ^ 2) : ℂ) *
          Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I)) := fun τ ↦ by ring
    simp_rw [this]
    rw [integral_const_mul, integral_gaussian_mul_cexp_neg hr]
  have hre := congrArg Complex.re hcplx
  rw [integral_complex_ofReal, Complex.ofReal_re] at hre
  rw [hre, show ((2 * Real.pi : ℂ) ^ 2)⁻¹ = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  congr 1
  have h2 := integral_re (integrable_mul_conj_mul_heatKernel hG₁ hGm hr)
  simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at h2
  exact h2.symm

private theorem integrable_norm_sq_mul_heatKernel_fst (hG₂ : MemLp G 2) (hGm : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ ↦ ‖G p.1‖ ^ 2 * heatKernel r (p.1 - p.2)) (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, ‖G p.1‖ ^ 2 * heatKernel r (p.1 - p.2) ∂(volume.prod volume) =
        2 * Real.pi * ∫ ξ, ‖G ξ‖ ^ 2 := by
  have hq : Measurable fun p : ℝ × ℝ ↦ heatKernel r (p.1 - p.2) :=
    measurable_heatKernel.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  have hG2 := hG₂.integrable_norm_pow two_ne_zero
  have hinner : ∀ t : ℝ, ∫ u, ‖G t‖ ^ 2 * heatKernel r (t - u) = 2 * Real.pi * ‖G t‖ ^ 2 := by
    intro t
    rw [integral_const_mul, integral_sub_left_eq_self (heatKernel r), integral_heatKernel hr]
    ring
  have hint : Integrable (fun p : ℝ × ℝ ↦ ‖G p.1‖ ^ 2 * heatKernel r (p.1 - p.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))]
    refine ⟨ae_of_all _ fun t ↦ by
      dsimp only
      exact ((integrable_heatKernel hr).comp_sub_left t).const_mul _, ?_⟩
    refine (hG2.const_mul (2 * Real.pi)).congr (ae_of_all _ fun t ↦ ?_)
    simp only
    rw [← hinner t]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (heatKernel_nonneg _ _))]
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [hinner]
  rw [integral_const_mul]

private theorem integrable_norm_sq_mul_heatKernel_snd (hG₂ : MemLp G 2) (hGm : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ ↦ ‖G p.2‖ ^ 2 * heatKernel r (p.1 - p.2)) (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, ‖G p.2‖ ^ 2 * heatKernel r (p.1 - p.2) ∂(volume.prod volume) =
        2 * Real.pi * ∫ ξ, ‖G ξ‖ ^ 2 := by
  have hq : Measurable fun p : ℝ × ℝ ↦ heatKernel r (p.1 - p.2) :=
    measurable_heatKernel.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  have hG2 := hG₂.integrable_norm_pow two_ne_zero
  have hinner : ∀ u : ℝ, ∫ t, ‖G u‖ ^ 2 * heatKernel r (t - u) = 2 * Real.pi * ‖G u‖ ^ 2 := by
    intro u
    rw [integral_const_mul, integral_sub_right_eq_self (heatKernel r), integral_heatKernel hr]
    ring
  have hint : Integrable (fun p : ℝ × ℝ ↦ ‖G p.2‖ ^ 2 * heatKernel r (p.1 - p.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
    refine ⟨ae_of_all _ fun u ↦ by
      dsimp only
      exact ((integrable_heatKernel hr).comp_sub_right u).const_mul _, ?_⟩
    refine (hG2.const_mul (2 * Real.pi)).congr (ae_of_all _ fun u ↦ ?_)
    simp only
    rw [← hinner u]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (heatKernel_nonneg _ _))]
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  simp_rw [hinner]
  rw [integral_const_mul]

private theorem norm_sub_sq_mul (a b : ℂ) (q : ℝ) :
    ‖a - b‖ ^ 2 * q = ‖a‖ ^ 2 * q + ‖b‖ ^ 2 * q - 2 * ((a * conj b).re * q) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  ring

/-- The per-`r` slice of the key identity, as a real identity. -/
private theorem slice (hG₁ : Integrable G) (hG₂ : MemLp G 2) (hGm : Measurable G) {r : ℝ}
    (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ ↦ ‖G p.1 - G p.2‖ ^ 2 * heatKernel r (p.1 - p.2))
      (volume.prod volume) ∧
    ∫ τ, (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ * 2⁻¹ *
        ∫ p : ℝ × ℝ, ‖G p.1 - G p.2‖ ^ 2 * heatKernel r (p.1 - p.2) ∂(volume.prod volume) := by
  obtain ⟨hi1, hv1⟩ := integrable_norm_sq_mul_heatKernel_fst hG₂ hGm hr
  obtain ⟨hi2, hv2⟩ := integrable_norm_sq_mul_heatKernel_snd hG₂ hGm hr
  have hi3 : Integrable (fun p : ℝ × ℝ ↦ (G p.1 * conj (G p.2)).re * heatKernel r (p.1 - p.2))
      (volume.prod volume) := by
    refine (integrable_mul_conj_mul_heatKernel hG₁ hGm hr).re.congr (ae_of_all _ fun p ↦ ?_)
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal]
  have hpt : (fun p : ℝ × ℝ ↦ ‖G p.1 - G p.2‖ ^ 2 * heatKernel r (p.1 - p.2)) =
      fun p ↦ ‖G p.1‖ ^ 2 * heatKernel r (p.1 - p.2) + ‖G p.2‖ ^ 2 * heatKernel r (p.1 - p.2) -
        2 * ((G p.1 * conj (G p.2)).re * heatKernel r (p.1 - p.2)) := by
    funext p
    exact norm_sub_sq_mul _ _ _
  have hi12 : Integrable (fun p : ℝ × ℝ ↦ ‖G p.1‖ ^ 2 * heatKernel r (p.1 - p.2) +
      ‖G p.2‖ ^ 2 * heatKernel r (p.1 - p.2)) (volume.prod volume) := hi1.add hi2
  have hi3' : Integrable (fun p : ℝ × ℝ ↦
      2 * ((G p.1 * conj (G p.2)).re * heatKernel r (p.1 - p.2))) (volume.prod volume) :=
    hi3.const_mul 2
  refine ⟨hpt ▸ hi12.sub hi3', ?_⟩
  have hU := integrable_angInv_norm_sq hG₁ hG₂
  have hUe : Integrable fun τ ↦ Real.exp (-r * τ ^ 2) * ‖angInv G τ‖ ^ 2 :=
    hU.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg τ])
  have hsplit : (fun τ ↦ (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ ^ 2) =
      fun τ ↦ ‖angInv G τ‖ ^ 2 - Real.exp (-r * τ ^ 2) * ‖angInv G τ‖ ^ 2 := by
    funext τ
    ring
  rw [hsplit, integral_sub hU hUe, integral_angInv_norm_sq hG₁ hG₂,
    integral_gaussian_mul_angInv hG₁ hGm hr, hpt, integral_sub hi12 hi3',
    integral_add hi1 hi2, integral_const_mul, hv1, hv2]
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  field_simp
  ring

/-- The per-`r` slice of the key identity in `ℝ≥0∞`. -/
private theorem lintegral_slice (hG₁ : Integrable G) (hG₂ : MemLp G 2) (hGm : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ τ, ENNReal.ofReal (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ₑ ^ 2 =
      ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * 2⁻¹) *
        ∫⁻ p : ℝ × ℝ, ‖G p.1 - G p.2‖ₑ ^ 2 * ENNReal.ofReal (heatKernel r (p.1 - p.2))
          ∂(volume.prod volume) := by
  obtain ⟨hint, hval⟩ := slice hG₁ hG₂ hGm hr
  have hnn : ∀ τ : ℝ, 0 ≤ 1 - Real.exp (-r * τ ^ 2) := fun τ ↦ by
    have : Real.exp (-r * τ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg τ])
    linarith
  have hU := integrable_angInv_norm_sq hG₁ hG₂
  have hUe : Integrable fun τ ↦ (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ ^ 2 :=
    hU.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_of_nonneg (hnn τ)]
      linarith [Real.exp_pos (-r * τ ^ 2)])
  have hl : ∫⁻ τ, ENNReal.ofReal (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ₑ ^ 2 =
      ENNReal.ofReal (∫ τ, (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hUe
      (ae_of_all _ fun τ ↦ mul_nonneg (hnn τ) (sq_nonneg _))]
    refine lintegral_congr fun τ ↦ ?_
    rw [ENNReal.ofReal_mul (hnn τ), ofReal_norm_sq_eq_enorm_sq]
  rw [hl, hval, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun p ↦ mul_nonneg (sq_nonneg _) (heatKernel_nonneg _ _))]
  congr 1
  refine lintegral_congr fun p ↦ ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm_sq_eq_enorm_sq]

/-- Off the diagonal, the `r`-mixture of heat kernels is `2π` times the jump kernel. -/
private theorem ofReal_mul_lintegral_heatKernel {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {x : ℝ}
    (hx : x ≠ 0) :
    ENNReal.ofReal (σ / Real.Gamma (1 - σ)) * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) * ENNReal.ofReal (heatKernel r x) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (jumpKernel σ x) := by
  have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
  rw [ofReal_jumpKernel_eq h0 h1 hx, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  · congr 1
    field_simp
  · refine lintegral_congr fun r ↦ ?_
    rw [ENNReal.ofReal_mul' (heatKernel_nonneg _ _)]

/-- The key identity for a measurable representative. -/
private theorem key_of_measurable {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (hG₁ : Integrable G)
    (hG₂ : MemLp G 2) (hGm : Measurable G) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angInv G τ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * besselEnergy σ G := by
  have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
  set c : ℝ := σ / Real.Gamma (1 - σ) with hc
  have hc0 : 0 ≤ c := by positivity
  set K : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * 2⁻¹ with hK
  set H : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖G p.1 - G p.2‖ₑ ^ 2 with hH
  have hUm : Measurable fun τ ↦ ‖angInv G τ‖ₑ ^ 2 :=
    (continuous_angInv hG₁).measurable.eNorm.pow_const 2
  have hHm : Measurable H := by simp only [hH]; fun_prop
  have hHtop : ∀ p, H p ≠ ⊤ := fun p ↦ by simp [hH]
  have hqm : ∀ (f : ℝ × (ℝ × ℝ) → ℝ), Measurable f →
      Measurable fun z : ℝ × (ℝ × ℝ) ↦ heatKernel z.1 (f z) :=
    fun f hf ↦ measurable_heatKernel.comp (measurable_fst.prodMk hf)
  -- the Bernstein formula for the weight
  have hw : ∀ τ : ℝ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) = 1 + ENNReal.ofReal c *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
        ((1 - Real.exp (-(τ ^ 2 * r))) * Real.exp (-r) * r ^ (-1 - σ)) := by
    intro τ
    have hle : 1 ≤ (1 + τ ^ 2) ^ σ := Real.one_le_rpow (by nlinarith [sq_nonneg τ]) h0.le
    rw [lintegral_bernstein h0 h1 (sq_nonneg τ), ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one
        (mul_nonneg hc0 (mul_nonneg (div_nonneg hΓ.le h0.le) (by linarith)))]
    congr 1
    rw [hc]
    field_simp
    ring
  -- split off the `L²` part and swap the order of integration
  have hstep2 : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angInv G τ‖ₑ ^ 2 =
      (∫⁻ τ, ‖angInv G τ‖ₑ ^ 2) + ENNReal.ofReal c * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ τ,
        ENNReal.ofReal ((1 - Real.exp (-(τ ^ 2 * r))) * Real.exp (-r) * r ^ (-1 - σ)) *
          ‖angInv G τ‖ₑ ^ 2 := by
    have hpt : ∀ τ : ℝ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angInv G τ‖ₑ ^ 2 =
        ‖angInv G τ‖ₑ ^ 2 + ENNReal.ofReal c * ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
          ((1 - Real.exp (-(τ ^ 2 * r))) * Real.exp (-r) * r ^ (-1 - σ))) * ‖angInv G τ‖ₑ ^ 2) :=
      fun τ ↦ by rw [hw τ, add_mul, one_mul, mul_assoc (ENNReal.ofReal c)]
    rw [lintegral_congr hpt, lintegral_add_left hUm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    have hm : AEMeasurable (Function.uncurry fun (r τ : ℝ) ↦ ENNReal.ofReal
        ((1 - Real.exp (-(τ ^ 2 * r))) * Real.exp (-r) * r ^ (-1 - σ)) * ‖angInv G τ‖ₑ ^ 2)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      ((Measurable.ennreal_ofReal (by fun_prop)).mul (hUm.comp measurable_snd)).aemeasurable
    rw [lintegral_lintegral_swap hm]
    refine lintegral_congr fun τ ↦ ?_
    rw [lintegral_mul_const' _ _ (by simp)]
  -- the slices
  have hstep4 : EqOn (fun r : ℝ ↦ ∫⁻ τ, ENNReal.ofReal
        ((1 - Real.exp (-(τ ^ 2 * r))) * Real.exp (-r) * r ^ (-1 - σ)) * ‖angInv G τ‖ₑ ^ 2)
      (fun r ↦ ENNReal.ofReal K * ∫⁻ p, ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) *
        ENNReal.ofReal (heatKernel r (p.1 - p.2)) * H p ∂(volume.prod volume)) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    have he : 0 ≤ Real.exp (-r) * r ^ (-1 - σ) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr'.le _)
    simp only
    have h1 : ∫⁻ τ, ENNReal.ofReal
        ((1 - Real.exp (-(τ ^ 2 * r))) * Real.exp (-r) * r ^ (-1 - σ)) * ‖angInv G τ‖ₑ ^ 2 =
        ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) *
          ∫⁻ τ, ENNReal.ofReal (1 - Real.exp (-r * τ ^ 2)) * ‖angInv G τ‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun τ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul he, show -(τ ^ 2 * r) = -r * τ ^ 2 by ring]
      ring_nf
    rw [h1, lintegral_slice hG₁ hG₂ hGm hr', mul_left_comm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun p ↦ ?_
    simp only [hH]
    ring
  -- Tonelli in `r` and the jump kernel
  have hstep5 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal K * ∫⁻ p,
        ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) *
          ENNReal.ofReal (heatKernel r (p.1 - p.2)) * H p ∂(volume.prod volume) =
      ENNReal.ofReal K * ∫⁻ p, (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) *
          ENNReal.ofReal (heatKernel r (p.1 - p.2))) * H p ∂(volume.prod volume) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hm : AEMeasurable (Function.uncurry fun (r : ℝ) (p : ℝ × ℝ) ↦
        ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) *
          ENNReal.ofReal (heatKernel r (p.1 - p.2)) * H p)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
      refine (((Measurable.ennreal_ofReal (by fun_prop)).mul
        (hqm (fun z ↦ z.2.1 - z.2.2) (by fun_prop)).ennreal_ofReal).mul
          (hHm.comp measurable_snd)).aemeasurable
    rw [lintegral_lintegral_swap hm]
    refine lintegral_congr fun p ↦ ?_
    rw [lintegral_mul_const' _ _ (hHtop p)]
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p ∈ {p : ℝ × ℝ | p.1 - p.2 ≠ 0} := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 ≠ 0} :=
      (measurable_fst.sub measurable_snd) (measurableSet_singleton (0 : ℝ)).compl
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
    refine ae_of_all _ fun t ↦ ?_
    filter_upwards [Measure.ae_ne volume t] with u hu
    exact sub_ne_zero.mpr (Ne.symm hu)
  have hstep6 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal c * ((∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ)) *
          ENNReal.ofReal (heatKernel r (p.1 - p.2))) * H p)) =ᵐ[volume.prod volume]
      fun p ↦ ENNReal.ofReal (2 * Real.pi) * (H p * ENNReal.ofReal (jumpKernel σ (p.1 - p.2))) := by
    filter_upwards [hdiag] with p hp
    rw [← mul_assoc, ofReal_mul_lintegral_heatKernel h0 h1 hp]
    ring
  -- Plancherel
  have hplanch : ∫⁻ τ, ‖angInv G τ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
    rw [lintegral_enorm_sq_eq_ofReal_integral hG₂, ← ENNReal.ofReal_mul (by positivity),
      ← integral_angInv_norm_sq hG₁ hG₂, ofReal_integral_eq_lintegral_ofReal
        (integrable_angInv_norm_sq hG₁ hG₂) (ae_of_all _ fun _ ↦ by positivity)]
    simp_rw [ofReal_norm_sq_eq_enorm_sq]
  -- assembly
  rw [hstep2, setLIntegral_congr_fun measurableSet_Ioi hstep4, hstep5, hplanch, besselEnergy,
    mul_add]
  congr 1
  have hJm : AEMeasurable (fun p : ℝ × ℝ ↦ H p * ENNReal.ofReal (jumpKernel σ (p.1 - p.2)))
      (volume.prod volume) :=
    (hHm.mul ((measurable_jumpKernel σ).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
      ).aemeasurable
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr_ae hstep6,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod (fun p : ℝ × ℝ ↦ H p * ENNReal.ofReal (jumpKernel σ (p.1 - p.2))) hJm]
  have hconst : ENNReal.ofReal K * ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * 2⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hK]
    field_simp
  rw [← mul_assoc, hconst, mul_assoc]

end KeyIdentity

/-- A2. The key identity: the weighted norm of the inverse transform is the Bessel energy. -/
theorem lintegral_weight_eq_besselEnergy {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {G : ℝ → ℂ}
    (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) *
        ‖(2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * besselEnergy σ G := by
  set G' := hG₁.aestronglyMeasurable.mk G with hG'
  have hGG' : G =ᵐ[volume] G' := hG₁.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable G' := hG₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h1' : Integrable G' := hG₁.congr hGG'
  have h2' : MemLp G' 2 := hG₂.ae_eq hGG'
  have hinv : ∀ τ : ℝ, ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ∫ ξ, G' ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := fun τ ↦
    integral_congr_ae (by filter_upwards [hGG'] with ξ hξ; rw [hξ])
  have hen : besselEnergy σ G = besselEnergy σ G' := by
    unfold besselEnergy
    congr 1
    · exact lintegral_congr_ae (by filter_upwards [hGG'] with ξ hξ; rw [hξ])
    · congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hGG'] with t ht
      refine lintegral_congr_ae ?_
      filter_upwards [hGG'] with u hu
      rw [ht, hu]
  simp_rw [hinv]
  rw [hen]
  exact key_of_measurable h0 h1 h1' h2' hm

/-! ## Corollaries -/

private theorem measurable_weight_mul_norm_sq {σ : ℝ} {G : ℝ → ℂ} (hG₁ : Integrable G) :
    Measurable fun τ : ℝ ↦ (1 + τ ^ 2) ^ σ *
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 :=
  (by fun_prop : Measurable fun τ : ℝ ↦ (1 + τ ^ 2) ^ σ).mul
    ((continuous_const.mul (continuous_integral_mul_cexp_neg hG₁)).norm.pow 2).measurable

private theorem lintegral_ofReal_weight_mul_norm_sq {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1)
    {G : ℝ → ℂ} (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ *
        ‖(2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * besselEnergy σ G := by
  rw [← lintegral_weight_eq_besselEnergy h0 h1 hG₁ hG₂]
  refine lintegral_congr fun τ ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm_sq_eq_enorm_sq]

/-- A2. With finite energy, the weighted square of the inverse transform is integrable. -/
theorem integrable_weight_mul_norm_sq_of_besselEnergy_ne_top {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1)
    {G : ℝ → ℂ} (hG₁ : Integrable G) (hG₂ : MemLp G 2) (hE : besselEnergy σ G ≠ ⊤) :
    Integrable fun τ : ℝ ↦ (1 + τ ^ 2) ^ σ *
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 := by
  refine ⟨(measurable_weight_mul_norm_sq hG₁).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun τ ↦ by positivity),
    lintegral_ofReal_weight_mul_norm_sq h0 h1 hG₁ hG₂]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.lt_top

/-- A2. The key identity as a real identity, for finite energy:
`∫ (1 + τ²)^σ |U τ|² = (2π)⁻¹ 𝓔(G)`. -/
theorem integral_weight_mul_norm_sq_eq_besselEnergy {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1)
    {G : ℝ → ℂ} (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    ∫ τ : ℝ, (1 + τ ^ 2) ^ σ *
        ‖(2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 =
      (2 * Real.pi)⁻¹ * (besselEnergy σ G).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ ↦ by positivity)
    (measurable_weight_mul_norm_sq hG₁).aestronglyMeasurable,
    lintegral_ofReal_weight_mul_norm_sq h0 h1 hG₁ hG₂, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

private theorem le_half_mul_add_inv {w a : ℝ} (hw : 0 < w) : a ≤ 2⁻¹ * (w * a ^ 2 + w⁻¹) := by
  have h : 0 ≤ w⁻¹ * (w * a - 1) ^ 2 := by positivity
  have h2 : w⁻¹ * (w * a - 1) ^ 2 = w * a ^ 2 - 2 * a + w⁻¹ := by
    field_simp
    ring
  linarith

/-- A2. For `1/2 < σ < 1` and finite energy, the inverse transform `U_G` is integrable. -/
theorem integrable_fourierInv_angular_of_besselEnergy_ne_top {σ : ℝ} (h0 : 1 / 2 < σ)
    (h1 : σ < 1) {G : ℝ → ℂ} (hG₁ : Integrable G) (hG₂ : MemLp G 2)
    (hE : besselEnergy σ G ≠ ⊤) :
    Integrable fun τ : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
  have hw := integrable_weight_mul_norm_sq_of_besselEnergy_ne_top (by linarith) h1 hG₁ hG₂ hE
  have hinv := integrable_inv_one_add_sq_rpow h0
  refine ((hw.add hinv).const_mul 2⁻¹).mono'
    (continuous_const.mul (continuous_integral_mul_cexp_neg hG₁)).aestronglyMeasurable
    (ae_of_all _ fun τ ↦ ?_)
  simp only [Pi.add_apply]
  exact le_half_mul_add_inv (by positivity)

/-- A2. Transform of the inverse transform in the angular convention: if `G` is integrable and
continuous and `U τ = (2π)⁻¹ ∫ G ξ e^{-iξτ} dξ` is integrable, then `∫ U τ e^{iξτ} dτ = G ξ`. -/
theorem integral_fourierInv_angular_mul_cexp {G : ℝ → ℂ} (hG₁ : Integrable G)
    (hGc : Continuous G)
    (hU : Integrable fun τ : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)) (ξ : ℝ) :
    ∫ τ, ((2 * Real.pi : ℂ)⁻¹ * ∫ η, G η * Complex.exp (↑(-(η * τ)) * Complex.I)) *
      Complex.exp (↑(ξ * τ) * Complex.I) = G ξ := by
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  have hrefl : ∀ ζ : ℝ, ∫ σ, G (-σ) * Complex.exp (↑(ζ * σ) * Complex.I) =
      ∫ η, G η * Complex.exp (↑(-(η * ζ)) * Complex.I) := by
    intro ζ
    rw [← integral_neg_eq_self (fun η : ℝ ↦ G η * Complex.exp (↑(-(η * ζ)) * Complex.I))]
    refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
    simp only
    rw [show -(-σ * ζ) = ζ * σ by ring]
  have hĝ : Integrable fun ζ : ℝ ↦ ∫ σ, G (-σ) * Complex.exp (↑(ζ * σ) * Complex.I) := by
    simp_rw [hrefl]
    refine (hU.const_mul (2 * Real.pi : ℂ)).congr (ae_of_all _ fun τ ↦ ?_)
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  have h := fourierInv_angular hG₁.comp_neg (hGc.comp continuous_neg) hĝ (-ξ)
  simp_rw [hrefl] at h
  simp only [neg_neg, mul_neg] at h
  have hfun : ∀ τ : ℝ, ((2 * Real.pi : ℂ)⁻¹ * ∫ η, G η * Complex.exp (↑(-(η * τ)) * Complex.I)) *
      Complex.exp (↑(ξ * τ) * Complex.I) = (2 * Real.pi : ℂ)⁻¹ *
        ((∫ η, G η * Complex.exp (↑(-(η * τ)) * Complex.I)) *
          Complex.exp (↑(τ * ξ) * Complex.I)) := fun τ ↦ by
    rw [mul_comm ξ τ, mul_assoc]
  simp_rw [hfun]
  rw [integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- A2. For `1/2 < σ < 1`, continuous `G ∈ L¹ ∩ L²` of finite energy is the transform of its
inverse transform: `∫ U_G τ e^{iξτ} dτ = G ξ`. -/
theorem integral_fourierInv_angular_mul_cexp_of_besselEnergy_ne_top {σ : ℝ} (h0 : 1 / 2 < σ)
    (h1 : σ < 1) {G : ℝ → ℂ} (hG₁ : Integrable G) (hG₂ : MemLp G 2) (hGc : Continuous G)
    (hE : besselEnergy σ G ≠ ⊤) (ξ : ℝ) :
    ∫ τ, ((2 * Real.pi : ℂ)⁻¹ * ∫ η, G η * Complex.exp (↑(-(η * τ)) * Complex.I)) *
      Complex.exp (↑(ξ * τ) * Complex.I) = G ξ :=
  integral_fourierInv_angular_mul_cexp hG₁ hGc
    (integrable_fourierInv_angular_of_besselEnergy_ne_top h0 h1 hG₁ hG₂ hE) ξ

end RiemannMasullo
