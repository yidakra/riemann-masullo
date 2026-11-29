module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselEnergy

/-!
# The algebra of the Bessel energy (chunk A3)

For `1/2 < σ < 1` the Bessel energy `𝓔 F = ∫ |F|² + ½ ∫∫ |F t - F u|² J(t - u)` of
`besselEnergy` is a Dirichlet form. This file proves the facts about it that the interpolation
argument uses:

* the jump measure `jumpMeasure σ = J(t - u) dt du`, and `besselEnergy_eq`, which writes the jump
  part as one integral against it;
* `besselEnergy_add_le`, `besselEnergy_const_mul`, the contractions `besselEnergy_norm_le` and
  the lattice inequality `besselEnergy_min_add_max_le`;
* the polarisation identity `lintegral_enorm_add_sq_toReal` in any `L²`, the real bilinear form
  `besselForm` and `besselEnergy_add_toReal`;
* the multiplier lemma `besselEnergy_mul_lt_top` and `eq_zero_of_besselEnergy_eq_zero`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped ENNReal

namespace RiemannMasullo

/-! ## Elementary facts about the kernels -/

section Kernel

variable {σ : ℝ}

/-- `τ ↦ ((1 + τ²)^σ)⁻¹` is continuous. -/
theorem continuous_inv_one_add_sq_rpow (σ : ℝ) :
    Continuous fun τ : ℝ ↦ ((1 + τ ^ 2) ^ σ)⁻¹ :=
  ((continuous_const.add (continuous_pow 2)).rpow_const fun τ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne').inv₀
    fun τ ↦ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + τ ^ 2) _).ne'

end Kernel

/-! ## The jump measure -/

/-- The jump measure `J(t - u) dt du` on the plane. -/
noncomputable def jumpMeasure (σ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (jumpKernel σ (p.1 - p.2))

private theorem measurable_jumpDensity (σ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (jumpKernel σ (p.1 - p.2)) :=
  ((measurable_jumpKernel σ).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

/-- Integrals against the jump measure are iterated integrals against `J(t - u)`. -/
theorem lintegral_jumpMeasure (σ : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂jumpMeasure σ =
      ∫⁻ t, ∫⁻ u, f (t, u) * ENNReal.ofReal (jumpKernel σ (t - u)) := by
  rw [jumpMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_jumpDensity σ) hf,
    Measure.volume_eq_prod, lintegral_prod _ ((measurable_jumpDensity σ).mul hf).aemeasurable]
  exact lintegral_congr fun t ↦ lintegral_congr fun u ↦ mul_comm _ _

/-- The jump measure is s-finite. -/
instance (σ : ℝ) : SFinite (jumpMeasure σ) := by
  unfold jumpMeasure
  infer_instance

/-- The Bessel energy with its jump part written against the jump measure. -/
theorem besselEnergy_eq (σ : ℝ) {F : ℝ → ℂ} (hF : Measurable F) :
    besselEnergy σ F =
      (∫⁻ ξ, ‖F ξ‖ₑ ^ 2) + 2⁻¹ * ∫⁻ p, ‖F p.1 - F p.2‖ₑ ^ 2 ∂jumpMeasure σ := by
  rw [besselEnergy, lintegral_jumpMeasure σ (by fun_prop)]

/-- `∫⁻ g(u) (t - u)² dν = (∫⁻ g) · ∫⁻ x² J`. -/
theorem lintegral_mul_sq_jumpMeasure_snd (σ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.2 * ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂jumpMeasure σ =
      (∫⁻ u, g u) * ∫⁻ x, ENNReal.ofReal (x ^ 2 * jumpKernel σ x) := by
  have hJ := measurable_jumpKernel σ
  rw [lintegral_jumpMeasure σ (by fun_prop), lintegral_lintegral_swap (by
    exact (((hg.comp measurable_snd).mul (by fun_prop)).mul
      (measurable_jumpDensity σ)).aemeasurable), ← lintegral_mul_const _ hg]
  refine lintegral_congr fun u ↦ ?_
  have h (t : ℝ) : g u * ENNReal.ofReal ((t - u) ^ 2) * ENNReal.ofReal (jumpKernel σ (t - u)) =
      g u * ENNReal.ofReal ((t - u) ^ 2 * jumpKernel σ (t - u)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  simp only [h]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (x ^ 2 * jumpKernel σ x)) u]

/-- `∫⁻ g(t) (t - u)² dν = (∫⁻ g) · ∫⁻ x² J`. -/
theorem lintegral_mul_sq_jumpMeasure_fst (σ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.1 * ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂jumpMeasure σ =
      (∫⁻ t, g t) * ∫⁻ x, ENNReal.ofReal (x ^ 2 * jumpKernel σ x) := by
  have hJ := measurable_jumpKernel σ
  rw [lintegral_jumpMeasure σ (by fun_prop), ← lintegral_mul_const _ hg]
  refine lintegral_congr fun t ↦ ?_
  have h (u : ℝ) : g t * ENNReal.ofReal ((t - u) ^ 2) * ENNReal.ofReal (jumpKernel σ (t - u)) =
      g t * ENNReal.ofReal ((t - u) ^ 2 * jumpKernel σ (t - u)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  simp only [h]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_sub_left_eq_self (fun x ↦ ENNReal.ofReal (x ^ 2 * jumpKernel σ x)) t]

/-! ## Energy algebra -/

section Algebra

/-- The squared extended norm is `ofReal` of the squared norm. -/
theorem enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The squared extended norm of the difference of two real numbers. -/
theorem enorm_ofReal_sub_sq (x y : ℝ) :
    ‖(x : ℂ) - (y : ℂ)‖ₑ ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := by
  rw [enorm_sq_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `|a + b|² ≤ 2|a|² + 2|b|²` in `ℝ≥0∞`. -/
theorem enorm_add_sq_le (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h' : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The Bessel energy of a sum is at most twice the sum of the energies. -/
theorem besselEnergy_add_le (σ : ℝ) {F G : ℝ → ℂ} (hF : Measurable F) (hG : Measurable G) :
    besselEnergy σ (fun ξ ↦ F ξ + G ξ) ≤ 2 * besselEnergy σ F + 2 * besselEnergy σ G := by
  rw [besselEnergy_eq σ (by fun_prop), besselEnergy_eq σ hF, besselEnergy_eq σ hG]
  have h1 : ∫⁻ ξ, ‖F ξ + G ξ‖ₑ ^ 2 ≤ 2 * (∫⁻ ξ, ‖F ξ‖ₑ ^ 2) + 2 * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    exact lintegral_mono fun ξ ↦ enorm_add_sq_le _ _
  have h2 : ∫⁻ p, ‖F p.1 + G p.1 - (F p.2 + G p.2)‖ₑ ^ 2 ∂jumpMeasure σ ≤
      2 * (∫⁻ p, ‖F p.1 - F p.2‖ₑ ^ 2 ∂jumpMeasure σ) +
        2 * ∫⁻ p, ‖G p.1 - G p.2‖ₑ ^ 2 ∂jumpMeasure σ := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    refine lintegral_mono fun p ↦ ?_
    rw [show F p.1 + G p.1 - (F p.2 + G p.2) = (F p.1 - F p.2) + (G p.1 - G p.2) by ring]
    exact enorm_add_sq_le _ _
  calc _ ≤ (2 * (∫⁻ ξ, ‖F ξ‖ₑ ^ 2) + 2 * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2) + 2⁻¹ *
        (2 * (∫⁻ p, ‖F p.1 - F p.2‖ₑ ^ 2 ∂jumpMeasure σ) +
          2 * ∫⁻ p, ‖G p.1 - G p.2‖ₑ ^ 2 ∂jumpMeasure σ) := by gcongr
    _ = _ := by ring

/-- The Bessel energy is homogeneous of degree two. -/
theorem besselEnergy_const_mul (σ : ℝ) (a : ℂ) (F : ℝ → ℂ) :
    besselEnergy σ (fun ξ ↦ a * F ξ) = ‖a‖ₑ ^ 2 * besselEnergy σ F := by
  have ha : ‖a‖ₑ ^ 2 ≠ ∞ := by simp
  have e1 (ξ : ℝ) : ‖a * F ξ‖ₑ ^ 2 = ‖a‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2 := by rw [eNorm_mul, mul_pow]
  have e2 (t u : ℝ) : ‖a * F t - a * F u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel σ (t - u)) =
      ‖a‖ₑ ^ 2 * (‖F t - F u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel σ (t - u))) := by
    rw [← mul_sub, eNorm_mul, mul_pow, mul_assoc]
  simp only [besselEnergy, e1, e2]
  simp only [lintegral_const_mul' _ _ ha]
  ring

/-- Contraction by the modulus: `𝓔 |F| ≤ 𝓔 F`. -/
theorem besselEnergy_norm_le (σ : ℝ) (F : ℝ → ℂ) :
    besselEnergy σ (fun ξ ↦ (‖F ξ‖ : ℂ)) ≤ besselEnergy σ F := by
  unfold besselEnergy
  have e1 (ξ : ℝ) : ‖((‖F ξ‖ : ℝ) : ℂ)‖ₑ ^ 2 = ‖F ξ‖ₑ ^ 2 := by
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
  have e2 (t u : ℝ) : ‖((‖F t‖ : ℝ) : ℂ) - ((‖F u‖ : ℝ) : ℂ)‖ₑ ^ 2 ≤ ‖F t - F u‖ₑ ^ 2 := by
    rw [enorm_ofReal_sub_sq, enorm_sq_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  simp only [e1]
  gcongr with t u
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

/-- The pointwise lattice inequality behind `besselEnergy_min_add_max_le`. -/
theorem min_max_sub_sq_le (a b c d : ℝ) :
    (min a b - min c d) ^ 2 + (max a b - max c d) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by
  rcases le_total a b with h₁ | h₁ <;> rcases le_total c d with h₂ | h₂ <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h₁, h₂] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- The lattice inequality: `𝓔(min F G) + 𝓔(max F G) ≤ 𝓔 F + 𝓔 G` for real `F` and `G`.
Where `F - G` changes sign between `t` and `u` the jump term falls short by
`-2 (F t - G t)(F u - G u) ≥ 0`, so this is not an equality. -/
theorem besselEnergy_min_add_max_le (σ : ℝ) {F G : ℝ → ℝ} (hF : Measurable F)
    (hG : Measurable G) :
    besselEnergy σ (fun ξ ↦ ((min (F ξ) (G ξ) : ℝ) : ℂ)) +
        besselEnergy σ (fun ξ ↦ ((max (F ξ) (G ξ) : ℝ) : ℂ)) ≤
      besselEnergy σ (fun ξ ↦ (F ξ : ℂ)) + besselEnergy σ (fun ξ ↦ (G ξ : ℂ)) := by
  have mF : Measurable fun ξ ↦ (F ξ : ℂ) := Complex.measurable_ofReal.comp hF
  have mG : Measurable fun ξ ↦ (G ξ : ℂ) := Complex.measurable_ofReal.comp hG
  have mm : Measurable fun ξ ↦ ((min (F ξ) (G ξ) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hF.min hG)
  have mM : Measurable fun ξ ↦ ((max (F ξ) (G ξ) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hF.max hG)
  rw [besselEnergy_eq σ mF, besselEnergy_eq σ mG, besselEnergy_eq σ mm, besselEnergy_eq σ mM]
  have sq (x : ℝ) : ‖(x : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    rw [enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : (∫⁻ ξ, ‖((min (F ξ) (G ξ) : ℝ) : ℂ)‖ₑ ^ 2) +
      ∫⁻ ξ, ‖((max (F ξ) (G ξ) : ℝ) : ℂ)‖ₑ ^ 2 =
        (∫⁻ ξ, ‖(F ξ : ℂ)‖ₑ ^ 2) + ∫⁻ ξ, ‖(G ξ : ℂ)‖ₑ ^ 2 := by
    rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun ξ ↦ ?_
    simp only [sq]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    rcases le_total (F ξ) (G ξ) with h | h <;> simp [h, add_comm]
  have h2 : (∫⁻ p, ‖((min (F p.1) (G p.1) : ℝ) : ℂ) - ((min (F p.2) (G p.2) : ℝ) : ℂ)‖ₑ ^ 2
        ∂jumpMeasure σ) +
      ∫⁻ p, ‖((max (F p.1) (G p.1) : ℝ) : ℂ) - ((max (F p.2) (G p.2) : ℝ) : ℂ)‖ₑ ^ 2
        ∂jumpMeasure σ ≤
      (∫⁻ p, ‖(F p.1 : ℂ) - (F p.2 : ℂ)‖ₑ ^ 2 ∂jumpMeasure σ) +
        ∫⁻ p, ‖(G p.1 : ℂ) - (G p.2 : ℂ)‖ₑ ^ 2 ∂jumpMeasure σ := by
    rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine lintegral_mono fun p ↦ ?_
    simp only [enorm_ofReal_sub_sq]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (min_max_sub_sq_le _ _ _ _)
  calc _ = ((∫⁻ ξ, ‖((min (F ξ) (G ξ) : ℝ) : ℂ)‖ₑ ^ 2) +
        ∫⁻ ξ, ‖((max (F ξ) (G ξ) : ℝ) : ℂ)‖ₑ ^ 2) + 2⁻¹ *
        ((∫⁻ p, ‖((min (F p.1) (G p.1) : ℝ) : ℂ) - ((min (F p.2) (G p.2) : ℝ) : ℂ)‖ₑ ^ 2
          ∂jumpMeasure σ) +
        ∫⁻ p, ‖((max (F p.1) (G p.1) : ℝ) : ℂ) - ((max (F p.2) (G p.2) : ℝ) : ℂ)‖ₑ ^ 2
          ∂jumpMeasure σ) := by ring
    _ ≤ ((∫⁻ ξ, ‖(F ξ : ℂ)‖ₑ ^ 2) + ∫⁻ ξ, ‖(G ξ : ℂ)‖ₑ ^ 2) + 2⁻¹ *
        ((∫⁻ p, ‖(F p.1 : ℂ) - (F p.2 : ℂ)‖ₑ ^ 2 ∂jumpMeasure σ) +
        ∫⁻ p, ‖(G p.1 : ℂ) - (G p.2 : ℂ)‖ₑ ^ 2 ∂jumpMeasure σ) := by
      rw [h1]; gcongr
    _ = _ := by ring

/-- A function of zero energy that is continuous vanishes. -/
theorem eq_zero_of_besselEnergy_eq_zero (σ : ℝ) {D : ℝ → ℂ} (hD : Continuous D)
    (h : besselEnergy σ D = 0) : D = 0 := by
  have h1 : ∫⁻ ξ, ‖D ξ‖ₑ ^ 2 ≤ besselEnergy σ D := le_self_add
  have h2 : ∫⁻ ξ, ‖D ξ‖ₑ ^ 2 = 0 := nonpos_iff_eq_zero.mp (h ▸ h1)
  rw [lintegral_eq_zero_iff (by fun_prop)] at h2
  have h3 : D =ᵐ[volume] 0 := h2.mono fun ξ hξ ↦ by simpa using hξ
  exact (hD.ae_eq_iff_eq volume continuous_const).mp h3

/-- Finite energy means that both parts of the energy are finite. -/
theorem besselEnergy_lt_top_iff (σ : ℝ) {F : ℝ → ℂ} (hF : Measurable F) :
    besselEnergy σ F < ∞ ↔ (∫⁻ ξ, ‖F ξ‖ₑ ^ 2) < ∞ ∧
      ∫⁻ p, ‖F p.1 - F p.2‖ₑ ^ 2 ∂jumpMeasure σ < ∞ := by
  rw [besselEnergy_eq σ hF, ENNReal.add_lt_top]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top (by simp) h⟩
  exact ENNReal.lt_top_of_mul_ne_top_right h.ne (by simp)

/-- **Multiplier lemma.** Multiplication by a bounded Lipschitz function preserves finite
energy; the Lipschitz part only uses `∫ x² J < ∞`. -/
theorem besselEnergy_mul_lt_top {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {F m : ℝ → ℂ}
    (hF : Measurable F) (hm : Measurable m) (hE : besselEnergy σ F < ∞) {H L : ℝ}
    (hmH : ∀ ξ, ‖m ξ‖ ≤ H) (hmL : ∀ t u, ‖m t - m u‖ ≤ L * |t - u|) :
    besselEnergy σ (fun ξ ↦ m ξ * F ξ) < ∞ := by
  obtain ⟨hL2, hJ2⟩ := (besselEnergy_lt_top_iff σ hF).mp hE
  have hpt1 (ξ : ℝ) : ‖m ξ * F ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (H ^ 2) * ‖F ξ‖ₑ ^ 2 := by
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmH ξ) 2) (sq_nonneg _)
  have hpt2 (p : ℝ × ℝ) : ‖m p.1 * F p.1 - m p.2 * F p.2‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * H ^ 2) * ‖F p.1 - F p.2‖ₑ ^ 2 +
        ENNReal.ofReal (2 * L ^ 2) * (‖F p.2‖ₑ ^ 2 * ENNReal.ofReal ((p.1 - p.2) ^ 2)) := by
    simp only [enorm_sq_eq_ofReal]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : m p.1 * F p.1 - m p.2 * F p.2 =
        m p.1 * (F p.1 - F p.2) + (m p.1 - m p.2) * F p.2 := by ring
    have hb : ‖m p.1 * F p.1 - m p.2 * F p.2‖ ≤
        H * ‖F p.1 - F p.2‖ + L * |p.1 - p.2| * ‖F p.2‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      · exact mul_le_mul_of_nonneg_right (hmH _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hmL _ _) (norm_nonneg _)
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hsq : (H * ‖F p.1 - F p.2‖ + L * |p.1 - p.2| * ‖F p.2‖) ^ 2 ≤
        2 * H ^ 2 * ‖F p.1 - F p.2‖ ^ 2 + 2 * L ^ 2 * (‖F p.2‖ ^ 2 * (p.1 - p.2) ^ 2) := by
      have hb' : (L * |p.1 - p.2| * ‖F p.2‖) ^ 2 = L ^ 2 * (‖F p.2‖ ^ 2 * (p.1 - p.2) ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]
        ring
      have he : (H * ‖F p.1 - F p.2‖ + L * |p.1 - p.2| * ‖F p.2‖) ^ 2 =
          2 * H ^ 2 * ‖F p.1 - F p.2‖ ^ 2 + 2 * (L * |p.1 - p.2| * ‖F p.2‖) ^ 2 -
            (H * ‖F p.1 - F p.2‖ - L * |p.1 - p.2| * ‖F p.2‖) ^ 2 := by ring
      rw [he, hb']
      nlinarith [sq_nonneg (H * ‖F p.1 - F p.2‖ - L * |p.1 - p.2| * ‖F p.2‖)]
    linarith
  rw [besselEnergy_lt_top_iff σ (F := fun ξ ↦ m ξ * F ξ) (hm.mul hF)]
  refine ⟨?_, ?_⟩
  · calc ∫⁻ ξ, ‖m ξ * F ξ‖ₑ ^ 2 ≤ ∫⁻ ξ, ENNReal.ofReal (H ^ 2) * ‖F ξ‖ₑ ^ 2 :=
          lintegral_mono hpt1
      _ = ENNReal.ofReal (H ^ 2) * ∫⁻ ξ, ‖F ξ‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL2
  · calc _ ≤ ∫⁻ p, (ENNReal.ofReal (2 * H ^ 2) * ‖F p.1 - F p.2‖ₑ ^ 2 +
          ENNReal.ofReal (2 * L ^ 2) * (‖F p.2‖ₑ ^ 2 * ENNReal.ofReal ((p.1 - p.2) ^ 2)))
            ∂jumpMeasure σ := lintegral_mono hpt2
      _ = ENNReal.ofReal (2 * H ^ 2) * (∫⁻ p, ‖F p.1 - F p.2‖ₑ ^ 2 ∂jumpMeasure σ) +
          ENNReal.ofReal (2 * L ^ 2) * ((∫⁻ u, ‖F u‖ₑ ^ 2) *
            ∫⁻ x, ENNReal.ofReal (x ^ 2 * jumpKernel σ x)) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_sq_jumpMeasure_snd σ (g := fun u ↦ ‖F u‖ₑ ^ 2) (by fun_prop)]
      _ < ∞ := by
          have hC := (integrable_sq_mul_jumpKernel h0 h1).lintegral_lt_top
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ2,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hL2 hC)⟩

end Algebra

/-! ## Polarisation and the bilinear form -/

section Polarization

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A function with finite `∫⁻ ‖f‖ₑ²` has integrable squared norm. -/
theorem integrable_norm_sq_of_lintegral_lt_top {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hf2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  refine ⟨hf.norm.pow 2, ?_⟩
  simpa [HasFiniteIntegral, eNorm_pow, eNorm_norm] using hf2

/-- `(∫⁻ ‖f‖ₑ²).toReal = ∫ ‖f‖²`. -/
theorem toReal_lintegral_enorm_sq {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ).toReal = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hf.norm.pow 2)]
  simp only [enorm_sq_eq_ofReal]

/-- **Polarisation in `L²`.** For square-integrable `f` and `g`,
`∫ |f + g|² = ∫ |f|² + 2 ∫ Re (f ḡ) + ∫ |g|²`, with every term finite. -/
theorem lintegral_enorm_add_sq_toReal {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hf2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞)
    (hg2 : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ < ∞) :
    Integrable (fun x ↦ (f x * starRingEnd ℂ (g x)).re) μ ∧
      ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ < ∞ ∧
      (∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ).toReal = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ).toReal +
        2 * ∫ x, (f x * starRingEnd ℂ (g x)).re ∂μ + (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ).toReal := by
  have hfi := integrable_norm_sq_of_lintegral_lt_top hf hf2
  have hgi := integrable_norm_sq_of_lintegral_lt_top hg hg2
  have hcm : AEStronglyMeasurable (fun x ↦ (f x * starRingEnd ℂ (g x)).re) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable
      (hf.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg))
  have hci : Integrable (fun x ↦ (f x * starRingEnd ℂ (g x)).re) μ := by
    refine (hfi.add hgi).mono' hcm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    show ‖f x‖ * ‖g x‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x)]
  have hpt (x : X) : ‖f x + g x‖ ^ 2 =
      ‖f x‖ ^ 2 + 2 * (f x * starRingEnd ℂ (g x)).re + ‖g x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    ring
  have i1 : Integrable (fun x ↦ ‖f x‖ ^ 2 + 2 * (f x * starRingEnd ℂ (g x)).re) μ :=
    hfi.add (hci.const_mul 2)
  have i2 : Integrable (fun x ↦ 2 * (f x * starRingEnd ℂ (g x)).re) μ := hci.const_mul 2
  have hsi : Integrable (fun x ↦ ‖f x + g x‖ ^ 2) μ := by
    simp_rw [hpt]
    exact i1.add hgi
  have hfin : ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ < ∞ := by
    simp_rw [enorm_sq_eq_ofReal]
    exact hsi.lintegral_lt_top
  refine ⟨hci, hfin, ?_⟩
  rw [toReal_lintegral_enorm_sq (f := fun x ↦ f x + g x) (hf.add hg),
    toReal_lintegral_enorm_sq hf, toReal_lintegral_enorm_sq hg]
  simp_rw [hpt]
  rw [integral_add i1 hgi, integral_add hfi i2, integral_const_mul]

end Polarization

/-- The real bilinear form of the Bessel energy. -/
noncomputable def besselForm (σ : ℝ) (F G : ℝ → ℂ) : ℝ :=
  (∫ ξ, (F ξ * starRingEnd ℂ (G ξ)).re) +
    2⁻¹ * ∫ p, ((F p.1 - F p.2) * starRingEnd ℂ (G p.1 - G p.2)).re ∂jumpMeasure σ

/-- `𝓔(F + G) = 𝓔 F + 2 B(F, G) + 𝓔 G` when `F` and `G` have finite energy. -/
theorem besselEnergy_add_toReal (σ : ℝ) {F G : ℝ → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFE : besselEnergy σ F < ∞) (hGE : besselEnergy σ G < ∞) :
    besselEnergy σ (fun ξ ↦ F ξ + G ξ) < ∞ ∧
      (besselEnergy σ (fun ξ ↦ F ξ + G ξ)).toReal =
        (besselEnergy σ F).toReal + 2 * besselForm σ F G + (besselEnergy σ G).toReal := by
  obtain ⟨hF1, hF2⟩ := (besselEnergy_lt_top_iff σ hF).mp hFE
  obtain ⟨hG1, hG2⟩ := (besselEnergy_lt_top_iff σ hG).mp hGE
  obtain ⟨-, h1, e1⟩ := lintegral_enorm_add_sq_toReal (μ := volume) hF.aestronglyMeasurable
    hG.aestronglyMeasurable hF1 hG1
  obtain ⟨-, h2, e2⟩ := lintegral_enorm_add_sq_toReal (μ := jumpMeasure σ)
    (f := fun p ↦ F p.1 - F p.2) (g := fun p ↦ G p.1 - G p.2) (by fun_prop) (by fun_prop) hF2 hG2
  have hΔ (p : ℝ × ℝ) : F p.1 + G p.1 - (F p.2 + G p.2) = (F p.1 - F p.2) + (G p.1 - G p.2) := by
    ring
  have hFG : Measurable fun ξ ↦ F ξ + G ξ := hF.add hG
  refine ⟨(besselEnergy_lt_top_iff σ hFG).mpr ⟨h1, by simpa only [hΔ] using h2⟩, ?_⟩
  rw [besselEnergy_eq σ hFG, besselEnergy_eq σ hF, besselEnergy_eq σ hG]
  simp only [hΔ]
  rw [ENNReal.toReal_add h1.ne (ENNReal.mul_ne_top (by simp) h2.ne),
    ENNReal.toReal_add hF1.ne (ENNReal.mul_ne_top (by simp) hF2.ne),
    ENNReal.toReal_add hG1.ne (ENNReal.mul_ne_top (by simp) hG2.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, e1, e2, besselForm]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

end RiemannMasullo
