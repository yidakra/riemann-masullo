module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobolev
public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselHatEnergy
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineThree
import RiemannMasullo.ForMathlib.Analysis.Fourier.PolynomialSamplingWeights
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing

/-! # The geometric part of the projective kernel in Theorem 10.4.3.5 -/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set UniformSpace
open scoped NNReal NumberField.AdeleRing TensorProduct Topology

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

/-- Applying a bounded map to every output of convergent projective rectangles gives a Cauchy net. -/
private theorem cauchy_rectangles_map_output {Z J E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : Z ↪ ℕ × ℕ) (N : Z → ℕ) (jet : (z : Z) → Fin (N z) → J)
    (u : J → E) (v : J → V) (P : V →L[ℂ] V)
    {K : Completion (ProjectiveTensor E V)} (hK : Tendsto (spectralKernelRectangle e N jet u v) atTop (𝓝 K)) :
    Cauchy (Filter.map (spectralKernelRectangle e N jet u (fun i ↦ P (v i))) atTop) := by
  let idE := ContinuousLinearMap.id ℂ E
  let L : ProjectiveTensor E V →L[ℂ] ProjectiveTensor E V :=
    ⟨projectiveTensorMap idE.toLinearMap P.toLinearMap, projectiveTensorMap_continuous idE P⟩
  apply Filter.Tendsto.cauchy_map (a := L.completion K)
  apply ((L.completion.continuous.tendsto K).comp hK).congr
  intro ij
  unfold Function.comp spectralKernelRectangle
  rw [ContinuousLinearMap.completion_apply_coe]
  apply congrArg ((↑) : ProjectiveTensor E V → Completion (ProjectiveTensor E V))
  change projectiveTensorMap idE.toLinearMap P.toLinearMap _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact (map_sum (TensorProduct.map idE.toLinearMap P.toLinearMap)
    (fun m : Fin (N z) ↦ u (jet z m) ⊗ₜ[ℂ] v (jet z m)) Finset.univ).trans
    (Finset.sum_congr rfl fun m _ ↦ TensorProduct.map_tmul _ _ _ _)

open scoped ComplexOrder in
/-- The projective gauge of the unit pure tensors controls every zero-neighborhood.
A copy of the private `spectralLineQuotientKernel_tendsto_gauge` of `Sec4b`. -/
private theorem spectralStripGeometricKernel_cauchy_gauge {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : Set (ProjectiveTensor X Y)) (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ProjectiveTensor X Y,
      gauge (convexHull ℝ (image2 (TensorProduct.tmul ℂ)
        (Metric.closedBall (0 : X) 1) (Metric.closedBall (0 : Y) 1))) z < ε → z ∈ U := by
  let B (r s : ℝ) : Set (ProjectiveTensor X Y) :=
    image2 (TensorProduct.tmul ℂ) (Metric.closedBall 0 r) (Metric.closedBall 0 s)
  let : PolynormableSpace ℂ X := (norm_withSeminorms ℂ X).toPolynormableSpace
  let : PolynormableSpace ℂ Y := (norm_withSeminorms ℂ Y).toPolynormableSpace
  let : IsScalarTower ℝ ℂ (ProjectiveTensor X Y) := IsScalarTower.restrictScalars ℝ ℂ _
  let : ContinuousSMul ℂ (ProjectiveTensor X Y) := PolynormableSpace.continuousSMul ℂ _
  let : ContinuousSMul ℝ (ProjectiveTensor X Y) := IsScalarTower.continuousSMul ℂ
  have hb := projectiveTensor_zero_basis (E := X) (F := Y) (Metric.nhds_basis_closedBall (x := (0 : X)))
    (Metric.nhds_basis_closedBall (x := (0 : Y)))
  have hbal : Balanced ℂ (B 1 1) := by
    intro c hc
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    refine ⟨c • x, ?_, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg x)).trans
      (by simpa using hx)
  have hrect : absConvexHull ℂ (B 1 1) ⊆ convexHull ℝ (B 1 1) := by
    rw [absConvexHull_eq_convexHull_balancedHull, show balancedHull ℂ (B 1 1) = B 1 1 from
      le_antisymm (hbal.balancedHull_subset_of_subset Subset.rfl) (subset_balancedHull ℂ)]
    exact convexHull_min (subset_convexHull ..) (convex_RCLike_iff_convex_real.mpr (convex_convexHull ..))
  have hunit : convexHull ℝ (B 1 1) ∈ 𝓝 (0 : ProjectiveTensor X Y) :=
    Filter.mem_of_superset (hb.mem_of_mem (i := (1, 1)) ⟨one_pos, one_pos⟩) hrect
  obtain ⟨⟨r, s⟩, ⟨hr, hs⟩, hsub⟩ := hb.mem_iff.mp hU
  refine ⟨r * s, mul_pos hr hs, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, htrs, hz⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero hunit) hz
  apply hsub
  rw [← convexHull_smul] at hz
  refine convexHull_min ?_ (convex_absConvexHull.lift ℝ) hz
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  apply subset_absConvexHull
  refine ⟨(t / s : ℝ) • x, ?_, s • y, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hs.le)]
    exact (mul_le_of_le_one_right (div_nonneg ht.le hs.le) (by simpa using hx)).trans
      ((div_lt_iff₀ hs).mpr htrs).le
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (by simpa using hy)
  · rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, div_mul_cancel₀ _ hs.ne']
    rfl

/-- Trace-norm Cauchy rectangles of finite-rank operators give Cauchy tensor rectangles.
A copy of the private `spectralLineQuotientKernel_tendsto_of_traceCauchy` of `Sec4b`. -/
private theorem spectralStripGeometricKernel_cauchy_of_traceCauchy {H Z J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (x : J → H) (f : J → StrongDual ℂ H) (e : Z ↪ ℕ × ℕ)
    (N : Z → ℕ) (i : (z : Z) → Fin (N z) → J)
    (hc : SpectralRectanglesTraceCauchy (fun ij ↦ spectralConvolutionFiniteSum A x f
      (((Finset.Iic ij.1).product (Finset.Iic ij.2)).preimage e e.injective.injOn) N i)) :
    ∃ K, Tendsto (spectralKernelRectangle e N i (fun j ↦ (f j).comp A) x) atTop (𝓝 K) := by
  classical
  let P := ProjectiveTensor (StrongDual ℂ H) H
  let box (ij : ℕ × ℕ) := ((Finset.Iic ij.1).product (Finset.Iic ij.2)).preimage e e.injective.injOn
  let w (ij : ℕ × ℕ) : P := ∑ z ∈ box ij, ∑ m : Fin (N z), (f (i z m)).comp A ⊗ₜ[ℂ] x (i z m)
  have hop (ij) : tensorToFiniteRank (w ij) = spectralConvolutionFiniteSum A x f (box ij) N i := by
    change tensorToFiniteRank (∑ z ∈ box ij, ∑ m : Fin (N z), (f (i z m)).comp A ⊗ₜ[ℂ] x (i z m)) = _
    simp only [map_sum, spectralConvolutionFiniteSum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro m _
    exact ContinuousLinearMap.ext fun y ↦ tensorToFiniteRank_tmul _ _ y
  obtain ⟨huc, equiv, hval, hnorm⟩ := exists_projectiveTensorCompletion_traceClassIsometry (E := H) (F := H)
  have hcauchy : CauchySeq w := by
    apply (cauchySeq_iff_sub_mem w).mpr
    intro U hU
    obtain ⟨ε, hε, hball⟩ := spectralStripGeometricKernel_cauchy_gauge U hU
    obtain ⟨b, hb⟩ := hc ε hε
    refine ⟨b, fun j hj k hk ↦ hball _ ?_⟩
    obtain ⟨T, hT, hsmall⟩ := hb j k hj hk
    have heq : (equiv ((w j - w k : P) : Completion P)).val = T.val := by
      rw [hval, completedProjectiveTensorToOperators_coe]
      exact (map_sub tensorToFiniteRank (w j : StrongDual ℂ H ⊗[ℂ] H) (w k)).trans
        ((congrArg₂ (· - ·) (hop j) (hop k)).trans hT.symm)
    have hnorm' := (hnorm ((w j - w k : P) : Completion P)).trans (Completion.extension_coe huc _)
    exact hnorm'.symm.trans_lt ((congrArg schattenNorm (Subtype.ext heq)).trans_lt
      ((schattenNorm_one_eq_traceNorm T).trans_lt hsmall))
  exact cauchySeq_tendsto_of_complete
    (UniformContinuous.comp_cauchySeq (Completion.uniformContinuous_coe (α := P)) hcauchy)

/-- In a C*-algebra, positive elements with product zero have square roots with product zero.
The element `√b a √b` is self-adjoint with square zero, so it is zero. -/
private theorem traceClass_blockSums_tails_of_bddAbove_sqrt_mul_sqrt
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 0) :
    CFC.sqrt a * CFC.sqrt b = 0 := by
  have hba : b * a = 0 := by
    have := congrArg star hab
    rwa [star_mul, star_zero, ha.star_eq, hb.star_eq] at this
  set z := CFC.sqrt b * a * CFC.sqrt b with hz
  have hzsa : star z = z := by
    rw [hz, star_mul, star_mul, (CFC.sqrt_nonneg b).star_eq, ha.star_eq, mul_assoc]
  have hz2 : z * z = 0 := by
    have hsb : CFC.sqrt b * CFC.sqrt b = b := CFC.sqrt_mul_sqrt_self b hb
    calc z * z = CFC.sqrt b * a * (CFC.sqrt b * CFC.sqrt b) * a * CFC.sqrt b := by
          rw [hz]; noncomm_ring
      _ = 0 := by rw [hsb, mul_assoc (CFC.sqrt b * a), hba]; simp
  have hz0 : z = 0 := by
    have h := CStarRing.norm_star_mul_self (x := z)
    rw [hzsa, hz2, norm_zero] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  set w := CFC.sqrt a * CFC.sqrt b
  have hw : star w * w = z := by
    have hsa : CFC.sqrt a * CFC.sqrt a = a := CFC.sqrt_mul_sqrt_self a ha
    simp only [w, star_mul, (CFC.sqrt_nonneg a).star_eq, (CFC.sqrt_nonneg b).star_eq, hz]
    rw [mul_assoc, ← mul_assoc (CFC.sqrt a), hsa, mul_assoc]
  have h := CStarRing.norm_star_mul_self (x := w)
  rw [hw, hz0, norm_zero] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])

/-- The square root of a sum of positive elements with product zero is the sum of the
square roots. -/
private theorem traceClass_blockSums_tails_of_bddAbove_sqrt_add
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 0) :
    CFC.sqrt (a + b) = CFC.sqrt a + CFC.sqrt b := by
  have h1 := traceClass_blockSums_tails_of_bddAbove_sqrt_mul_sqrt ha hb hab
  have hba : b * a = 0 := by
    have := congrArg star hab
    rwa [star_mul, star_zero, ha.star_eq, hb.star_eq] at this
  have h2 := traceClass_blockSums_tails_of_bddAbove_sqrt_mul_sqrt hb ha hba
  refine CFC.sqrt_unique ?_ (add_nonneg (CFC.sqrt_nonneg a) (CFC.sqrt_nonneg b))
  rw [add_mul, mul_add, mul_add, h1, h2, CFC.sqrt_mul_sqrt_self a ha,
    CFC.sqrt_mul_sqrt_self b hb, add_zero, zero_add]

/-- The trace norm is additive on operators with orthogonal ranges and orthogonal coranges. -/
private theorem traceClass_blockSums_tails_of_bddAbove_add_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : nuclearEndomorphisms H)
    (h1 : X.val.adjoint * Y.val = 0) (h2 : X.val * Y.val.adjoint = 0) :
    traceNorm (X + Y) = traceNorm X + traceNorm Y := by
  let b := (exists_hilbertBasis (𝕜 := ℂ) (E := H)).choose_spec.choose
  have h1' : Y.val.adjoint * X.val = 0 := by
    have := congrArg star h1
    rwa [star_mul, star_zero, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint] at this
  have hpos (T : H →L[ℂ] H) : 0 ≤ T.adjoint * T :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  have hsum : (X + Y).val.adjoint * (X + Y).val =
      X.val.adjoint * X.val + Y.val.adjoint * Y.val := by
    simp only [Submodule.coe_add, map_add, add_mul, mul_add, h1, h1']
    abel
  have hprod : (X.val.adjoint * X.val) * (Y.val.adjoint * Y.val) = 0 := by
    rw [mul_assoc, ← mul_assoc X.val, h2]
    simp
  have hsq : CFC.sqrt ((X + Y).val.adjoint * (X + Y).val) =
      CFC.sqrt (X.val.adjoint * X.val) + CFC.sqrt (Y.val.adjoint * Y.val) := by
    rw [hsum]
    exact traceClass_blockSums_tails_of_bddAbove_sqrt_add (hpos _) (hpos _) hprod
  refine (hasSum_traceNorm_diagonal b (X + Y)).unique
    (((hasSum_traceNorm_diagonal b X).add (hasSum_traceNorm_diagonal b Y)).congr_fun fun i ↦ ?_)
  simp only [hsq, FunLike.coe_add, Pi.add_apply, inner_add_right, Complex.add_re]


/-- The triangle inequality for the trace norm. -/
private theorem traceClass_blockSums_tails_of_bddAbove_add_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T S : nuclearEndomorphisms H) : traceNorm (T + S) ≤ traceNorm T + traceNorm S := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  exact (traceNorm_normedSpaceCore (H := H)).norm_triangle T S

/-- The trace norm of a difference is at most the sum of the trace norms. -/
private theorem traceClass_blockSums_tails_of_bddAbove_sub_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T S : nuclearEndomorphisms H) : traceNorm (T - S) ≤ traceNorm T + traceNorm S := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hneg : traceNorm (-S) = traceNorm S := by
    have h := (traceNorm_normedSpaceCore (H := H)).norm_smul (-1 : ℂ) S
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h
  rw [sub_eq_add_neg, ← hneg]
  exact traceClass_blockSums_tails_of_bddAbove_add_le _ _

/-- Compression by a projection of norm at most one does not increase the trace norm. -/
private theorem traceClass_blockSums_tails_of_bddAbove_compress_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : H →L[ℂ] H) (hE : ‖E‖ ≤ 1) (T : nuclearEndomorphisms H) :
    traceNorm ⟨E * (T.val * E), mul_mem_nuclearEndomorphisms_left E
      ⟨T.val * E, mul_mem_nuclearEndomorphisms_right E T⟩⟩ ≤ traceNorm T := by
  have h1 := traceNorm_mul_left_le E ⟨T.val * E, mul_mem_nuclearEndomorphisms_right E T⟩
  have h2 := traceNorm_mul_right_le E T
  have h0 : 0 ≤ traceNorm (⟨T.val * E, mul_mem_nuclearEndomorphisms_right E T⟩ :
      nuclearEndomorphisms H) := by
    let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
    exact (traceNorm_normedSpaceCore (H := H)).norm_nonneg _
  have hT : 0 ≤ traceNorm T := by
    let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
    exact (traceNorm_normedSpaceCore (H := H)).norm_nonneg _
  calc _ ≤ ‖E‖ * traceNorm (⟨T.val * E, mul_mem_nuclearEndomorphisms_right E T⟩ :
        nuclearEndomorphisms H) := h1
    _ ≤ 1 * (‖E‖ * traceNorm T) := mul_le_mul hE h2 h0 zero_le_one
    _ ≤ traceNorm T := by nlinarith [norm_nonneg E]

/-- Every nuclear operator is close in trace norm to its compression by the orthogonal
projection onto some finite-dimensional subspace containing a given one. -/
private theorem traceClass_blockSums_tails_of_bddAbove_compress
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) (V₀ : Submodule ℂ H)
    [FiniteDimensional ℂ V₀] {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V, V₀ ≤ V ∧
      traceNorm (T - ⟨V.starProjection * (T.val * V.starProjection),
        mul_mem_nuclearEndomorphisms_left _
          ⟨T.val * V.starProjection, mul_mem_nuclearEndomorphisms_right _ T⟩⟩) < δ := by
  obtain ⟨z, hz⟩ := exists_tensorToFiniteRank_traceNorm_sub_lt T (half_pos hδ)
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset z
  let u : StrongDual ℂ H × H → H := fun i ↦ (InnerProductSpace.toDual ℂ H).symm i.1
  let V : Submodule ℂ H := V₀ ⊔ (Submodule.span ℂ (Set.range fun i : S ↦ i.val.2) ⊔
    Submodule.span ℂ (Set.range fun i : S ↦ u i.val))
  have hV : FiniteDimensional ℂ V := by
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : S ↦ i.val.2)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : S ↦ u i.val)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    infer_instance
  refine ⟨V, hV, le_sup_left, ?_⟩
  let E := V.starProjection
  let F := tensorToFiniteRank (E := H) (F := H) z
  have hFx (x : H) : F x = ∑ i ∈ S, i.1 x • i.2 := by
    simp only [F, hS, map_sum, FunLike.coe_sum, Finset.sum_apply,
      tensorToFiniteRank_tmul]
  have hEF : E * F = F := by
    ext x
    change E (F x) = F x
    rw [Submodule.starProjection_eq_self_iff, hFx]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.mem_sup_right (Submodule.mem_sup_left
      (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
  have hFE : F * E = F := by
    ext x
    change F (E x) = F x
    rw [hFx, hFx]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hu : u i ∈ V := Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
    have h1 (y : H) : i.1 y = inner ℂ (u i) y := (InnerProductSpace.toDual_symm_apply).symm
    rw [h1, h1, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hu]
  let Fn : nuclearEndomorphisms H := ⟨F, tensorToFiniteRank_mem_nuclearEndomorphisms z⟩
  let D := T - Fn
  have hD : T - ⟨E * (T.val * E), mul_mem_nuclearEndomorphisms_left _
      ⟨T.val * E, mul_mem_nuclearEndomorphisms_right _ T⟩⟩ =
      D - ⟨E * (D.val * E), mul_mem_nuclearEndomorphisms_left _
        ⟨D.val * E, mul_mem_nuclearEndomorphisms_right _ D⟩⟩ := by
    apply Subtype.ext
    simp only [D, Fn, Submodule.coe_sub, sub_mul, mul_sub, ← mul_assoc, hEF]
    rw [hFE]
    abel
  rw [hD]
  calc _ ≤ traceNorm D + traceNorm D :=
        (traceClass_blockSums_tails_of_bddAbove_sub_le _ _).trans (add_le_add le_rfl
          (traceClass_blockSums_tails_of_bddAbove_compress_le E
            (Submodule.starProjection_norm_le V) D))
    _ < δ := by linarith [hz]


/-- The trace norm is nonnegative. -/
private theorem traceClass_blockSums_tails_of_bddAbove_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) : 0 ≤ traceNorm T := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  exact (traceNorm_normedSpaceCore (H := H)).norm_nonneg _

/-- The trace norm of zero is zero. -/
private theorem traceClass_blockSums_tails_of_bddAbove_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    : traceNorm (0 : nuclearEndomorphisms H) = 0 := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  exact ((traceNorm_normedSpaceCore (H := H)).norm_eq_zero_iff 0).mpr rfl

/-- The trace norm of a finite sum is at most the sum of the trace norms. -/
private theorem traceClass_blockSums_tails_of_bddAbove_sum_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (s : Finset ι) (T : ι → nuclearEndomorphisms H) :
    traceNorm (∑ i ∈ s, T i) ≤ ∑ i ∈ s, traceNorm (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceClass_blockSums_tails_of_bddAbove_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceClass_blockSums_tails_of_bddAbove_add_le _ _).trans (add_le_add le_rfl ih)

/-- A nuclear operator moves a vector by at most its trace norm times the norm of the vector. -/
private theorem traceClass_blockSums_tails_of_bddAbove_apply_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) (x : H) :
    ‖T.val x‖ ≤ traceNorm T * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let φ : StrongDual ℂ H := InnerProductSpace.toDual ℂ H x
  have hφ : ‖φ‖ = ‖x‖ := (InnerProductSpace.toDual ℂ H).norm_map x
  let P : H →L[ℂ] H := φ.smulRight x
  have hP : ‖P‖ = ‖x‖ * ‖x‖ := by rw [ContinuousLinearMap.norm_smulRight_apply, hφ]
  have hTP : T.val * P = φ.smulRight (T.val x) := by
    ext y
    simp [P, map_smul]
  have h := traceNorm_mul_right_le P T
  have heq : (⟨T.val * P, mul_mem_nuclearEndomorphisms_right P T⟩ : nuclearEndomorphisms H) =
      ⟨φ.smulRight (T.val x), smulRight_mem_nuclearEndomorphisms φ _⟩ := Subtype.ext hTP
  rw [heq, traceNorm_smulRight, hφ, hP] at h
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine le_of_mul_le_mul_left ?_ hx0
  calc ‖x‖ * ‖T.val x‖ ≤ ‖x‖ * ‖x‖ * traceNorm T := h
    _ = ‖x‖ * (traceNorm T * ‖x‖) := by ring

/-- The adjoint of a nuclear operator moves a vector by at most the trace norm times the
norm of the vector. -/
private theorem traceClass_blockSums_tails_of_bddAbove_adjoint_apply_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) (x : H) :
    ‖T.val.adjoint x‖ ≤ traceNorm T * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let φ : StrongDual ℂ H := InnerProductSpace.toDual ℂ H x
  have hφ : ‖φ‖ = ‖x‖ := (InnerProductSpace.toDual ℂ H).norm_map x
  let ψ : StrongDual ℂ H := InnerProductSpace.toDual ℂ H (T.val.adjoint x)
  have hψ : ‖ψ‖ = ‖T.val.adjoint x‖ := (InnerProductSpace.toDual ℂ H).norm_map _
  let P : H →L[ℂ] H := φ.smulRight x
  have hP : ‖P‖ = ‖x‖ * ‖x‖ := by rw [ContinuousLinearMap.norm_smulRight_apply, hφ]
  have hPT : P * T.val = ψ.smulRight x := by
    ext y
    simp only [P, ψ, φ, mul_apply_eq_comp,
      ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  have h := traceNorm_mul_left_le P T
  have heq : (⟨P * T.val, mul_mem_nuclearEndomorphisms_left P T⟩ : nuclearEndomorphisms H) =
      ⟨ψ.smulRight x, smulRight_mem_nuclearEndomorphisms ψ _⟩ := Subtype.ext hPT
  rw [heq, traceNorm_smulRight, hψ, hP] at h
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine le_of_mul_le_mul_left ?_ hx0
  calc ‖x‖ * ‖T.val.adjoint x‖ = ‖T.val.adjoint x‖ * ‖x‖ := by ring
    _ ≤ ‖x‖ * ‖x‖ * traceNorm T := h
    _ = ‖x‖ * (traceNorm T * ‖x‖) := by ring

/-- Greedy choice of signs: some signed sum has squared norm at least the sum of the squared
norms. -/
private theorem traceClass_blockSums_tails_of_bddAbove_signs
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (g : ℕ → H) (s : Finset ℕ) :
    ∃ t ⊆ s,
      ∑ n ∈ s, ‖g n‖ ^ 2 ≤ ‖∑ n ∈ t, g n - ∑ n ∈ s \ t, g n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t, hts, h⟩ := ih
    have hat : a ∉ t := fun h ↦ ha (hts h)
    have hst : a ∉ s \ t := fun h ↦ ha (Finset.mem_sdiff.mp h).1
    by_cases hre : 0 ≤ RCLike.re (inner ℂ (∑ n ∈ t, g n - ∑ n ∈ s \ t, g n) (g a))
    · refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
      have e2 : insert a s \ insert a t = s \ t := by
        rw [Finset.insert_sdiff_insert]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h3 ↦ h2 (Or.inr h3)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h3 ↦ h3.elim (fun h4 ↦ ha (h4 ▸ h1)) h2⟩
      rw [Finset.sum_insert ha, Finset.sum_insert hat, e2]
      have hn := norm_add_sq (𝕜 := ℂ) (∑ n ∈ t, g n - ∑ n ∈ s \ t, g n) (g a)
      have hr : g a + ∑ n ∈ t, g n - ∑ n ∈ s \ t, g n =
          (∑ n ∈ t, g n - ∑ n ∈ s \ t, g n) + g a := by abel
      rw [hr, hn]
      linarith
    · refine ⟨t, hts.trans (Finset.subset_insert a s), ?_⟩
      rw [Finset.sum_insert ha, Finset.insert_sdiff_of_notMem s hat, Finset.sum_insert hst]
      have hn := norm_sub_sq (𝕜 := ℂ) (∑ n ∈ t, g n - ∑ n ∈ s \ t, g n) (g a)
      have hr : ∑ n ∈ t, g n - (g a + ∑ n ∈ s \ t, g n) =
          (∑ n ∈ t, g n - ∑ n ∈ s \ t, g n) - g a := by abel
      rw [hr, hn]
      have hre' := not_le.mp hre
      linarith

/-- In a Hilbert space, vectors whose finite sums are bounded tend to zero. -/
private theorem traceClass_blockSums_tails_of_bddAbove_vectors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (g : ℕ → H) (C : ℝ) (h : ∀ s : Finset ℕ, ‖∑ n ∈ s, g n‖ ≤ C) :
    Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0) := by
  have hsq (s : Finset ℕ) : ∑ n ∈ s, ‖g n‖ ^ 2 ≤ (2 * C) ^ 2 := by
    obtain ⟨t, -, ht⟩ := traceClass_blockSums_tails_of_bddAbove_signs g s
    have h1 := norm_sub_le (∑ n ∈ t, g n) (∑ n ∈ s \ t, g n)
    have h2 := h t
    have h3 := h (s \ t)
    have h0 : 0 ≤ ‖∑ n ∈ t, g n - ∑ n ∈ s \ t, g n‖ := norm_nonneg _
    nlinarith
  have hsum : Summable (fun n ↦ ‖g n‖ ^ 2) :=
    summable_of_sum_le (fun n ↦ by positivity) hsq
  have hs := hsum.tendsto_atTop_zero.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hs

/-- For a sequence of nuclear operators with bounded finite sums, the compressions on either
side by a fixed finite-rank orthogonal projection eventually have small trace norm. -/
private theorem traceClass_blockSums_tails_of_bddAbove_sides
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : ℕ → nuclearEndomorphisms H) (C : ℝ)
    (hB : ∀ s : Finset ℕ, traceNorm (∑ n ∈ s, B n) ≤ C) (V : Submodule ℂ H)
    [FiniteDimensional ℂ V] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop,
      traceNorm (⟨V.starProjection * (B n).val,
        mul_mem_nuclearEndomorphisms_left _ (B n)⟩ : nuclearEndomorphisms H) < η ∧
      traceNorm (⟨(B n).val * V.starProjection,
        mul_mem_nuclearEndomorphisms_right _ (B n)⟩ : nuclearEndomorphisms H) < η := by
  let b := stdOrthonormalBasis ℂ V
  have hb (i) : ‖(b i : H)‖ = 1 := by rw [Submodule.norm_coe]; exact b.orthonormal.1 i
  have hproj (x : H) : V.starProjection x = ∑ i, inner ℂ (b i : H) x • (b i : H) := by
    rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum,
      Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  have hv (i) : Tendsto (fun n ↦ ‖(B n).val (b i)‖) atTop (𝓝 0) := by
    refine traceClass_blockSums_tails_of_bddAbove_vectors _ C fun s ↦ ?_
    have : ∑ n ∈ s, (B n).val (b i) = (∑ n ∈ s, B n).val (b i) := by
      rw [Submodule.coe_sum, sum_apply]
    rw [this]
    exact traceClass_blockSums_tails_of_bddAbove_apply_le (∑ n ∈ s, B n) (b i) |>.trans
      (by rw [hb i, mul_one]; exact hB s)
  have hw (i) : Tendsto (fun n ↦ ‖(B n).val.adjoint (b i)‖) atTop (𝓝 0) := by
    refine traceClass_blockSums_tails_of_bddAbove_vectors _ C fun s ↦ ?_
    have : ∑ n ∈ s, (B n).val.adjoint (b i) = (∑ n ∈ s, B n).val.adjoint (b i) := by
      rw [Submodule.coe_sum, map_sum, sum_apply]
    rw [this]
    exact traceClass_blockSums_tails_of_bddAbove_adjoint_apply_le (∑ n ∈ s, B n) (b i) |>.trans
      (by rw [hb i, mul_one]; exact hB s)
  have hV := (tendsto_finsetSum Finset.univ fun i _ ↦ hv i).eventually (gt_mem_nhds
    (by simpa using hη))
  have hW := (tendsto_finsetSum Finset.univ fun i _ ↦ hw i).eventually (gt_mem_nhds
    (by simpa using hη))
  filter_upwards [hV, hW] with n hn hn'
  constructor
  · let ψ (i) : StrongDual ℂ H := InnerProductSpace.toDual ℂ H ((B n).val.adjoint (b i))
    have heq : (⟨V.starProjection * (B n).val, mul_mem_nuclearEndomorphisms_left _ (B n)⟩ :
        nuclearEndomorphisms H) = ∑ i, ⟨(ψ i).smulRight (b i : H),
          smulRight_mem_nuclearEndomorphisms _ _⟩ := by
      apply Subtype.ext
      ext x
      simp only [Submodule.coe_sum, sum_apply,
        ContinuousLinearMap.smulRight_apply, mul_apply_eq_comp,
        hproj, ψ, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rw [heq]
    refine (traceClass_blockSums_tails_of_bddAbove_sum_le _ _).trans_lt
      (lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hn')
    rw [traceNorm_smulRight, hb i, mul_one]
    exact ((InnerProductSpace.toDual ℂ H).norm_map _).le
  · let φ (i) : StrongDual ℂ H := InnerProductSpace.toDual ℂ H (b i : H)
    have heq : (⟨(B n).val * V.starProjection, mul_mem_nuclearEndomorphisms_right _ (B n)⟩ :
        nuclearEndomorphisms H) = ∑ i, ⟨(φ i).smulRight ((B n).val (b i)),
          smulRight_mem_nuclearEndomorphisms _ _⟩ := by
      apply Subtype.ext
      ext x
      simp only [Submodule.coe_sum, sum_apply,
        ContinuousLinearMap.smulRight_apply, mul_apply_eq_comp,
        hproj, φ, InnerProductSpace.toDual_apply_apply,
        map_sum, map_smul]
    rw [heq]
    refine (traceClass_blockSums_tails_of_bddAbove_sum_le _ _).trans_lt
      (lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hn)
    rw [traceNorm_smulRight]
    have : ‖φ i‖ = 1 := ((InnerProductSpace.toDual ℂ H).norm_map _).trans (hb i)
    rw [this, one_mul]

/-- A sequence of nuclear operators whose finite sums are bounded in trace norm cannot stay
bounded away from zero in trace norm. -/
private theorem traceClass_blockSums_tails_of_bddAbove_seq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : ℕ → nuclearEndomorphisms H) (C ε : ℝ) (hε : 0 < ε)
    (hB : ∀ s : Finset ℕ, traceNorm (∑ n ∈ s, B n) ≤ C)
    (hlow : ∀ n, ε ≤ traceNorm (B n)) :
    False := by
  have hδ : 0 < ε / 12 := by positivity
  set δ := ε / 12 with hδdef
  have step (N : ℕ) :
      ∃ s : Finset ℕ, ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      ∃ Y : nuclearEndomorphisms H, V.starProjection * Y.val = Y.val ∧
        Y.val * V.starProjection = Y.val ∧
        traceNorm (∑ n ∈ s, B n - Y) ≤ 3 * δ * N ∧ N * (ε - 3 * δ) ≤ traceNorm Y := by
    induction N with
    | zero =>
      exact ⟨∅, ⊥, inferInstance, 0, by simp, by simp,
        by simp [traceClass_blockSums_tails_of_bddAbove_zero],
        by simp [traceClass_blockSums_tails_of_bddAbove_zero]⟩
    | succ N ih =>
      obtain ⟨s, V, hV, Y, hY1, hY2, hY3, hY4⟩ := ih
      obtain ⟨n, ⟨hn1, hn2⟩, hns⟩ :=
        ((traceClass_blockSums_tails_of_bddAbove_sides B C hB V hδ).and
          (eventually_gt_atTop (s.sup id))).exists
      have hnotin : n ∉ s := fun h ↦ (Finset.le_sup (f := id) h).not_gt hns
      obtain ⟨V', hV', hle, hc⟩ := traceClass_blockSums_tails_of_bddAbove_compress (B n) V hδ
      have hpE := isStarProjection_starProjection (U := V)
      have hpE' := isStarProjection_starProjection (U := V')
      set E := V.starProjection with hE
      set E' := V'.starProjection with hE'
      have hEE' : E * E' = E := Submodule.starProjection_comp_starProjection_of_le hle
      have hE'E : E' * E = E := by
        have := congrArg star hEE'
        rwa [star_mul, hpE.isSelfAdjoint.star_eq, hpE'.isSelfAdjoint.star_eq] at this
      set Q := E' - E with hQ
      have hpQ : IsStarProjection Q := hpE.sub_of_mul_eq_left hpE' hEE'
      have hQn : ‖Q‖ ≤ 1 := IsStarProjection.norm_le Q hpQ
      have hE'n : ‖E'‖ ≤ 1 := Submodule.starProjection_norm_le V'
      have hEQ : E * Q = 0 := by rw [hQ, mul_sub, hEE', hpE.isIdempotentElem.eq, sub_self]
      have hE'Q : E' * Q = Q := by rw [hQ, mul_sub, hpE'.isIdempotentElem.eq, hE'E]
      have hQE' : Q * E' = Q := by rw [hQ, sub_mul, hpE'.isIdempotentElem.eq, hEE']
      let Yn : nuclearEndomorphisms H := ⟨Q * ((B n).val * Q), mul_mem_nuclearEndomorphisms_left _
        ⟨(B n).val * Q, mul_mem_nuclearEndomorphisms_right _ _⟩⟩
      let X1 : nuclearEndomorphisms H := B n - ⟨E' * ((B n).val * E'),
        mul_mem_nuclearEndomorphisms_left _
          ⟨(B n).val * E', mul_mem_nuclearEndomorphisms_right _ _⟩⟩
      let BE : nuclearEndomorphisms H := ⟨(B n).val * E, mul_mem_nuclearEndomorphisms_right _ _⟩
      let EB : nuclearEndomorphisms H := ⟨E * (B n).val, mul_mem_nuclearEndomorphisms_left _ _⟩
      let X2 : nuclearEndomorphisms H := ⟨E' * BE.val, mul_mem_nuclearEndomorphisms_left _ BE⟩
      let X3 : nuclearEndomorphisms H := ⟨EB.val * Q, mul_mem_nuclearEndomorphisms_right _ EB⟩
      have hsplit : B n - Yn = X1 + X2 + X3 := by
        apply Subtype.ext
        simp only [X1, X2, X3, BE, EB, Yn, Submodule.coe_add, Submodule.coe_sub, hQ]
        noncomm_ring
      have h2 : traceNorm X2 ≤ δ := by
        have := traceNorm_mul_left_le E' BE
        nlinarith [traceClass_blockSums_tails_of_bddAbove_nonneg BE, norm_nonneg E']
      have h3 : traceNorm X3 ≤ δ := by
        have := traceNorm_mul_right_le Q EB
        nlinarith [traceClass_blockSums_tails_of_bddAbove_nonneg EB, norm_nonneg Q]
      have hYn : traceNorm (B n - Yn) ≤ 3 * δ := by
        rw [hsplit]
        have := (traceClass_blockSums_tails_of_bddAbove_add_le (X1 + X2) X3).trans
          (add_le_add (traceClass_blockSums_tails_of_bddAbove_add_le X1 X2) le_rfl)
        linarith [hc.le]
      have hadd : traceNorm (Y + Yn) = traceNorm Y + traceNorm Yn := by
        apply traceClass_blockSums_tails_of_bddAbove_add_eq
        · rw [← ContinuousLinearMap.star_eq_adjoint, ← hY1, star_mul,
            hpE.isSelfAdjoint.star_eq]
          change star Y.val * E * (Q * ((B n).val * Q)) = 0
          rw [mul_assoc, ← mul_assoc E Q, hEQ, zero_mul, mul_zero]
        · rw [← ContinuousLinearMap.star_eq_adjoint, ← hY2]
          change Y.val * E * star (Q * ((B n).val * Q)) = 0
          rw [star_mul, star_mul, hpQ.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc E,
            ← mul_assoc E Q, hEQ]
          simp
      refine ⟨insert n s, V', hV', Y + Yn, ?_, ?_, ?_, ?_⟩
      · have hy : E' * Y.val = Y.val := by rw [← hY1, ← mul_assoc, hE'E]
        have hq : E' * (Q * ((B n).val * Q)) = Q * ((B n).val * Q) := by
          rw [← mul_assoc, hE'Q]
        change E' * (Y.val + Q * ((B n).val * Q)) = Y.val + Q * ((B n).val * Q)
        rw [mul_add, hy, hq]
      · have hy : Y.val * E' = Y.val := by rw [← hY2, mul_assoc, hEE']
        have hq : Q * ((B n).val * Q) * E' = Q * ((B n).val * Q) := by
          rw [mul_assoc, mul_assoc, hQE']
        change (Y.val + Q * ((B n).val * Q)) * E' = Y.val + Q * ((B n).val * Q)
        rw [add_mul, hy, hq]
      · have he : ∑ k ∈ insert n s, B k - (Y + Yn) = (∑ k ∈ s, B k - Y) + (B n - Yn) := by
          rw [Finset.sum_insert hnotin]
          abel
        rw [he]
        have := traceClass_blockSums_tails_of_bddAbove_add_le (∑ k ∈ s, B k - Y) (B n - Yn)
        push_cast
        linarith
      · rw [hadd]
        have hb : traceNorm (B n) ≤ traceNorm (B n - Yn) + traceNorm Yn := by
          have := traceClass_blockSums_tails_of_bddAbove_add_le (B n - Yn) Yn
          rwa [sub_add_cancel] at this
        have := hlow n
        push_cast
        nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  obtain ⟨s, V, hV, Y, -, -, h3, h4⟩ := step N
  have hYle : traceNorm Y ≤ C + 3 * δ * N := by
    have := traceClass_blockSums_tails_of_bddAbove_sub_le (∑ n ∈ s, B n) (∑ n ∈ s, B n - Y)
    rw [sub_sub_cancel] at this
    linarith [hB s]
  have hN' : 2 * C < N * ε := by
    have := (div_lt_iff₀ hε).mp hN
    linarith
  rw [hδdef] at h4 hYle
  nlinarith

/-- In the trace class of a Hilbert space, a family whose finite sums are
bounded in trace norm (a weakly unconditionally Cauchy family) is unconditionally summable, so
its finite sums away from a large finite set are small. Proved here directly, by a gliding-hump
argument in the trace class (#7459). Classically, by the theorem of Bessaga and
Pełczyński (Studia Math. 17 (1958), 151–164; Albiac–Kalton, *Topics in Banach Space Theory*,
Theorem 2.4.11) this holds in every Banach space containing no copy of `c₀`. The trace class
contains none: it has cotype 2 (N. Tomczak-Jaegermann, Studia Math. 50 (1974), 163–182), and it
is weakly sequentially complete as the predual of `B(H)` (Takesaki, *Theory of Operator
Algebras I*, Ch. III §5). Only countably many members of such a family are nonzero, and the
countable case is the cited one.
Deviation: Stated for an arbitrary index type, with tails taken over finite sets disjoint from
a finite exceptional set. -/
theorem traceClass_blockSums_tails_of_bddAbove {H Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : Z → nuclearEndomorphisms H)
    (hbound : BddAbove (range fun K : Finset Z ↦ traceNorm (∑ z ∈ K, R z))) :
    ∀ ε > (0 : ℝ), ∃ F : Finset Z, ∀ K : Finset Z, Disjoint K F →
      traceNorm (∑ z ∈ K, R z) < ε := by
  classical
  intro ε hε
  by_contra hcon
  simp only [not_exists, not_forall, not_lt] at hcon
  obtain ⟨C, hC⟩ := hbound
  choose next hdisj hbig using hcon
  let acc : ℕ → Finset Z := fun n ↦ Nat.rec ∅ (fun _ A ↦ A ∪ next A) n
  let K : ℕ → Finset Z := fun n ↦ next (acc n)
  have hacc : ∀ n m, m < n → K m ⊆ acc n := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      change K m ⊆ acc n ∪ next (acc n)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
      · exact (ih m h).trans Finset.subset_union_left
      · exact Finset.subset_union_right
  have hK : Pairwise (Function.onFun Disjoint K) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact Disjoint.mono_left (hacc n m h) (hdisj (acc n)).symm
    · exact Disjoint.mono_right (hacc m n h) (hdisj (acc m))
  let B : ℕ → nuclearEndomorphisms H := fun n ↦ ∑ z ∈ K n, R z
  have hB (s : Finset ℕ) : traceNorm (∑ n ∈ s, B n) ≤ C := by
    rw [← Finset.sum_biUnion (hK.set_pairwise _)]
    exact hC ⟨_, rfl⟩
  exact traceClass_blockSums_tails_of_bddAbove_seq B C ε hε hB fun n ↦ hbig (acc n)

/-- Small tails of a family of nuclear operators make its rectangular sums Cauchy in trace norm. -/
private theorem spectralStripGeometricKernel_traceCauchy_of_tails {H Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Z → nuclearEndomorphisms H) (e : Z ↪ ℕ × ℕ)
    (htail : ∀ ε > (0 : ℝ), ∃ F : Finset Z, ∀ K : Finset Z, Disjoint K F →
      traceNorm (∑ z ∈ K, R z) < ε) :
    SpectralRectanglesTraceCauchy (fun ij : ℕ × ℕ ↦
      (∑ z ∈ ((Finset.Iic ij.1).product (Finset.Iic ij.2)).preimage e e.injective.injOn, R z).val) := by
  classical
  intro ε hε
  obtain ⟨F, hF⟩ := htail (ε / 2) (half_pos hε)
  let box (ij : ℕ × ℕ) := ((Finset.Iic ij.1).product (Finset.Iic ij.2)).preimage e e.injective.injOn
  have hsub (ij : ℕ × ℕ) (h : F.sup e ≤ ij) : F ⊆ box ij := by
    intro z hz
    have hle : e z ≤ ij := (Finset.le_sup (f := e) hz).trans h
    simp only [box, Finset.mem_preimage]
    exact Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hle.1, Finset.mem_Iic.mpr hle.2⟩
  refine ⟨F.sup e, fun j k hj hk ↦ ?_⟩
  let X := ∑ z ∈ box j \ box k, R z
  let Y := ∑ z ∈ box k \ box j, R z
  refine ⟨X - Y, ?_, ?_⟩
  · have h := Finset.sum_sdiff_sub_sum_sdiff (s₁ := box k) (s₂ := box j) (f := R)
    change (X - Y).val = (∑ z ∈ box j, R z).val - (∑ z ∈ box k, R z).val
    rw [← Submodule.coe_sub, ← h]
  · let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
    have hc := traceNorm_normedSpaceCore (H := H)
    have hneg : traceNorm (-Y) = traceNorm Y := by
      rw [← neg_one_smul ℂ Y]
      simpa only [norm_neg, norm_one, one_mul] using hc.norm_smul (-1 : ℂ) Y
    have htr := hc.norm_triangle X (-Y)
    change traceNorm (X + -Y) ≤ traceNorm X + traceNorm (-Y) at htr
    rw [← sub_eq_add_neg, hneg] at htr
    have hX := hF (box j \ box k) (Finset.disjoint_of_subset_right (hsub k hk) Finset.sdiff_disjoint)
    have hY := hF (box k \ box j) (Finset.disjoint_of_subset_right (hsub j hj) Finset.sdiff_disjoint)
    change traceNorm X < ε / 2 at hX
    change traceNorm Y < ε / 2 at hY
    linarith

/-- Bounded block sums of the rank-one operators `v ↦ f_j(q v) • v_j` make the rectangles of the
tensors `d(f_j ∘ q) ⊗ v_j` Cauchy, by `traceClass_blockSums_tails_of_bddAbove` and the
trace-class isometry. -/
private theorem spectralStripGeometricKernel_cauchy_of_blocks {W W' H Z J : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (d : StrongDual ℂ W →L[ℂ] W') (q : W →L[ℂ] H)
    (e : Z ↪ ℕ × ℕ) (N : Z → ℕ) (i : (z : Z) → Fin (N z) → J)
    (u : J → W') (f : J → StrongDual ℂ H) (v : J → W) (hu : ∀ j, d ((f j).comp q) = u j)
    (hbound : BddAbove (range fun K : Finset Z ↦ traceNorm (∑ z ∈ K, ∑ m : Fin (N z),
      (⟨((f (i z m)).comp q).smulRight (v (i z m)), smulRight_mem_nuclearEndomorphisms _ _⟩ :
        nuclearEndomorphisms W)))) :
    Cauchy (Filter.map (spectralKernelRectangle e N i u v) atTop) := by
  classical
  have hrect := spectralStripGeometricKernel_traceCauchy_of_tails _ e
    (traceClass_blockSums_tails_of_bddAbove _ hbound)
  have hc : SpectralRectanglesTraceCauchy (fun ij : ℕ × ℕ ↦ spectralConvolutionFiniteSum
      (ContinuousLinearMap.id ℂ W) v (fun j ↦ (f j).comp q)
      (((Finset.Iic ij.1).product (Finset.Iic ij.2)).preimage e e.injective.injOn) N i) := by
    convert hrect using 2 with ij
    simp only [spectralConvolutionFiniteSum, Submodule.coe_sum, ContinuousLinearMap.comp_id]
  obtain ⟨K, hK⟩ := spectralStripGeometricKernel_cauchy_of_traceCauchy _ v _ e N i hc
  let idW := ContinuousLinearMap.id ℂ W
  let L : ProjectiveTensor (StrongDual ℂ W) W →L[ℂ] ProjectiveTensor W' W :=
    ⟨projectiveTensorMap d.toLinearMap idW.toLinearMap, projectiveTensorMap_continuous d idW⟩
  apply Filter.Tendsto.cauchy_map (a := L.completion K)
  apply ((L.completion.continuous.tendsto K).comp hK).congr
  intro ij
  unfold Function.comp spectralKernelRectangle
  rw [ContinuousLinearMap.completion_apply_coe]
  apply congrArg ((↑) : ProjectiveTensor W' W → Completion (ProjectiveTensor W' W))
  change projectiveTensorMap d.toLinearMap idW.toLinearMap _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  refine (map_sum (TensorProduct.map d.toLinearMap idW.toLinearMap) _ Finset.univ).trans
    (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [TensorProduct.map_tmul]
  change d (((f (i z m)).comp q).comp idW) ⊗ₜ[ℂ] v (i z m) = u (i z m) ⊗ₜ[ℂ] v (i z m)
  rw [ContinuousLinearMap.comp_id, hu]

variable {F : Type*} [Field F] [NumberField F]
variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
  (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) (ha : 0 < a)
  (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual (IdeleClassGroup (𝓞 F) F))

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "H(" F ", " a ", " hα ", " hs ")" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "ambientTestAction(" ψ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-α) α s hI hs₀ ψ
local notation "Aφ" => ambientTestAction(φ)
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "Pₐ" => spectralProjection (F := F) a hα hs₀
local notation "Dₐ" => spectralSobolevDualEmbedding F a hI hs₀

local notation "order(" χ ", " a ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
  (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" F ", " χ ", " a ", " α ")" => {z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ, a, z)}
local notation "jetCount(" z ")" => spectralStripMultiplicity α s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets" => SpectralStripJetIndex (F := F) χ a α s

variable (eχ : PontryaginDual (ideleClassNorm F).ker ↪ ℕ) (e : zeros(F, χ, a, α) ↪ ℕ × ℕ)
  (x : SpectralStripJetIndex χ a α s → H(F, a, hα, hs))
  (f : SpectralStripJetIndex χ a α s → StrongDual ℂ H(F, a, hα, hs))
  (hχ : IsSpectralBasepointChoice χ) (he : ∀ z, (e z).1 = eχ z.val.1)
  (horder : ∀ z z' : zeros(F, χ, a, α), z.val.1 = z'.val.1 → (e z).2 ≤ (e z').2 → |z.val.2.2| ≤ |z'.val.2.2|)
  (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j,
    spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))

local notation "rectangles(" output ")" =>
  spectralKernelRectangle e (fun z ↦ jetCount(z))
    (fun z m ↦ (⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩ : jets))
    (fun j ↦ Dₐ (f j)) (output)
local notation "geometricRectangles" => rectangles((fun j ↦ Gₐ (Aφ (Sₐ(x j)))))
local notation "ambientRectangles" => rectangles((fun j ↦ Aφ (Sₐ(x j))))

include ha hχ he horder hb

local notation "jet(" z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets)
local notation "geometricBlockFor(" ψ ", " z ")" =>
  (∑ m : Fin (jetCount(z)),
    (⟨((f jet(z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (ambientTestAction(ψ) (Sₐ(x jet(z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))
local notation "geometricBlock(" z ")" => geometricBlockFor(φ, z)

omit ha hχ he horder hb in
private theorem spectralStripGeometricKernel_traceNorm_sum_le {W ι : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (S : Finset ι) (A : ι → nuclearEndomorphisms W) :
    traceNorm (∑ i ∈ S, A i) ≤ ∑ i ∈ S, traceNorm (A i) := by
  let : Norm (nuclearEndomorphisms W) := ⟨traceNorm⟩
  have hc := traceNorm_normedSpaceCore (H := W)
  have hzero : traceNorm (0 : nuclearEndomorphisms W) = 0 := (hc.norm_eq_zero_iff 0).mpr rfl
  exact S.le_sum_of_subadditive traceNorm hzero.le hc.toCore.norm_triangle A

omit ha hχ he horder hb in
private theorem spectralStripGeometricKernel_bddAbove_of_rankOne_rows
    {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (N : Z → ℕ) (u : (z : Z) → Fin (N z) → StrongDual ℂ W)
    (v : (z : Z) → Fin (N z) → W)
    (hrows : Summable (fun z ↦ ∑ m : Fin (N z), ‖u z m‖ * ‖v z m‖)) :
    BddAbove (range fun K : Finset Z ↦ traceNorm (∑ z ∈ K, ∑ m : Fin (N z),
      (⟨(u z m).smulRight (v z m), smulRight_mem_nuclearEndomorphisms _ _⟩ :
        nuclearEndomorphisms W))) := by
  classical
  let T (z : Z) (m : Fin (N z)) : nuclearEndomorphisms W :=
    ⟨(u z m).smulRight (v z m), smulRight_mem_nuclearEndomorphisms _ _⟩
  let c (z : Z) : ℝ := ∑ m : Fin (N z), ‖u z m‖ * ‖v z m‖
  let R (z : Z) : nuclearEndomorphisms W := ∑ m : Fin (N z), T z m
  have hc₀ (z : Z) : 0 ≤ c z := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hR (z : Z) : traceNorm (R z) ≤ c z :=
    (spectralStripGeometricKernel_traceNorm_sum_le Finset.univ (T z)).trans_eq
      (Finset.sum_congr rfl fun m _ ↦ traceNorm_smulRight (u z m) (v z m))
  refine ⟨∑' z, c z, ?_⟩
  rintro _ ⟨K, rfl⟩
  change traceNorm (∑ z ∈ K, R z) ≤ ∑' z, c z
  calc
    traceNorm (∑ z ∈ K, R z) ≤ ∑ z ∈ K, traceNorm (R z) := spectralStripGeometricKernel_traceNorm_sum_le K R
    _ ≤ ∑ z ∈ K, c z := Finset.sum_le_sum fun z _ ↦ hR z
    _ ≤ ∑' z, c z := hrows.sum_le_tsum K fun z _ ↦ hc₀ z

/-- Reconstruction of Theorem 10.4.3.5(2), p. 472. Summability of the scalar costs of the actual projected rank-one rows controls every
finite selection of strip zeros in trace norm. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_of_summable_rows
    (hrows : Summable (fun z : zeros(F, χ, a, α) ↦ ∑ m : Fin (jetCount(z)),
      ‖(f jet(z, m)).comp (Θ₀).mkQL‖ * ‖Gₐ (Aφ (Sₐ(x jet(z, m))))‖)) :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) :=
  spectralStripGeometricKernel_bddAbove_of_rankOne_rows (fun z : zeros(F, χ, a, α) ↦ jetCount(z))
    (fun z m ↦ (f jet(z, m)).comp (Θ₀).mkQL) (fun z m ↦ Gₐ (Aφ (Sₐ(x jet(z, m))))) hrows

omit ha hχ he horder hb in
private theorem spectralStripGeometricKernel_eq_of_coords
    {J Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (basis : J → Q) (coords : J → StrongDual ℂ Q) (h : IsSpectralMarkushevichBasis basis coords)
    {v w : Q} (heq : ∀ j, coords j v = coords j w) : v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  have hall : ContinuousLinearMap.apply ℂ ℂ v = ContinuousLinearMap.apply ℂ ℂ w := by
    apply ContinuousLinearMap.ext_on h.2.2.2
    rintro _ ⟨j, rfl⟩
    exact heq j
  exact fun ℓ ↦ DFunLike.congr_fun hall ℓ

local notation "mellinAt(" z ")" =>
  (∫ g : IdeleClassGroup (𝓞 F) F, φ.val g * ideleClassNormTwist (χ (z).val.1)
    (((z).val.2.1 : ℂ) + ((z).val.2.2 : ℂ) * Complex.I) g ∂ideleClassTamagawaMeasure F)

/-- At any strip zero with a single retained jet, its quotient basis vector is an eigenvector
of convolution. The exact geometric output subtracts the corresponding scalar times its lift.
The multiplicities at other sites are unrestricted. -/
theorem spectralStripGeometricKernel_output_eq_sub_of_one_jet
    (z : zeros(F, χ, a, α)) (m : Fin (jetCount(z))) (hcount : jetCount(z) ≤ 1) :
    Gₐ (Aφ (Sₐ(x jet(z, m)))) = Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m)) := by
  let T := spectralConvolution (F := F) a hI hs₀ φ
  let lift := (Θ₀).orthogonal.subtypeL.comp
    (Θ₀).quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoeff := spectralStripConvolution_jetCoefficients a hα hs χ x f hb.1 hb.2 φ
  have heigen : T (x jet(z, m)) = mellinAt(z) • x jet(z, m) := by
    apply spectralStripGeometricKernel_eq_of_coords x f hb.1
    intro j
    let w : zeros(F, χ, a, α) :=
      ⟨(j.val.1, j.val.2.1, j.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα j⟩
    let n : Fin (jetCount(w)) := ⟨j.val.2.2.2, j.property⟩
    change f jet(w, n) (T (x jet(z, m))) = f jet(w, n) (mellinAt(z) • x jet(z, m))
    rw [map_smul, smul_eq_mul]
    by_cases hw : w = z
    · subst z
      have hnm : n = m := Fin.ext (by have := n.isLt; have := m.isLt; omega)
      rw [hnm, hb.1.1, mul_one]
      exact (hcoeff.2 w m).trans (spectralConvolution_mellin_integrable φ (χ w.val.1) _).2
    · have hne : (jet(z, m) : jets) ≠ jet(w, n) := by
        intro heq
        exact hw (Subtype.ext (congrArg (fun i : jets ↦ (i.val.1, i.val.2.1, i.val.2.2.1)) heq).symm)
      rw [hb.1.2.1 _ _ hne, mul_zero]
      exact hcoeff.1 w z hw n m
  have hsec (v : H(F, a, hα, hs)) : (Θ₀).mkQL (lift v) = v :=
    ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _ ((Θ₀).quotientEquivOrthogonal v).property).symm.trans
      ((Θ₀).quotientEquivOrthogonal.symm_apply_apply v)
  have hp := DFunLike.congr_fun (spectralProjection_convolution_factor (F := F) a hα hs₀ φ)
    (lift (x jet(z, m)))
  change Pₐ (Aφ (lift (x jet(z, m)))) = lift (T ((Θ₀).mkQL (lift (x jet(z, m))))) at hp
  rw [hsec, heigen, map_smul] at hp
  exact eq_sub_of_add_eq ((congrArg (Gₐ (Aφ (lift (x jet(z, m)))) + ·) hp.symm).trans
    ((Θ₀).starProjection_add_starProjection_orthogonal _))

local notation "lineEnergy(" z ")" =>
  ((1 / 2 : ℝ) * ∫ t : ℝ, ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F,
    φ.val g * ideleClassNormTwist (χ (z).val.1) ((u : ℂ) * Complex.I) g
      ∂ideleClassTamagawaMeasure F) t‖ ^ 2 * Real.exp (-2 * |t - (z).val.2.2|))

/-- On the line at order two at most one jet survives. The half integral in the energy
majorant uses the actual scalar Mellin multiplier of the test and the translated exponential
envelope of a hyperbolic cardinal function. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy
    (hline : α = 0) (htwo : s = 2)
    (henergy : ∀ (z : zeros(F, χ, a, α)) (m : Fin (jetCount(z))),
      (‖(f jet(z, m)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖) ^ 2 ≤ lineEnergy(z))
    (hscalar : Summable (fun z : zeros(F, χ, a, α) ↦ Real.sqrt lineEnergy(z))) :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) := by
  apply spectralStripGeometricKernel_blocks_bddAbove_of_summable_rows a hα hs φ ha χ eχ e x f hχ he horder hb
  apply hscalar.of_nonneg_of_le (fun z ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  have hz : z.val.2.1 = -α := by linarith only [z.property.1.1, z.property.1.2, hline]
  have hcount : jetCount(z) ≤ 1 := by
    rw [spectralStripMultiplicity_boundary hα (Or.inl hz), spectralBoundaryMultiplicity]
    exact (Nat.min_le_right _ _).trans (Nat.ceil_le.mpr (by norm_num [htwo]))
  calc
    _ ≤ ∑ _m : Fin (jetCount(z)), Real.sqrt lineEnergy(z) :=
      Finset.sum_le_sum fun m _ ↦ by
        rw [spectralStripGeometricKernel_output_eq_sub_of_one_jet a hα hs φ ha χ eχ e x f hχ he horder hb z m hcount]
        exact Real.le_sqrt_of_sq_le (henergy z m)
    _ ≤ Real.sqrt lineEnergy(z) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by exact_mod_cast hcount)

/-- At width zero and order `s ≤ 3` at most one jet survives at each zero, so a bound `B z` on
the squared row cost of every jet at `z`, with `√(B z)` summable over the zeros, bounds the
finite sums of the geometric blocks in trace norm.
Reconstruction: This is `spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy` (#7481)
with the line energy replaced by an arbitrary summable bound and `s = 2` by `s ≤ 3`; order two
enters that proof only through the jet count. The paper gives no estimate for the geometric
component (p. 472). -/
theorem spectralStripGeometricKernel_blocks_bddAbove_of_rowBound
    (hline : α = 0) (hs3 : s ≤ 3) (B : zeros(F, χ, a, α) → ℝ)
    (henergy : ∀ (z : zeros(F, χ, a, α)) (m : Fin (jetCount(z))),
      (‖(f jet(z, m)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖) ^ 2 ≤ B z)
    (hscalar : Summable (fun z : zeros(F, χ, a, α) ↦ Real.sqrt (B z))) :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) := by
  apply spectralStripGeometricKernel_blocks_bddAbove_of_summable_rows a hα hs φ ha χ eχ e x f hχ he
    horder hb
  apply hscalar.of_nonneg_of_le fun z ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  intro z
  have hz : z.val.2.1 = -α := by linarith only [z.property.1.1, z.property.1.2, hline]
  have hcount : jetCount(z) ≤ 1 := by
    rw [spectralStripMultiplicity_boundary hα (Or.inl hz), spectralBoundaryMultiplicity]
    exact (Nat.min_le_right _ _).trans (Nat.ceil_le.mpr (by norm_num; linarith))
  calc
    _ ≤ ∑ _m : Fin (jetCount(z)), Real.sqrt (B z) :=
      Finset.sum_le_sum fun m _ ↦ by
        rw [spectralStripGeometricKernel_output_eq_sub_of_one_jet a hα hs φ ha χ eχ e x f hχ he
          horder hb z m hcount]
        exact Real.le_sqrt_of_sq_le (henergy z m)
    _ ≤ Real.sqrt (B z) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by exact_mod_cast hcount)

omit ha he horder in
/-- At width zero and order two the isometric lift of the basis vector at a strip zero is
`conj (χ ω)` times the hat profile of the log norm, with nodes at the ordinate and at its two
neighbours on the component. -/
private theorem lineTwo_section_profile (hline : α = 0) (htwo : s = 2) (z : zeros(F, χ, a, α))
    (m : Fin (jetCount(z))) :
    ∃ tm tp : ℝ, tm ≤ z.val.2.2 ∧ z.val.2.2 ≤ tp ∧
      (Sₐ(x jet(z, m)) : IdeleClassGroup (𝓞 F) F → ℂ) =ᵐ[ideleClassTamagawaMeasure F]
        fun y ↦ star ((χ z.val.1) y : ℂ) *
          hatProfile (lineTwoScalar F) z.val.2.2 tm tp (logIdeleClassNorm F y) :=
  lineTwo_section_profile_core a hα hI hs₀ χ hχ x f hb jet(z, m) hline htwo

omit ha hχ he horder hb in
/-- Convolution by the test of a vector `conj (χ ω) · (U ∘ L)`, minus the Mellin value
at the zero, is `conj (χ ω)` times the output profile, almost everywhere. -/
private theorem lineTwo_output_ae (z : zeros(F, χ, a, α)) (v : CompactIntervalSobolev
      (ideleClassTamagawaMeasure F) (logIdeleClassNorm F) (-α) α s) (U : ℝ → ℂ)
    (hv : (v : IdeleClassGroup (𝓞 F) F → ℂ) =ᵐ[ideleClassTamagawaMeasure F]
      fun y ↦ star ((χ z.val.1) y : ℂ) * U (logIdeleClassNorm F y)) :
    ((Aφ v - mellinAt(z) • v : CompactIntervalSobolev
      (ideleClassTamagawaMeasure F) (logIdeleClassNorm F) (-α) α s) :
        IdeleClassGroup (𝓞 F) F → ℂ) =ᵐ[ideleClassTamagawaMeasure F]
      fun y ↦ star ((χ z.val.1) y : ℂ) *
        outputProfile (χ z.val.1) φ mellinAt(z) U (logIdeleClassNorm F y) := by
  have hac := lineTwo_ac (F := F) α s
  have hA := hardySobolevTestAction_apply (ideleClassTamagawaMeasure F) (continuousIdeleClassNorm F)
    (-α) α s hI hs₀ φ v
  have hconv (x₀ : IdeleClassGroup (𝓞 F) F) :
      lcaConvolution (ideleClassTamagawaMeasure F) φ.val v x₀ =
        star ((χ z.val.1) x₀ : ℂ) * ∫ y, φ.val y * ((χ z.val.1) y : ℂ) *
          U (logIdeleClassNorm F x₀ - logIdeleClassNorm F y) ∂ideleClassTamagawaMeasure F := by
    have hq := (quasiMeasurePreserving_div_left (ideleClassTamagawaMeasure F) x₀).ae_eq_comp hv
    unfold lcaConvolution
    rw [← integral_const_mul]
    refine integral_congr_ae (hq.mono fun y hy ↦ ?_)
    simp only [Function.comp_apply] at hy
    dsimp only
    rw [show y⁻¹ * x₀ = x₀ / y by rw [div_eq_mul_inv, mul_comm], hy, lineTwo_star_char_div,
      lineTwo_logNorm_div]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_sub (Aφ v) (mellinAt(z) • v)),
    hac.ae_le (Lp.coeFn_smul (mellinAt(z)) v), hA, hv] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, hconv, h4, smul_eq_mul]
  unfold outputProfile
  ring

omit ha he horder in
/-- The hypothesis `henergy` of `spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy` at
width zero and order two, with constant exactly one. -/
theorem lineTwo_henergy (hline : α = 0) (htwo : s = 2) :
    ∀ (z : zeros(F, χ, a, α)) (m : Fin (jetCount(z))),
      (‖(f jet(z, m)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖) ^ 2 ≤ lineEnergy(z) := by
  intro z m
  obtain ⟨tm, tp, hm, hp, hS⟩ :=
    lineTwo_section_profile a hα hs χ x f hχ hb hline htwo z m
  have hout := lineTwo_output_ae a hα hs φ χ z _ _ hS
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hz : z.val.2.1 = 0 := by
    have h := z.property.1
    have h1 := h.1
    have h2 := h.2
    linarith
  have hMz : mellinAt(z) = lineMellin (χ z.val.1) φ z.val.2.2 := by
    simp only [lineMellin, hz, Complex.ofReal_zero, zero_add]
  obtain ⟨hWm, hWc, hWi, hWf⟩ :=
    outputProfile_fourier (χ z.val.1) φ mellinAt(z) (lineTwoScalar F) z.val.2.2 tm tp
  have hnorm := lineTwo_norm_sq' (F := F) hline htwo (Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m)))
    (fun y ↦ star ((χ z.val.1) y : ℂ)) (fun y ↦ by simp) _ hWm hout
  have hfun := lineTwo_functional_norm_sq_le' a hα hI hs₀ χ jet(z, m) (f jet(z, m)) (hb.2 _)
    hline htwo
  obtain ⟨hMd, hMc, hMb⟩ := lineMellin_C1 (χ z.val.1) φ
  have hV (ξ : ℝ) : ∫ τ, ((lineTwoScalar F : ℝ) : ℂ) *
        outputProfile (χ z.val.1) φ mellinAt(z) (hatProfile (lineTwoScalar F) z.val.2.2 tm tp) τ *
        Complex.exp (↑(ξ * τ) * Complex.I) =
      (lineMellin (χ z.val.1) φ ξ - lineMellin (χ z.val.1) φ z.val.2.2) *
        (hatFn z.val.2.2 tm tp ξ : ℂ) := by
    simp_rw [mul_assoc]
    have hc' : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [integral_const_mul, hWf ξ, fourier_hatProfile hc.ne', ← hMz]
    push_cast
    field_simp
  have hhat := lineHatEnergy hMd hMc hMb hm hp
    (V := fun τ ↦ ((lineTwoScalar F : ℝ) : ℂ) *
      outputProfile (χ z.val.1) φ mellinAt(z) (hatProfile (lineTwoScalar F) z.val.2.2 tm tp) τ)
    (continuous_const.mul hWc) (hWi.const_mul _) hV
  have hcW : ∫ τ, ‖((lineTwoScalar F : ℝ) : ℂ) *
        outputProfile (χ z.val.1) φ mellinAt(z) (hatProfile (lineTwoScalar F) z.val.2.2 tm tp) τ‖ ^ 2 *
        (1 + τ ^ 2) =
      (lineTwoScalar F : ℝ) ^ 2 * ∫ τ, ‖outputProfile (χ z.val.1) φ mellinAt(z)
        (hatProfile (lineTwoScalar F) z.val.2.2 tm tp) τ‖ ^ 2 * (1 + τ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    ring
  rw [hcW] at hhat
  exact lineTwo_constants_arith hfun hnorm hhat

omit ha he horder hb in
/-- The hypothesis `hscalar` of `spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy`:
the square roots of the line energies of the strip zeros form a summable family, at every
half-width `α`. The proof, `lineTwo_summable_sqrt_lineEnergy`, follows that of
`spectralStripConvolution_exists_clusterBoundaryData`: the energies decay faster than any power
of the height and of the size of the angular type, and Jensen's formula counts the zeros in
each window of length one. -/
theorem lineTwo_hscalar :
    Summable (fun z : zeros(F, χ, a, α) ↦ Real.sqrt lineEnergy(z)) :=
  lineTwo_summable_sqrt_lineEnergy a α φ χ hχ

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order two, the finite sums of
the blocks `R_z` of `spectralStripGeometricKernel_blocks_bddAbove`, over arbitrary finite sets
of zeros of the strip, are bounded in trace norm.
Deviation: This is the case `α = 0`, `s = 2` of the open statement
`spectralStripGeometricKernel_blocks_bddAbove` (#7406), with the same conclusion; the other
cases stay open.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
proved through the reduction `spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy`
(#7481), whose two hypotheses are `lineTwo_henergy` and `lineTwo_hscalar`. Nothing in the Lean
uses this statement; in the paper the general case is used on pp. 471–474. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_two (hline : α = 0) (htwo : s = 2) :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) :=
  spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy a hα hs φ ha χ eχ e x f hχ he horder hb
    hline htwo (lineTwo_henergy a hα hs φ χ x f hχ hb hline htwo) (lineTwo_hscalar a φ χ hχ)

omit ha hχ he horder hb in
/-- One finite approximation of the lift: for a profile vector `conj (χ ω) · U_{T,c}(L)` whose
coefficients solve the Gram system on a finite set `T` of nodes containing the ordinate, the
output of convolution minus the Mellin value has squared norm at most `c⁻¹` times the energy of
the derivative of the line Mellin transform against the envelope (`fractionalHatEnergy`). -/
theorem lineSob_output_norm_sq_le (hline : α = 0) (hs2 : s < 2) (z : zeros(F, χ, a, α))
    (v : CompactIntervalSobolev (ideleClassTamagawaMeasure F) (logIdeleClassNorm F) (-α) α s)
    (T : Finset ℝ) (hγT : z.val.2.2 ∈ T) (c : ℝ → ℂ)
    (hgram : ∀ u ∈ T, ∑ t ∈ T, c t * ((lineTwoScalar F : ℂ) * (besselKernel (s / 2) (u - t) : ℂ)) =
      if u = z.val.2.2 then 1 else 0)
    (hprof : (v : IdeleClassGroup (𝓞 F) F → ℂ) =ᵐ[ideleClassTamagawaMeasure F]
      fun y ↦ star ((χ z.val.1) y : ℂ) * lineSobProfile s T c (logIdeleClassNorm F y)) :
    ‖Aφ v - mellinAt(z) • v‖ ^ 2 ≤ (∫ t : ℝ, ‖deriv (lineMellin (χ z.val.1) φ) t‖ ^ 2 *
      besselEnvelope (s / 2) (t - z.val.2.2)) / lineTwoScalar F := by
  have hσ0 : 1 / 2 < s / 2 := by linarith
  have hσ1 : s / 2 < 1 := by linarith
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hz : z.val.2.1 = 0 := by
    have h := z.property.1
    have h1 := h.1
    have h2 := h.2
    linarith
  have hMz : mellinAt(z) = lineMellin (χ z.val.1) φ z.val.2.2 := by
    simp only [lineMellin, hz, Complex.ofReal_zero, zero_add]
  obtain ⟨hMd, hMc, hM'b⟩ := lineMellin_C1 (χ z.val.1) φ
  have hMb : ∃ B, ∀ ξ, ‖lineMellin (χ z.val.1) φ ξ‖ ≤ B :=
    ⟨_, lineMellin_norm_le (χ z.val.1) φ⟩
  have hUc := lineSobProfile_continuous s T c
  have hUi := lineSobProfile_integrable hs T c
  have hUb := lineSobProfile_norm_le hs₀ T c
  have hfo := outputProfile_fourier_of_integrable (F := F) (χ z.val.1) φ
    (mellinAt(z)) (U := lineSobProfile s T c) (K := ∑ t ∈ T, ‖c t‖) hUc hUi hUb
  have hWm := hfo.1
  have hWc := hfo.2.1
  have hWi := hfo.2.2.1
  have hWf := hfo.2.2.2
  have hout := lineTwo_output_ae a hα hs φ χ z v _ hprof
  have hnorm : ‖Aφ v - mellinAt(z) • v‖ ^ 2 = (lineTwoScalar F : ℝ) *
      ∫ τ, ‖outputProfile (χ z.val.1) φ mellinAt(z) (lineSobProfile s T c) τ‖ ^ 2 *
        (1 + τ ^ 2) ^ (s / 2) :=
    lineSob_norm_sq' (F := F) (α := α) (s := s) hline (Aφ v - mellinAt(z) • v)
      (fun y ↦ star ((χ z.val.1) y : ℂ)) (fun y ↦ by rw [norm_star, Circle.norm_coe])
      (outputProfile (χ z.val.1) φ mellinAt(z) (lineSobProfile s T c)) hWm hout
  have hV (ξ : ℝ) : ∫ τ, ((lineTwoScalar F : ℝ) : ℂ) *
        outputProfile (χ z.val.1) φ mellinAt(z) (lineSobProfile s T c) τ *
        Complex.exp (↑(ξ * τ) * Complex.I) =
      (lineMellin (χ z.val.1) φ ξ - lineMellin (χ z.val.1) φ z.val.2.2) *
        ∑ t ∈ T, ((lineTwoScalar F : ℝ) : ℂ) * c t * (besselKernel (s / 2) (ξ - t) : ℂ) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, hWf ξ, lineSobProfile_fourier hs T c ξ, ← hMz]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hgram' : ∀ u ∈ T, ∑ t ∈ T, ((lineTwoScalar F : ℝ) : ℂ) * c t *
      (besselKernel (s / 2) (u - t) : ℂ) = if u = z.val.2.2 then 1 else 0 := fun u hu ↦
    (Finset.sum_congr rfl fun t _ ↦ by ring).trans (hgram u hu)
  have hhat := fractionalHatEnergy hσ0 hσ1 hγT (fun t ↦ ((lineTwoScalar F : ℝ) : ℂ) * c t)
    hgram' hMd hMc hMb hM'b
    (V := fun τ ↦ ((lineTwoScalar F : ℝ) : ℂ) *
      outputProfile (χ z.val.1) φ mellinAt(z) (lineSobProfile s T c) τ)
    (continuous_const.mul hWc) (hWi.const_mul _) hV
  have hcW : ∫ τ, ‖((lineTwoScalar F : ℝ) : ℂ) *
        outputProfile (χ z.val.1) φ mellinAt(z) (lineSobProfile s T c) τ‖ ^ 2 *
        (1 + τ ^ 2) ^ (s / 2) =
      (lineTwoScalar F : ℝ) ^ 2 * ∫ τ, ‖outputProfile (χ z.val.1) φ mellinAt(z)
        (lineSobProfile s T c) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    ring
  have hI2 := hcW.symm.trans_le hhat
  rw [hnorm, le_div_iff₀ hc]
  calc (lineTwoScalar F : ℝ) * (∫ τ, ‖outputProfile (χ z.val.1) φ mellinAt(z)
        (lineSobProfile s T c) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) * (lineTwoScalar F : ℝ) =
        (lineTwoScalar F : ℝ) ^ 2 * ∫ τ, ‖outputProfile (χ z.val.1) φ mellinAt(z)
          (lineSobProfile s T c) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) := by ring
    _ ≤ _ := hI2

local notation "sobEnergy(" z ")" =>
  (besselKernel (s / 2) 0 * ∫ t : ℝ, ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F,
    φ.val g * ideleClassNormTwist (χ (z).val.1) ((u : ℂ) * Complex.I) g
      ∂ideleClassTamagawaMeasure F) t‖ ^ 2 * besselEnvelope (s / 2) (t - (z).val.2.2))

omit ha he horder in
/-- The row bound for the reduction `spectralStripGeometricKernel_blocks_bddAbove_of_rowBound`
at width zero and order `1 < s < 2`: the squared row of a strip zero is at most `k_{s/2}(0)`
times the energy of the derivative of the line Mellin transform against the envelope
`besselEnvelope (s/2)` translated to the ordinate. For each finite set of zeros of the
component, the projection of the lift onto the span of their Riesz vectors is a profile vector
(`lineSob_section_approx`) whose output obeys `lineSob_output_norm_sq_le`; the bound passes to
the lift, the limit of the projections, by continuity of convolution. -/
theorem lineSob_henergy (hline : α = 0) (hs2 : s < 2) :
    ∀ (z : zeros(F, χ, a, α)) (m : Fin (jetCount(z))),
      (‖(f jet(z, m)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖) ^ 2 ≤ sobEnergy(z) := by
  classical
  intro z m
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∫ t : ℝ, ‖deriv (lineMellin (χ z.val.1) φ) t‖ ^ 2 *
      besselEnvelope (s / 2) (t - z.val.2.2) := ⟨_, rfl⟩
  -- The row factor.
  have hfun := lineSob_functional_norm_sq_le' a hα hI hs₀ χ jet(z, m) (f jet(z, m)) (hb.2 _)
    hline hs (by linarith)
  -- The projections onto finite Riesz spans, and the bound for each of them.
  obtain ⟨v, hv, hvS⟩ := lineSob_section_approx a hα hI hs₀ χ hχ x f hb jet(z, m) hline hs hs2
  have hS (S : Finset (spectralLineZeroOrdinates (χ z.val.1) a)) :
      ‖Aφ (v S) - mellinAt(z) • v S‖ ^ 2 ≤ E / lineTwoScalar F := by
    obtain ⟨T, hγT, c, hgram, hprof⟩ := hvS S
    rw [hE]
    exact lineSob_output_norm_sq_le a hα hs φ χ hline hs2 z (v S) T hγT c hgram hprof
  -- The limit along the finite sets of zeros.
  have hcont : Continuous fun w : CompactIntervalSobolev (ideleClassTamagawaMeasure F)
      (logIdeleClassNorm F) (-α) α s ↦ ‖Aφ w - mellinAt(z) • w‖ ^ 2 :=
    (((map_continuous (Aφ)).sub (continuous_const_smul _)).norm).pow 2
  have hout : ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖ ^ 2 ≤
      E / lineTwoScalar F :=
    le_of_tendsto' ((hcont.tendsto _).comp hv) hS
  -- The row.
  have hk0 : 0 ≤ (lineTwoScalar F : ℝ) * besselKernel (s / 2) 0 :=
    (sq_nonneg _).trans hfun
  calc (‖(f jet(z, m)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖) ^ 2 =
        ‖(f jet(z, m)).comp (Θ₀).mkQL‖ ^ 2 *
          ‖Aφ (Sₐ(x jet(z, m))) - mellinAt(z) • Sₐ(x jet(z, m))‖ ^ 2 := by ring
    _ ≤ ((lineTwoScalar F : ℝ) * besselKernel (s / 2) 0) * (E / lineTwoScalar F) :=
        mul_le_mul hfun hout (sq_nonneg _) hk0
    _ = besselKernel (s / 2) 0 * E := by
        field_simp
    _ = sobEnergy(z) := by rw [hE]; rfl

omit ha he horder hb in
/-- The square roots of the bounds `sobEnergy` of the strip zeros form a summable family, at
every half-width `α` and every order `1 < s < 2`: the case `w = k_{s/2}(0) · besselEnvelope (s/2)`
of `line_summable_sqrt_weightedEnergy`, whose moments are finite by
`integrable_pow_mul_besselEnvelope`. -/
theorem lineSob_hscalar (hs1 : 1 < s) (hs2 : s < 2) :
    Summable (fun z : zeros(F, χ, a, α) ↦ Real.sqrt sobEnergy(z)) := by
  have hσ0 : 1 / 2 < s / 2 := by linarith
  have hσ1 : s / 2 < 1 := by linarith
  have hk0 := besselKernel_zero_nonneg (s / 2)
  refine (line_summable_sqrt_weightedEnergy a α φ χ hχ
    (fun v ↦ besselKernel (s / 2) 0 * besselEnvelope (s / 2) v)
    (fun v ↦ mul_nonneg hk0 (besselEnvelope_nonneg hσ0 hσ1 v)) fun N ↦ ?_).congr fun z ↦ ?_
  · refine ((integrable_pow_mul_besselEnvelope hσ0 hσ1 N).const_mul
      (besselKernel (s / 2) 0)).congr (ae_of_all _ fun v ↦ ?_)
    dsimp only
    ring
  · rw [← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order `1 < s < 2`, the
finite sums of the blocks `R_z` of `spectralStripGeometricKernel_blocks_bddAbove`, over
arbitrary finite sets of zeros of the strip, are bounded in trace norm.
Deviation: This is the case `α = 0`, `1 < s < 2` of the open statement
`spectralStripGeometricKernel_blocks_bddAbove` (#7406), with the same conclusion; the case
`s = 2` is `spectralStripGeometricKernel_blocks_bddAbove_line_two`, and the other cases stay
open.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
proved through the reduction `spectralStripGeometricKernel_blocks_bddAbove_of_rowBound`, whose
two hypotheses are `lineSob_henergy` and `lineSob_hscalar`. At order `s` the Sobolev form on
the line is the Bessel form of order `s/2`, which is non-local for `s < 2`, so the explicit
three-term lift of the case `s = 2` is replaced by the projections onto finite spans of Riesz
vectors and the minimum-norm interpolation estimate `fractionalHatEnergy`. Nothing in the Lean
uses this statement; in the paper the general case is used on pp. 471–474. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_lt_two (hline : α = 0) (hs2 : s < 2) :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) :=
  spectralStripGeometricKernel_blocks_bddAbove_of_rowBound a hα hs φ ha χ eχ e x f hχ he horder hb
    hline (by linarith) _ (lineSob_henergy a hα hs φ χ x f hχ hb hline hs2)
    (lineSob_hscalar a φ χ hχ hs hs2)

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order `1 < s ≤ 2`, the
finite sums of the blocks `R_z` of `spectralStripGeometricKernel_blocks_bddAbove`, over
arbitrary finite sets of zeros of the strip, are bounded in trace norm.
Deviation: This is the case `α = 0`, `1 < s ≤ 2` of the open statement
`spectralStripGeometricKernel_blocks_bddAbove` (#7406), with the same conclusion: the union of
`spectralStripGeometricKernel_blocks_bddAbove_line_lt_two` and
`spectralStripGeometricKernel_blocks_bddAbove_line_two`. The other cases stay open. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_le_two (hline : α = 0) (hs2 : s ≤ 2) :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) := by
  rcases hs2.lt_or_eq with hlt | heq
  · exact spectralStripGeometricKernel_blocks_bddAbove_line_lt_two a hα hs φ ha χ eχ e x f hχ he
      horder hb hline hlt
  · exact spectralStripGeometricKernel_blocks_bddAbove_line_two a hα hs φ ha χ eχ e x f hχ he
      horder hb hline heq


/-- Paper: Theorem 10.4.3.5(2), p. 472. For each zero `z` of the strip, let `R_z` be the
finite-rank operator `v ↦ ∑ₘ f_{z,m}(q v) • P^geom_a(A(φ)(S_a x_{z,m}))` on the Sobolev space,
summed over the jets kept at `z`; here `q` is the quotient map and `S_a` its isometric section.
The finite sums of the `R_z`, over arbitrary finite sets of zeros, are bounded in trace norm.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is the
geometric analogue of the bound that `spectralStripConvolution_traceCauchy` obtains for the
quotient sums; with `traceClass_blockSums_tails_of_bddAbove` it implies
`spectralStripGeometricKernel_cauchy`. It asks for more than that statement: summability of
the blocks in every order, where the theorem needs convergence along its rectangles only. It
is equivalent to the summability, for every compact
operator `U`, of `z ↦ ∑ₘ f_{z,m}(q(U(P^geom_a(A(φ)(S_a x_{z,m})))))`, by uniform boundedness.
Gap: No bound is known for the geometric output of convolution on the biorthogonal vectors,
that is, for the part of `A(φ)(S_a x_{z,m})` outside the spectral subspace; the bound
(10.4.2.34) on p. 464 does not give one. The statement implies that `P^geom_a ∘ A(φ) ∘ P^spec_a`
is nuclear on the Sobolev space, which is not known either. Nothing in the Lean uses this statement, and it is not
known how it connects with the rest of the proof in Lean; in the paper it is used on pp. 471–474. -/
theorem spectralStripGeometricKernel_blocks_bddAbove :
    BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlock(z))) := by
  sorry

/-- Paper: Theorem 10.4.3.5(2), p. 472. At positive twist and Sobolev order above one, the
geometric projections of the corrected ambient rectangles are Cauchy in the completed
projective tensor product.
Deviation: For the operator in (10.4.3.45), convolution acts on the orthogonal output lift.
The rectangles use injections of the actual strip zeros and the strict §10.2 boundary cutoff.
Reconstruction: This is the geometric component of the convergence claimed on pp. 472–473,
with the operator order repaired in §10.4.3. The paper gives no separate geometric estimate.
Proved here (#7427) from the open statement `spectralStripGeometricKernel_blocks_bddAbove`
and `traceClass_blockSums_tails_of_bddAbove`, which is proved (#7459). The quotient estimates
control the spectral component only, and the bound (10.4.2.34) on p. 464 gives no bound
tending to zero for these projective tails. Nothing in the Lean outside this file uses this
statement, and it is not known how it connects with the rest of the proof in Lean; in the
paper it is used on pp. 471–474. -/
theorem spectralStripGeometricKernel_cauchy : Cauchy (Filter.map geometricRectangles atTop) :=
  spectralStripGeometricKernel_cauchy_of_blocks
    (modulatedIntervalSobolev_dual (continuousIdeleClassNorm F : IdeleClassGroup (𝓞 F) F →ₜ* ℝ≥0ˣ)
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (ideleClassTamagawaMeasure F)
      (-α) α s hI hs₀).exists.choose.toContinuousLinearEquiv.toContinuousLinearMap
    (Θ₀).mkQL e _ _ _ f _ (fun _ ↦ rfl)
    (spectralStripGeometricKernel_blocks_bddAbove a hα hs φ ha χ eχ e x f hχ he horder hb)

/-- Paper: Theorem 10.4.3.5(2)–(3), p. 472. The corrected ambient net converges to a kernel
representing convolution after projection (p. 473) exactly when its geometric rectangles are Cauchy.
Deviation: Both conclusions concern the same ambient rectangles, with convolution on the output
and the repaired indexing of §10.4.3.
Reconstruction: The equivalence identifies exactly what the geometric estimate on pp. 471–473 must supply. -/
theorem spectralStripAmbientKernel_exists_iff_geometric_cauchy :
    (∃ K, Tendsto ambientRectangles atTop (𝓝 K) ∧
      sobolevProjectiveKernelOperator (F := F) hα hs₀ K = (Aφ).comp Pₐ) ↔
      Cauchy (Filter.map geometricRectangles atTop) := by
  constructor
  · rintro ⟨K, hK, _⟩
    exact cauchy_rectangles_map_output e _ _ _ (fun j ↦ Aφ (Sₐ(x j))) Gₐ hK
  · intro hgeom
    exact (spectralStripAmbientKernel_tendsto (F := F) a hα hs φ ha χ eχ e x f hχ he horder hb hgeom).imp
      fun K hK ↦ ⟨hK, spectralStripAmbientKernel_operator (F := F) a hα hs φ ha χ eχ e x f hχ he horder hb K hK⟩

/-- Paper: Theorem 10.4.3.5(2)–(3), p. 472. The isolated geometric Cauchy estimate supplies
the limit and the operator identity (10.4.3.45) on p. 473.
Deviation: The ambient tensors use the repaired output action and strip indexing of §10.4.3. -/
theorem spectralStripAmbientKernel_exists :
    ∃ K, Tendsto ambientRectangles atTop (𝓝 K) ∧
      sobolevProjectiveKernelOperator (F := F) hα hs₀ K = (Aφ).comp Pₐ :=
  (spectralStripAmbientKernel_exists_iff_geometric_cauchy a hα hs φ ha χ eχ e x f hχ he horder hb).mpr
    (spectralStripGeometricKernel_cauchy a hα hs φ ha χ eχ e x f hχ he horder hb)

/-- Paper: Theorem 10.4.3.5(2), p. 472. At every positive width, the open statement
`spectralStripGeometricKernel_blocks_bddAbove` implies a bound on how close a simple zero and
another zero of the same angular type can be, relative to the derivative of the Mellin transform
of the test, at every Sobolev order `s > 1`. There is `C` with the following property. Let `z` be
a simple zero at the point `b + iγ`, with `|b| ≤ α/4`, and let `z' ≠ z` be a zero of the same
angular type `ω` at a point `b' + iγ'` within `α/8` of it. Then the derivative at `b + iγ` of
`M(w) = ∫ φ · twist(χ ω)(w)`, the eigenvalue `mellinAt` of convolution, satisfies
`|M'(b + iγ)| ≤ C |(b' + iγ') - (b + iγ)|`. Here `C = 8 B (I₊ / I₋)^{1/2} / α²`, where `B`
bounds the trace norms in `hbdd`, `I₊ = ∫ e^{-α|τ|/2} dτ` and
`I₋ = ∫ e^{-4α|τ|} (1 + τ²)^{-s/2} dτ`; it depends on `α`, `s` and `B`, and on the test only
through `B`. No such bound is known, so the open statement cannot be proved at positive width
without new information on the spacing of zeros.
Deviation: This is a consequence of the case `α > 0` of the open statement, which keeps its
`sorry`; the hypothesis `hbdd` is that statement's conclusion.
Reconstruction: The paper gives no estimate for the geometric component (p. 472) and does not
state this bound. It is derived from the block of the single zero `z` by `stripSpacing_core`:
the block is rank one, so `‖f_z ∘ q‖ · ‖y‖ ≤ B` for `y = A(φ) S_a x_z - M(z) S_a x_z`, and
`‖f_z ∘ q‖` is at least the norm of the Riesz vector of the jet of `z`. The transform
`G(w) = ⟨R_w, y⟩` of `y` equals `(M(w) - M(z)) F(w)`, where `F(w) = ∫ S_a x_z · χ_ω |·|^w`
(`stripSpacing_conv`); it is holomorphic on the strip `|Re w| < α`, bounded on the disc of radius
`α/2` about `z` by the row bound, and vanishes at `z` and `z'`, because `F(z) = 1` and `F(z') = 0`
by biorthogonality. Since `G'(z) = M'(z)`, the Schwarz lemma gives the bound. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_pos_width_spacing (hpos : 0 < α)
    (hbdd : BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦
      traceNorm (∑ z ∈ K, geometricBlock(z)))) :
    ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) = 1 → |z.val.2.1| ≤ α / 4 →
      ‖((z'.val.2.1 : ℂ) + (z'.val.2.2 : ℂ) * Complex.I) -
        ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)‖ ≤ α / 8 →
      ‖deriv (fun w : ℂ ↦ ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
          ideleClassNormTwist (χ z.val.1) w g ∂ideleClassTamagawaMeasure F)
          ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)‖ ≤
        C * ‖((z'.val.2.1 : ℂ) + (z'.val.2.2 : ℂ) * Complex.I) -
          ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)‖ := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨C, hC⟩ := stripSpacing_core a hα hI hs₀ hpos φ χ x f hb B
  refine ⟨C, fun z z' hsame hne hz1 hb4 hclose ↦ ?_⟩
  have hzi : z.val.2.1 ∈ Ioo (-α) α := abs_lt.mp (by linarith)
  have hz'i : z'.val.2.1 ∈ Ioo (-α) α := by
    have h1 := Complex.abs_re_le_norm (((z'.val.2.1 : ℂ) + (z'.val.2.2 : ℂ) * Complex.I) -
      ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub z'.val.2.1 z.val.2.1
    exact abs_lt.mp (by linarith)
  have hcount : jetCount(z) = 1 := by
    rw [spectralStripMultiplicity_interior hzi, hz1]
    rfl
  let m₀ : Fin (jetCount(z)) := ⟨0, by rw [hcount]; norm_num⟩
  let m₀' : Fin (jetCount(z')) :=
    ⟨0, stripSpacing_zero_lt_multiplicity (χ z'.val.1) hz'i z'.property.2⟩
  -- The row bound at `z`: the block of a one-jet zero is rank one.
  have hrow : ‖(f jet(z, m₀)).comp (Θ₀).mkQL‖ *
      ‖Aφ (Sₐ(x jet(z, m₀))) - mellinAt(z) • Sₐ(x jet(z, m₀))‖ ≤ B := by
    have h1 : traceNorm (∑ w ∈ ({z} : Finset zeros(F, χ, a, α)), geometricBlock(w)) ≤ B :=
      hB ⟨{z}, rfl⟩
    rw [Finset.sum_singleton] at h1
    have hsum : geometricBlock(z) =
        (⟨((f jet(z, m₀)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ (Sₐ(x jet(z, m₀))))),
          smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _) := by
      refine Finset.sum_eq_single m₀ (fun m _ hm ↦ absurd (Fin.ext ?_) hm) (by simp)
      have := lt_of_lt_of_eq m.isLt hcount
      change m.val = 0
      omega
    rw [hsum, traceNorm_smulRight, spectralStripGeometricKernel_output_eq_sub_of_one_jet a hα hs
      φ ha χ eχ e x f hχ he horder hb z m₀ hcount.le] at h1
    exact h1
  have hne' : ((z'.val.2.1 : ℂ) + (z'.val.2.2 : ℂ) * Complex.I) ≠
      ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I) := by
    intro h
    apply hne
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add] at hre him
    exact Subtype.ext (Prod.ext hsame (Prod.ext hre him))
  exact hC jet(z, m₀) jet(z', m₀') hsame rfl rfl hne' hb4 hclose hrow

/-- The spacing bound on the line for a given Hölder integral: at width zero and order `s > 3`,
if `∫ τ² |e^{iδτ} - 1|² / (1 + τ²)^{s/2} ≤ K |δ|^{2β}` for every `δ`, the open statement implies
`|M'(γ)| ≤ C |γ' - γ|^β` for every simple zero and every other zero of its angular type, with
`C = 2 B (K / I₀)^{1/2}` and `I₀ = ∫ (1 + τ²)^{-s/2}`. -/
private theorem spectralStripGeometricKernel_blocks_bddAbove_line_holder_of (hline : α = 0)
    (hs3 : 3 < s)
    (hbdd : BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦
      traceNorm (∑ z ∈ K, geometricBlock(z))))
    {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
        (intervalSobolevDensity (-α) α s τ)⁻¹ ≤ K * |δ| ^ (2 * β)) :
    ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) = 1 →
      ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
          ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂ideleClassTamagawaMeasure F)
          z.val.2.2‖ ≤ C * |z'.val.2.2 - z.val.2.2| ^ β := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨C, hC⟩ := stripSpacing_line_core a hα hI hs₀ hline hs3 φ χ x f hb B K β hK hβ hhol
  refine ⟨C, fun z z' hsame hne hz1 ↦ ?_⟩
  have hline0 (w : zeros(F, χ, a, α)) : w.val.2.1 = 0 := by
    linarith only [w.property.1.1, w.property.1.2, hline]
  have hbd (w : zeros(F, χ, a, α)) : w.val.2.1 = -α ∨ w.val.2.1 = α :=
    Or.inl (by linarith only [w.property.1.1, w.property.1.2, hline])
  have hcount : jetCount(z) = 1 := by
    have hN : (order(χ, a, z.val)).untop₀.toNat = 1 := by rw [hz1]; rfl
    rw [spectralStripMultiplicity_boundary hα (hbd z), spectralBoundaryMultiplicity, hN]
    exact min_eq_left (Nat.lt_ceil.mpr (by push_cast; linarith))
  let m₀ : Fin (jetCount(z)) := ⟨0, by rw [hcount]; norm_num⟩
  let m₀' : Fin (jetCount(z')) :=
    ⟨0, stripSpacing_zero_lt_multiplicity_boundary (χ z'.val.1) hα (hbd z') hs z'.property.2⟩
  -- The row bound at `z`: the block of a one-jet zero is rank one.
  have hrow : ‖(f jet(z, m₀)).comp (Θ₀).mkQL‖ *
      ‖Aφ (Sₐ(x jet(z, m₀))) - mellinAt(z) • Sₐ(x jet(z, m₀))‖ ≤ B := by
    have h1 : traceNorm (∑ w ∈ ({z} : Finset zeros(F, χ, a, α)), geometricBlock(w)) ≤ B :=
      hB ⟨{z}, rfl⟩
    rw [Finset.sum_singleton] at h1
    have hsum : geometricBlock(z) =
        (⟨((f jet(z, m₀)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ (Sₐ(x jet(z, m₀))))),
          smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _) := by
      refine Finset.sum_eq_single m₀ (fun m _ hm ↦ absurd (Fin.ext ?_) hm) (by simp)
      have := lt_of_lt_of_eq m.isLt hcount
      change m.val = 0
      omega
    rw [hsum, traceNorm_smulRight, spectralStripGeometricKernel_output_eq_sub_of_one_jet a hα hs
      φ ha χ eχ e x f hχ he horder hb z m₀ hcount.le] at h1
    exact h1
  have hMz : mellinAt(z) = ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
      ideleClassNormTwist (χ z.val.1) ((z.val.2.2 : ℂ) * Complex.I) g
        ∂ideleClassTamagawaMeasure F := by
    simp only [hline0 z, Complex.ofReal_zero, zero_add]
  rw [hMz] at hrow
  have hne' : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hline0 z').trans (hline0 z).symm) h)))
  exact hC jet(z, m₀) jet(z', m₀') hsame rfl rfl hne' hrow

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order four, the open statement
`spectralStripGeometricKernel_blocks_bddAbove` implies a bound on how close a simple zero and any
other zero of the same angular type can be, with no hypothesis on the other zeros. There is `C`
with the following property. Let `z` be a simple zero at ordinate `γ` and `z' ≠ z` a zero of the
same angular type `ω` at ordinate `γ'`. Then the derivative at `γ` of
`M(u) = ∫ φ · twist(χ ω)(u i)`, the Mellin transform of the test on the line, satisfies
`|M'(γ)| ≤ C |γ' - γ|^{1/2}`. Here `C = 2 B (5π / I₀)^{1/2}`, where `B` bounds the trace norms in
`hbdd` and `I₀ = ∫ (1 + τ²)^{-2} dτ = π/2`, so `C = 2√10 B`; it depends on the test only through
`B`. No such bound is known.
Deviation: This is a consequence of the case `α = 0`, `s = 4` of the open statement, which keeps
its `sorry`; the hypothesis `hbdd` is that statement's conclusion.
Reconstruction: The paper gives no estimate for the geometric component (p. 472) and does not
state this bound. It is derived from the block of the single zero `z` by
`stripSpacing_line_core`: with `y = A(φ) S_a x_z - M(γ) S_a x_z`, the row bound gives
`‖y‖ ≤ B / ‖R_γ‖`, and the transform `G(t) = ∫ y χ_ω e^{itL} = (M(t) - M(γ)) F(t)` vanishes at `γ`
and `γ'` and has `G'(γ) = M'(γ)`. Its derivative is the pairing of `y` with `iL χ_ω e^{itL}`,
which is Hölder of order `1/2` because `∫ τ² |e^{iδτ} - 1|² (1 + τ²)^{-2} ≤ 5π |δ|`
(`stripSpacing_line_four_holder`); Rolle's theorem for the real and imaginary parts of `G` on
`[γ, γ']` gives the bound. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_four_holder_spacing (hline : α = 0)
    (hfour : s = 4)
    (hbdd : BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦
      traceNorm (∑ z ∈ K, geometricBlock(z)))) :
    ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) = 1 →
      ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
          ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂ideleClassTamagawaMeasure F)
          z.val.2.2‖ ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((1 : ℝ) / 2) :=
  spectralStripGeometricKernel_blocks_bddAbove_line_holder_of a hα hs φ ha χ eχ e x f hχ he
    horder hb hline (by rw [hfour]; norm_num) hbdd (by positivity) (by norm_num)
    (stripSpacing_line_four_holder' hline hfour)

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and every Sobolev order `s > 3`, the open
statement `spectralStripGeometricKernel_blocks_bddAbove` implies a Hölder spacing bound, with no
hypothesis on the other zeros. Let `0 ≤ β ≤ 1` with `2β < s - 3`. There is `C` with the following
property. Let `z` be a simple zero at ordinate `γ` and `z' ≠ z` a zero of the same angular type
`ω` at ordinate `γ'`. Then the derivative at `γ` of `M(u) = ∫ φ · twist(χ ω)(u i)` satisfies
`|M'(γ)| ≤ C |γ' - γ|^β`. Here `C = 2 B (K / I₀)^{1/2}`, where `B` bounds the trace norms in
`hbdd`, `K = 4^{1-β} ∫ (1 + τ²)^{-(s-2-2β)/2} dτ` and `I₀ = ∫ (1 + τ²)^{-s/2} dτ`; it depends on
`s`, `β` and `B` only. For `s > 5` this is the Lipschitz bound `β = 1`. No such bound is known.
Deviation: This is a consequence of the case `α = 0`, `s > 3` of the open statement, which keeps
its `sorry`; the hypothesis `hbdd` is that statement's conclusion. The exponent `(s - 3)/2` itself,
for `3 < s < 5`, needs a sharper estimate of the Hölder integral; at `s = 4` it is
`spectralStripGeometricKernel_blocks_bddAbove_line_four_holder_spacing`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472) and does not
state this bound. The proof is that of
`spectralStripGeometricKernel_blocks_bddAbove_line_four_holder_spacing`, with the Hölder estimate
`∫ τ² |e^{iδτ} - 1|² (1 + τ²)^{-s/2} ≤ K |δ|^{2β}` of `stripSpacing_line_holder`, from
`|e^{iθ} - 1|² ≤ 4^{1-β} |θ|^{2β}`. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_holder_spacing (hline : α = 0)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβs : 2 * β < s - 3)
    (hbdd : BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦
      traceNorm (∑ z ∈ K, geometricBlock(z)))) :
    ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) = 1 →
      ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
          ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂ideleClassTamagawaMeasure F)
          z.val.2.2‖ ≤ C * |z'.val.2.2 - z.val.2.2| ^ β := by
  obtain ⟨K, hK, hhol⟩ := stripSpacing_line_holder' hline hβ0 hβ1 hβs
  exact spectralStripGeometricKernel_blocks_bddAbove_line_holder_of a hα hs φ ha χ eχ e x f hχ he
    horder hb hline (by linarith) hbdd hK hβ0 hhol

/-- The data of the near-constancy and spacing bounds at width zero and order `2 < s ≤ 3`, in
terms of jets. Every strip zero `w` keeps exactly one jet, `jet(w, 0)`, by the boundary cutoff
`⌈(s - 1)/2⌉ = 1`. If the finite block sums are bounded by `B` in trace norm, the row of the jet
of `z` is at most `B`, with the eigenvalue `mellinAt(z)` written as `lineMellin`. If `z' ≠ z` is a
zero of the same type and every other zero of that type is at distance at least `δ` from `z`, the
two jets have distinct ordinates and every other jet of that type is at distance at least `δ`. -/
private theorem spectralStripGeometricKernel_line_jets_of_le_three (hline : α = 0) (hs3 : s ≤ 3) {B : ℝ}
    (hB : ∀ K : Finset zeros(F, χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(z)) ≤ B) {δ : ℝ}
    (z z' : zeros(F, χ, a, α)) (hsame : z'.val.1 = z.val.1) (hne : z' ≠ z)
    (hiso : ∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
      δ ≤ |w.val.2.2 - z.val.2.2|) :
    ∃ (m₀ : Fin (jetCount(z))) (_ : Fin (jetCount(z'))),
      z'.val.2.2 ≠ z.val.2.2 ∧
      (∀ l : jets, l.val.1 = z.val.1 → l.val.2.2.1 ≠ z.val.2.2 → l.val.2.2.1 ≠ z'.val.2.2 →
        δ ≤ |l.val.2.2.1 - z.val.2.2|) ∧
      ‖(f jet(z, m₀)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m₀))) - lineMellin (χ z.val.1) φ z.val.2.2 • Sₐ(x jet(z, m₀))‖ ≤ B := by
  have hline0 (w : zeros(F, χ, a, α)) : w.val.2.1 = 0 := by
    linarith only [w.property.1.1, w.property.1.2, hline]
  have hbd (w : zeros(F, χ, a, α)) : w.val.2.1 = -α ∨ w.val.2.1 = α :=
    Or.inl (by linarith only [w.property.1.1, w.property.1.2, hline])
  have hpos (w : zeros(F, χ, a, α)) : 0 < jetCount(w) :=
    stripSpacing_zero_lt_multiplicity_boundary (χ w.val.1) hα (hbd w) hs w.property.2
  have hcount : jetCount(z) = 1 := by
    refine le_antisymm ?_ (hpos z)
    rw [spectralStripMultiplicity_boundary hα (hbd z), spectralBoundaryMultiplicity]
    exact (Nat.min_le_right _ _).trans (Nat.ceil_le.mpr (by norm_num; linarith))
  let m₀ : Fin (jetCount(z)) := ⟨0, hpos z⟩
  refine ⟨m₀, ⟨0, hpos z'⟩, fun h ↦ hne (Subtype.ext (Prod.ext hsame
    (Prod.ext ((hline0 z').trans (hline0 z).symm) h))), fun l hl1 hlz hlz' ↦ ?_, ?_⟩
  · -- The isolation of `z` among the zeros of its type, read on the jets.
    let w : zeros(F, χ, a, α) :=
      ⟨(l.val.1, l.val.2.1, l.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα l⟩
    exact hiso w hl1 (fun h ↦ hlz (congrArg (fun v : zeros(F, χ, a, α) ↦ v.val.2.2) h))
      (fun h ↦ hlz' (congrArg (fun v : zeros(F, χ, a, α) ↦ v.val.2.2) h))
  -- The row bound at `z`: the block of a one-jet zero is rank one.
  have hrow : ‖(f jet(z, m₀)).comp (Θ₀).mkQL‖ *
      ‖Aφ (Sₐ(x jet(z, m₀))) - mellinAt(z) • Sₐ(x jet(z, m₀))‖ ≤ B := by
    have h1 : traceNorm (∑ w ∈ ({z} : Finset zeros(F, χ, a, α)), geometricBlock(w)) ≤ B :=
      hB {z}
    rw [Finset.sum_singleton] at h1
    have hsum : geometricBlock(z) =
        (⟨((f jet(z, m₀)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ (Sₐ(x jet(z, m₀))))),
          smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _) := by
      refine Finset.sum_eq_single m₀ (fun m _ hm ↦ absurd (Fin.ext ?_) hm) (by simp)
      have := lt_of_lt_of_eq m.isLt hcount
      change m.val = 0
      omega
    rw [hsum, traceNorm_smulRight, spectralStripGeometricKernel_output_eq_sub_of_one_jet a hα hs
      φ ha χ eχ e x f hχ he horder hb z m₀ hcount.le] at h1
    exact h1
  have hMz : mellinAt(z) = lineMellin (χ z.val.1) φ z.val.2.2 := by
    simp only [lineMellin, hline0 z, Complex.ofReal_zero, zero_add]
  rwa [hMz] at hrow

/-- The one-jet reduction in the fractional-order case. -/
private theorem spectralStripGeometricKernel_line_mid_jets (hline : α = 0) (hs3 : s < 3) {B : ℝ}
    (hB : ∀ K : Finset zeros(F, χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(z)) ≤ B) {δ : ℝ}
    (z z' : zeros(F, χ, a, α)) (hsame : z'.val.1 = z.val.1) (hne : z' ≠ z)
    (hiso : ∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
      δ ≤ |w.val.2.2 - z.val.2.2|) :
    ∃ (m₀ : Fin (jetCount(z))) (_ : Fin (jetCount(z'))),
      z'.val.2.2 ≠ z.val.2.2 ∧
      (∀ l : jets, l.val.1 = z.val.1 → l.val.2.2.1 ≠ z.val.2.2 → l.val.2.2.1 ≠ z'.val.2.2 →
        δ ≤ |l.val.2.2.1 - z.val.2.2|) ∧
      ‖(f jet(z, m₀)).comp (Θ₀).mkQL‖ *
        ‖Aφ (Sₐ(x jet(z, m₀))) - lineMellin (χ z.val.1) φ z.val.2.2 • Sₐ(x jet(z, m₀))‖ ≤ B :=
  spectralStripGeometricKernel_line_jets_of_le_three a hα hs φ ha χ eχ e x f hχ he horder hb hline hs3.le hB z z' hsame hne hiso

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order `2 < s < 3`, the open
statement `spectralStripGeometricKernel_blocks_bddAbove` forces the Mellin transform of the test
to be nearly constant next to every close pair of zeros of one angular type, with constants
that do not depend on the configuration of the other zeros. There are `C`, `A₁` and `a₀ > 0`,
chosen before the bound `B` and the zeros (in the proof they depend on `s` and `δ` only), with
the following property. Let `B` bound the trace norms of the
finite block sums. Let `z` and `z' ≠ z` be zeros of the same angular type `ω` at ordinates `γ`
and `γ'` with `|γ' - γ| ≤ δ/4`, and let every other zero of that type be at distance at least
`δ` from `γ`. Let `M(u) = ∫ φ · twist(χ ω)(u i)`. Then
`|M(t) - M(γ)| ≤ C B (|γ' - γ| / |t - γ|)^{s-2}` for every `t` on the side of `γ` away from
`γ'` with `A₁ |γ' - γ| ≤ |t - γ| ≤ a₀`, and `|M(t) - M(γ)| ≤ C B (|γ' - γ| / |t - γ'|)^{s-2}`
for every `t` on the side of `γ'` away from `γ` with `A₁ |γ' - γ| ≤ |t - γ'| ≤ a₀`. The zeros
need not be simple. No such bound is known.
Deviation: This is a consequence of the case `α = 0`, `2 < s < 3` of the open statement, which
keeps its `sorry`; the hypothesis `hB` is that statement's conclusion with an explicit bound.
Reconstruction: The paper gives no estimate for the geometric component (p. 472) and does not
state this bound. It is derived from the rank-one block of `z` by `lineMid_flat_core`: the lift
`u = S_a x_z` has minimal norm among the vectors with the coordinates of `x_z`, and the cut-off
Bessel dipole `χ_h · ((R_γ - R_{γ'}) / J + c₊ (R_γ + R_{γ'}))` is one of them, so the transform
`F(t) = ⟨R_t, u⟩` grows like `(|t - γ| / |γ' - γ|)^{s-2}` outside the pair, while
`|(M(t) - M(γ)) F(t)| ≤ B` by the row bound. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_mid_flat (hline : α = 0)
    (hs2 : 2 < s) (hs3 : s < 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C A₁ a₀ : ℝ, 0 < a₀ ∧ ∀ B : ℝ,
      (∀ K : Finset zeros(F, χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(z)) ≤ B) →
      ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ δ / 4 →
        (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          δ ≤ |w.val.2.2 - z.val.2.2|) →
        (∀ t : ℝ, (t - z.val.2.2) * (z'.val.2.2 - z.val.2.2) ≤ 0 →
          A₁ * |z'.val.2.2 - z.val.2.2| ≤ |t - z.val.2.2| → |t - z.val.2.2| ≤ a₀ →
          ‖lineMellin (χ z.val.1) φ t - lineMellin (χ z.val.1) φ z.val.2.2‖ ≤
            C * B * (|z'.val.2.2 - z.val.2.2| / |t - z.val.2.2|) ^ (s - 2)) ∧
        (∀ t : ℝ, 0 ≤ (t - z'.val.2.2) * (z'.val.2.2 - z.val.2.2) →
          A₁ * |z'.val.2.2 - z.val.2.2| ≤ |t - z'.val.2.2| → |t - z'.val.2.2| ≤ a₀ →
          ‖lineMellin (χ z.val.1) φ t - lineMellin (χ z.val.1) φ z.val.2.2‖ ≤
            C * B * (|z'.val.2.2 - z.val.2.2| / |t - z'.val.2.2|) ^ (s - 2)) := by
  obtain ⟨C, A₁, a₀, -, -, ha₀, hC⟩ :=
    lineMid_flat_core a hα hI hs₀ hline hs2 hs3 φ χ hχ x f hb hδ
  refine ⟨C, A₁, a₀, ha₀, fun B hB z z' hsame hne hclose hiso ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    spectralStripGeometricKernel_line_mid_jets a hα hs φ ha χ eχ e x f hχ he horder hb hline hs3
      hB z z' hsame hne hiso
  exact hC B jet(z, m₀) jet(z', m₀') hsame hne' hclose hiso' hrow

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order `2 < s < 3`, the open
statement `spectralStripGeometricKernel_blocks_bddAbove` implies a bound on how close two zeros
of one angular type can be, when the other zeros of that type keep a fixed distance `δ`. There
is `C` with the following property. Let `z` and `z' ≠ z` be zeros of the same angular type `ω`
at ordinates `γ` and `γ'` with `|γ' - γ| ≤ δ/4`, and let every other zero of that type be at
distance at least `δ` from `γ`. Then the derivative at `γ` of `M(u) = ∫ φ · twist(χ ω)(u i)`
satisfies `|M'(γ)| ≤ C |γ' - γ|^{(s-2)/s}`. Here `C` depends on `s`, `δ`, the bound `B` of the
trace norms in `hbdd` and the test, but not on the configuration of the other zeros, and the
zeros need not be simple. No such bound is known.
Deviation: This is a consequence of the case `α = 0`, `2 < s < 3` of the open statement, which
keeps its `sorry`; the hypothesis `hbdd` is that statement's conclusion.
Reconstruction: The paper gives no estimate for the geometric component (p. 472) and does not
state this bound. It follows from `spectralStripGeometricKernel_blocks_bddAbove_line_mid_flat`
at `|t - γ| = |γ' - γ|^{(s-2)/s}` and the Taylor bound from the Lipschitz constant of `M'`
(`lineMid_spacing_core`). -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_mid_spacing (hline : α = 0)
    (hs2 : 2 < s) (hs3 : s < 3)
    (hbdd : BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦
      traceNorm (∑ z ∈ K, geometricBlock(z))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      |z'.val.2.2 - z.val.2.2| ≤ δ / 4 →
      (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
        δ ≤ |w.val.2.2 - z.val.2.2|) →
      ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
          ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂ideleClassTamagawaMeasure F)
          z.val.2.2‖ ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((s - 2) / s) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨C, hC⟩ := lineMid_spacing_core a hα hI hs₀ hline hs2 hs3 φ χ hχ x f hb hδ B
  refine ⟨C, fun z z' hsame hne hclose hiso ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    spectralStripGeometricKernel_line_mid_jets a hα hs φ ha χ eχ e x f hχ he horder hb hline hs3
      (fun K ↦ hB ⟨K, rfl⟩) z z' hsame hne hiso
  exact hC jet(z, m₀) jet(z', m₀') hsame hne' hclose hiso' hrow

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order three, a
uniform trace-norm bound on the geometric block sums forces the Mellin derivative
at either member of an isolated same-type pair to satisfy the cube-root gap
bound when the other zeros are separated from that member by `δ`.
Reconstruction: at the cube root of the gap, the Bessel dipole has logarithmic
growth and the Riesz increment has only square-root logarithmic growth. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_three_spacing (hline : α = 0)
    (hs3 : s = 3)
    (hbdd : BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦
      traceNorm (∑ z ∈ K, geometricBlock(z))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      |z'.val.2.2 - z.val.2.2| ≤ δ / 4 →
      (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
        δ ≤ |w.val.2.2 - z.val.2.2|) →
      ‖deriv (fun u : ℝ ↦ ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g *
          ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂ideleClassTamagawaMeasure F)
          z.val.2.2‖ ≤ C * |z'.val.2.2 - z.val.2.2| ^ (1 / 3 : ℝ) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨C, hC⟩ := lineThree_spacing_core a hα hI hs₀ hline hs3 φ χ hχ x f hb hδ B
  refine ⟨C, fun z z' hsame hne hclose hiso ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    spectralStripGeometricKernel_line_jets_of_le_three a hα hs φ ha χ eχ e x f hχ he horder hb hline hs3.le
      (fun K ↦ hB ⟨K, rfl⟩) z z' hsame hne hiso
  exact hC jet(z, m₀) jet(z', m₀') hsame hne' hclose hiso' hrow

set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order three
the finite geometric block bound forces a fixed outer Mellin difference to be
`O(h (1 - log h))` beside an isolated pair of gap `h`. The allowed sampling
radius is chosen before the test. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_three_fixed_offset (hline : α = 0)
    (hs3 : s = 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d → ∀ ψ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F),
      BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlockFor(ψ, z))) →
      ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ r →
        (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          δ ≤ |w.val.2.2 - z.val.2.2|) →
        ∀ t : ℝ, (t - z.val.2.2) * (z'.val.2.2 - z.val.2.2) ≤ 0 → |t - z.val.2.2| = r →
          ‖lineMellin (χ z.val.1) ψ t - lineMellin (χ z.val.1) ψ z.val.2.2‖ ≤
            C * (|z'.val.2.2 - z.val.2.2| * (1 - Real.log |z'.val.2.2 - z.val.2.2|)) := by
  obtain ⟨d, hd, h⟩ := lineThree_fixed_core a hα hI hs₀ hline hs3 χ hχ x f hb hδ
  refine ⟨d, hd, fun r hr hrd ψ ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h r hr hrd ψ B
  refine ⟨C, fun z z' hsame hne hclose hiso ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    spectralStripGeometricKernel_line_jets_of_le_three a hα hs ψ ha χ eχ e x f hχ he horder hb hline hs3.le
      (fun K ↦ hB ⟨K, rfl⟩) z z' hsame hne hiso
  exact hC jet(z, m₀) jet(z', m₀') hsame hne' hclose hiso' hrow

open scoped ContDiff in
set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472. If the geometric block sums are bounded
for every compact test at order three, ordinary Fourier values of each fixed
smooth profile are small at isolated pairs of any fixed character. The
signed offset must be outward and its finite-difference multiplier must
be nonzero on the profile's support. -/
private theorem spectralStripGeometricKernel_blocks_bddAbove_line_three_radial_fourier
    (hline : α = 0) (hs3 : s = 3) {δ : ℝ} (hδ : 0 < δ)
    (hall : ∀ ψ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F),
      BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlockFor(ψ, z)))) :
    ∃ d : ℝ, 0 < d ∧ ∀ e₀ : ℝ, e₀ ≠ 0 → |e₀| ≤ d → ∀ ω₀ : PontryaginDual (ideleClassNorm F).ker,
      ∀ k : ℝ → ℂ, ContDiff ℝ (∞) k → HasCompactSupport k →
      (∀ r ∈ tsupport k, Complex.exp (↑(e₀ * r) * Complex.I) ≠ 1) →
      ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z.val.1 = ω₀ → z'.val.1 = z.val.1 → z' ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |e₀| → e₀ * (z'.val.2.2 - z.val.2.2) ≤ 0 →
        (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          δ ≤ |w.val.2.2 - z.val.2.2|) →
        ‖∫ r : ℝ, k r * Complex.exp (↑(z.val.2.2 * r) * Complex.I)‖ ≤
          C * (|z'.val.2.2 - z.val.2.2| * (1 - Real.log |z'.val.2.2 - z.val.2.2|)) := by
  obtain ⟨d, hd, h⟩ := spectralStripGeometricKernel_blocks_bddAbove_line_three_fixed_offset a hα hs ha χ eχ e
    x f hχ he horder hb hline hs3 hδ
  refine ⟨d, hd, fun e₀ he₀ hed ω₀ k hk hkc hke ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := lineMellin_exists_radialFourier_difference (χ ω₀) e₀ k hk hkc hke
  obtain ⟨C, hC⟩ := h |e₀| (abs_pos.mpr he₀) hed ψ (hall ψ)
  refine ⟨C / lineTwoScalar F, fun z z' hω₀ hz hne hclose hside hiso ↦ ?_⟩
  have hbound := hC z z' hz hne hclose hiso (z.val.2.2 + e₀)
    (by simpa only [add_sub_cancel_left] using hside) (by rw [add_sub_cancel_left])
  rw [hω₀, hψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lineTwoScalar_pos (F := F)).le] at hbound
  calc
    _ ≤ (C * _) / (lineTwoScalar F : ℝ) :=
      (le_div_iff₀ (lineTwoScalar_pos (F := F))).mpr ((mul_comm _ _).trans_le hbound)
    _ = _ := by ring

open scoped ContDiff in
set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472. At order three the universal block
bound controls every smooth Fourier profile on a fixed compact subset of
the punctured log line, for either orientation of the isolated pair. The
gap cutoff is uniform over all profiles with that support. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_three_compact_fourier
    (hline : α = 0) (hs3 : s = 3) {δ : ℝ} (hδ : 0 < δ)
    (hall : ∀ ψ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F),
      BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlockFor(ψ, z))))
    {J : Set ℝ} (hJ : IsCompact J) (h0 : 0 ∉ J) :
    ∃ r : ℝ, 0 < r ∧ ∀ ω₀ : PontryaginDual (ideleClassNorm F).ker, ∀ k : ℝ → ℂ,
      ContDiff ℝ (∞) k → tsupport k ⊆ J →
      ∃ C : ℝ, ∀ z z' : zeros(F, χ, a, α), z.val.1 = ω₀ → z'.val.1 = z.val.1 → z' ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ r →
        (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          δ ≤ |w.val.2.2 - z.val.2.2|) →
        ‖∫ u : ℝ, k u * Complex.exp (↑(z.val.2.2 * u) * Complex.I)‖ ≤
          C * (|z'.val.2.2 - z.val.2.2| * (1 - Real.log |z'.val.2.2 - z.val.2.2|)) := by
  obtain ⟨d, hd, h⟩ := spectralStripGeometricKernel_blocks_bddAbove_line_three_radial_fourier a hα hs ha χ eχ e
    x f hχ he horder hb hline hs3 hδ hall
  obtain ⟨b, hb', hbnd⟩ := lineMellin_exists_nonresonant_offset hJ h0
  let r := min 1 (min b d)
  have hr : 0 < r := lt_min zero_lt_one (lt_min hb' hd)
  have hrd : r ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hrb : r ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨r, hr, fun ω₀ k hk hsub ↦ ?_⟩
  have hc : HasCompactSupport k := hJ.of_isClosed_subset (isClosed_tsupport _) hsub
  have hnegr : |-r| = r := (abs_neg r).trans (abs_of_pos hr)
  have hposr := abs_of_pos hr
  obtain ⟨Cp, hp⟩ := h r hr.ne' (hposr.trans_le hrd) ω₀ k hk hc
    (fun u hu ↦ hbnd r hr.ne' (hposr.trans_le hrb) u (hsub hu))
  obtain ⟨Cm, hm⟩ := h (-r) (neg_ne_zero.mpr hr.ne') (hnegr.trans_le hrd) ω₀ k hk hc
    (fun u hu ↦ hbnd (-r) (neg_ne_zero.mpr hr.ne') (hnegr.trans_le hrb) u (hsub hu))
  rw [hposr] at hp
  rw [hnegr] at hm
  refine ⟨max Cp Cm, fun z z' hω₀ hz hne hclose hiso ↦ ?_⟩
  have hlog : 0 ≤ |z'.val.2.2 - z.val.2.2| * (1 - Real.log |z'.val.2.2 - z.val.2.2|) := by
    apply mul_nonneg (abs_nonneg _)
    linarith [Real.log_nonpos (abs_nonneg _) (hclose.trans (min_le_left _ _))]
  rcases le_total (z'.val.2.2 - z.val.2.2) 0 with hneg | hpos
  · exact (hp z z' hω₀ hz hne hclose (mul_nonpos_of_nonneg_of_nonpos hr.le hneg) hiso).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  · exact (hm z z' hω₀ hz hne hclose (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hpos) hiso).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog)

section

omit ha hχ he horder hb
open TopologicalSpace
open scoped ContDiff Distributions

/-- The compact interval centered at two with radius one supports a smooth test
of nonzero integral and avoids the origin. -/
private theorem exists_punctured_test_nonzero_integral :
    ∃ K : Compacts ℝ, 0 ∉ K ∧ ∃ φ : 𝓓_{K}(ℝ, ℂ), (∫ r : ℝ, φ r) ≠ 0 := by
  let β : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let K : Compacts ℝ := ⟨Metric.closedBall 2 1, isCompact_closedBall _ _⟩
  have hc : ContDiff ℝ (∞) (fun r : ℝ ↦ (β r : ℂ)) := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hK : Function.support (fun r : ℝ ↦ (β r : ℂ)) ⊆ K := by
    intro r hr
    have h : r ∈ Function.support β := fun h ↦ hr (by simp [h])
    rw [β.support_eq] at h
    exact Metric.ball_subset_closedBall h
  let φ : 𝓓_{K}(ℝ, ℂ) := ContDiffMapSupportedIn.of_support_subset hc hK
  refine ⟨K, ?_, φ, ?_⟩
  · change ¬ dist (0 : ℝ) 2 ≤ 1
    norm_num [Real.dist_eq]
  · change (∫ r : ℝ, (β r : ℂ)) ≠ 0
    rw [show (∫ r : ℝ, (β r : ℂ)) = ((∫ r : ℝ, β r : ℝ) : ℂ) from integral_ofReal]
    exact Complex.ofReal_ne_zero.mpr (β.integral_pos (μ := volume)).ne'

private theorem gapLog_le_two_sqrt {h : ℝ} (hh : 0 < h) :
    h * (1 - Real.log h) ≤ 2 * Real.sqrt h := by
  let u := Real.sqrt h
  have hu : 0 < u := Real.sqrt_pos.mpr hh
  have hu2 : u ^ 2 = h := Real.sq_sqrt hh.le
  have hlog : Real.log h = 2 * Real.log u := by rw [← hu2, Real.log_pow]; norm_num
  have hlogu := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlogu
  have hmul := mul_le_mul_of_nonneg_right hlogu hu.le
  rw [sub_mul, inv_mul_cancel₀ hu.ne', one_mul, neg_mul] at hmul
  change h * (1 - Real.log h) ≤ 2 * u
  rw [hlog, ← hu2]
  nlinarith [mul_le_mul_of_nonneg_right hmul hu.le, sq_nonneg u]

private theorem gap_lower_bound_of_inv_gapLog {h C p : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 < C) (hp : 0 < p) (hb : (h * (1 - Real.log h))⁻¹ ≤ C * p) :
    1 / (2 * C) ^ 2 ≤ h * p ^ 2 := by
  have hl : 0 < h * (1 - Real.log h) := mul_pos hh (by linarith [Real.log_nonpos hh.le hh1])
  have hsmall := (inv_le_iff_one_le_mul₀ hl).mp hb
  have hm := hsmall.trans (mul_le_mul_of_nonneg_left (gapLog_le_two_sqrt hh) (mul_pos hC hp).le)
  have hpow := pow_le_pow_left₀ zero_le_one hm 2
  simp only [one_pow, mul_pow, Real.sq_sqrt hh.le] at hpow
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hpow]

end

open scoped ContDiff Distributions in
set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and order three,
bounded geometric block sums for every test force inverse-polynomial
separation in the height of every fixed character's isolated zero pairs. -/
theorem spectralStripGeometricKernel_blocks_bddAbove_line_three_polynomial_spacing
    (hline : α = 0) (hs3 : s = 3) {δ : ℝ} (hδ : 0 < δ)
    (hall : ∀ ψ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F),
      BddAbove (range fun K : Finset zeros(F, χ, a, α) ↦ traceNorm (∑ z ∈ K, geometricBlockFor(ψ, z))))
    (ω₀ : PontryaginDual (ideleClassNorm F).ker) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ z z' : zeros(F, χ, a, α),
      z.val.1 = ω₀ → z'.val.1 = z.val.1 → z' ≠ z →
      (∀ w : zeros(F, χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
        δ ≤ |w.val.2.2 - z.val.2.2|) →
      c ≤ |z'.val.2.2 - z.val.2.2| * (1 + |z.val.2.2|) ^ N := by
  obtain ⟨J, hJ₀, φ₀, hφ₀⟩ := exists_punctured_test_nonzero_integral
  obtain ⟨r, hr, hF⟩ := spectralStripGeometricKernel_blocks_bddAbove_line_three_compact_fourier a hα hs ha χ eχ e
    x f hχ he horder hb hline hs3 hδ hall J.isCompact hJ₀
  let Z := zeros(F, χ, a, α)
  let gap (p : Z × Z) := |p.2.val.2.2 - p.1.val.2.2|
  let r₀ := min r 1
  have hr₀ : 0 < r₀ := lt_min hr zero_lt_one
  let P := {p : Z × Z // p.1.val.1 = ω₀ ∧ p.2.val.1 = p.1.val.1 ∧ p.2 ≠ p.1 ∧
    gap p ≤ r₀ ∧ (∀ w : Z, w.val.1 = p.1.val.1 → w ≠ p.1 → w ≠ p.2 →
      δ ≤ |w.val.2.2 - p.1.val.2.2|)}
  let t (p : P) := p.val.1.val.2.2
  let W (p : P) := gap p.val * (1 - Real.log (gap p.val))
  have hreal (z : Z) : z.val.2.1 = 0 := by
    obtain ⟨hle, hge⟩ := z.property.1
    linarith only [hle, hge, hline]
  have hgp (p : P) : 0 < gap p.val := by
    apply abs_pos.mpr
    intro h
    exact p.property.2.2.1 (Subtype.ext (Prod.ext p.property.2.1 (Prod.ext
      ((hreal _).trans (hreal _).symm) (sub_eq_zero.mp h))))
  have hW (p : P) : 0 < W p := mul_pos (hgp p) (by
    linarith [Real.log_nonpos (hgp p).le (p.property.2.2.2.1.trans (min_le_right _ _))])
  obtain ⟨C, hC, N, hN⟩ := polynomial_weight_of_pointwise_bounded_fourier J φ₀ hφ₀ t
    (fun p : P ↦ (((W p)⁻¹ : ℝ) : ℂ)) (fun k ↦ by
      obtain ⟨D, hD⟩ := hF ω₀ k k.contDiff k.tsupport_subset
      refine ⟨D, forall_mem_range.mpr fun p ↦ ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (hW p)).le, inv_mul_eq_div]
      apply (div_le_iff₀ (hW p)).mpr
      exact hD _ _ p.property.1 p.property.2.1 p.property.2.2.1
        (p.property.2.2.2.1.trans (min_le_left _ _)) p.property.2.2.2.2)
  refine ⟨min r₀ (1 / (2 * C) ^ 2), lt_min hr₀ (by positivity), N * 2, fun z z' hz hz' hne hiso ↦ ?_⟩
  by_cases h : gap (z, z') ≤ r₀
  · let p : P := ⟨(z, z'), hz, hz', hne, h, hiso⟩
    have hp := hN p
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (hW p)).le] at hp
    have hg := gap_lower_bound_of_inv_gapLog (hgp p) (h.trans (min_le_right _ _)) hC
      (show 0 < (1 + |t p|) ^ N by positivity) hp
    rw [← pow_mul] at hg
    exact (min_le_right _ _).trans hg
  · exact (min_le_left _ _).trans ((le_of_not_ge h).trans
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith [abs_nonneg z.val.2.2]))))

end RiemannMasullo.Isolated
