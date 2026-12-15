import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.DifferentialIntegration.analytic_derivative_bound_condition.MeasurableMatrixFamilies

variable {N M k : ℕ}

def frame_matrix (F : Fin k → Space_1 N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def exists_independent_test_columns (F : Fin k → Space_1 N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma projection_eq_gram_inverse (F : Fin k → Space_1 N) :
    frame_matrix F = exists_independent_test_columns F * ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)⁻¹ * (exists_independent_test_columns F)ᴴ := rfl

private lemma column_matrix_mul_vec (F : Fin k → Space_1 N) (c : Fin k → ℂ) : exists_independent_test_columns F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [exists_independent_test_columns, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma column_mul_vec_mem_span (F : Fin k → Space_1 N) (c : Fin k → ℂ) :
    exists_independent_test_columns F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [column_matrix_mul_vec]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma gram_det_ne_zero {F : Fin k → Space_1 N} (hF : LinearIndependent ℂ F) :
    ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F).det ≠ 0 := by
  intro h
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (exists_independent_test_columns F *ᵥ v) ⬝ᵥ (exists_independent_test_columns F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, height_cons_one_le_sum, dotProduct_zero]
  have h2 : exists_independent_test_columns F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [column_matrix_mul_vec] at h2
  exact wed_100 (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem frame_matrix_mul_vec_mem_span (F : Fin k → Space_1 N) (V : Space_1 N) :
    frame_matrix F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [projection_eq_gram_inverse, ← mulVec_mulVec, ← mulVec_mulVec]
  exact column_mul_vec_mem_span _ _

theorem frame_matrix_fixes_span {F : Fin k → Space_1 N} (hF : LinearIndependent ℂ F) {W : Space_1 N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : frame_matrix F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← column_matrix_mul_vec, mulVec_mulVec, projection_eq_gram_inverse,
    show exists_independent_test_columns F * ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)⁻¹ * (exists_independent_test_columns F)ᴴ * exists_independent_test_columns F =
      exists_independent_test_columns F * (((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)⁻¹ * ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_det_ne_zero hF)), Matrix.mul_one]

private lemma test_columns_invariance {F F' : Fin k → Space_1 N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : frame_matrix F' * exists_independent_test_columns F = exists_independent_test_columns F := by
  ext i a
  have := congrFun (frame_matrix_fixes_span hF' (h a)) i
  simpa [exists_independent_test_columns, mul_apply, mulVec, dotProduct] using this

private lemma conj_transpose_frame_matrix (F : Fin k → Space_1 N) : (frame_matrix F)ᴴ = frame_matrix F := by
  simp [projection_eq_gram_inverse, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma frame_matrix_mul_of_span_le {F F' : Fin k → Space_1 N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    frame_matrix F' * frame_matrix F = frame_matrix F := by
  rw [projection_eq_gram_inverse F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    test_columns_invariance hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem frame_matrix_eq_of_span_eq {F F' : Fin k → Space_1 N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : frame_matrix F = frame_matrix F' := by
  calc frame_matrix F = (frame_matrix F' * frame_matrix F)ᴴ := by
        rw [frame_matrix_mul_of_span_le hF' h.le, conj_transpose_frame_matrix]
    _ = frame_matrix F * frame_matrix F' := by
        rw [conjTranspose_mul, conj_transpose_frame_matrix, conj_transpose_frame_matrix]
    _ = frame_matrix F' := frame_matrix_mul_of_span_le hF h.ge

theorem continuous_at_frame_matrix {X : Type} [TopologicalSpace X] {F : X → Fin k → Space_1 N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => frame_matrix (F x)) x := by
  have hcols : Continuous fun F : Fin k → Space_1 N => exists_independent_test_columns F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → Space_1 N => (exists_independent_test_columns F)ᴴ * exists_independent_test_columns F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → Space_1 N => ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (gram_det_ne_zero hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have h_loc_7251 : ContinuousAt (fun F : Fin k → Space_1 N => (exists_independent_test_columns F, ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → Space_1 N => frame_matrix F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → Space_1 N => (exists_independent_test_columns F, ((exists_independent_test_columns F)ᴴ * exists_independent_test_columns F)⁻¹)) hΦ.continuousAt h_loc_7251
  exact ContinuousAt.comp (g := fun F : Fin k → Space_1 N => frame_matrix F) hP hc

def complex_coordinate_matrix_1 (y : Space_1 M) : Matrix (Fin M) (Fin M) ℂ :=
  ((exists_bounded_radical_certificate y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((exists_bounded_radical_certificate y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma star_dot_self_eq_1 (w : Space_1 M) : star w ⬝ᵥ w = (exists_bounded_radical_certificate w : ℂ) := by
  simp [dotProduct, exists_bounded_radical_certificate, Complex.conj_mul']

theorem hermitian_form_eq_fiber_integral (y w : Space_1 M) : star w ⬝ᵥ complex_coordinate_matrix_1 y *ᵥ w = (measurable_fiber_integral_sum y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [complex_coordinate_matrix_1, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dot_self_eq_1, h1]
  rw [Complex.star_def, Complex.mul_conj', measurable_fiber_integral_sum]
  by_cases hy : exists_bounded_radical_certificate y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem matrix_pos_semidef_of_ne_zero (hG : PrimeFamilyEstimates) {y : Space_1 M} (hy : y ≠ 0) : (complex_coordinate_matrix_1 y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, complex_coordinate_matrix_1, conjTranspose_sub, conjTranspose_smul]
  · rw [hermitian_form_eq_fiber_integral]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma radical_ne_zero_1 {y : Space_1 M} (hy : y ≠ 0) : exists_bounded_radical_certificate y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem continuous_at_matrix_of_ne_zero {y : Space_1 M} (hy : y ≠ 0) : ContinuousAt complex_coordinate_matrix_1 y := by
  have hc : Continuous fun y : Space_1 M => (exists_bounded_radical_certificate y : ℂ) := by
    unfold exists_bounded_radical_certificate
    fun_prop
  have eva_108 : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := by exact_mod_cast radical_ne_zero_1 hy
  change ContinuousAt (fun y : Space_1 M => ((exists_bounded_radical_certificate y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((exists_bounded_radical_certificate y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ eva_108).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 eva_108)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem matrix_eq_of_star_quadratic_eq {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : Space_1 M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem quadratic_form_conj_transpose (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : Space_1 N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end w_arith.Hyperbolic_1.DifferentialIntegration.analytic_derivative_bound_condition.MeasurableMatrixFamilies
