import P.AnalyticLocalSection_M37608

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.RealComplexCoordinates

variable {N : ℕ}

noncomputable def matrix_entry_component (i : Fin N × Fin N × Bool) (y : Space_1 N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / exists_bounded_radical_certificate y

private theorem quadratic_value_smul_eq_sq_mul (c : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (c • y) = ‖c‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp [exists_bounded_radical_certificate, Finset.mul_sum, mul_pow]

private theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem norm_sq_le_coordinate_bound (y : Space_1 N) (k : Fin N) : ‖y k‖ ^ 2 ≤ exists_bounded_radical_certificate y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem cont_diff_radical_certificate : ContDiff ℝ ∞ (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem cont_diff_conjugate_coordinate_product (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : Space_1 N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : Space_1 N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem matrix_entry_field_condition (i : Fin N × Fin N × Bool) : field_point_condition (matrix_entry_component i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((cont_diff_conjugate_coordinate_product i).contDiffAt.div (f := fun y : Space_1 N => _) cont_diff_radical_certificate.contDiffAt
      (radical_bound_pos_of_unit (by simpa using hy)).ne').contDiffWithinAt
  · unfold matrix_entry_component
    rw [quadratic_value_smul_eq_sq_mul]
    have nor_101 : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ nor_101]

theorem abs_matrix_component_le_one (i : Fin N × Fin N × Bool) (y : Space_1 N) : |matrix_entry_component i y| ≤ 1 := by
  unfold matrix_entry_component
  rcases eq_or_ne y 0 with rfl | hy
  · simp [exists_bounded_radical_certificate]
  have hp := radical_bound_pos_of_unit hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := norm_sq_le_coordinate_bound y i.1
  have h2 := norm_sq_le_coordinate_bound y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem sum_diagonal_components (y : Space_1 N) (hy : y ≠ 0) : ∑ k, matrix_entry_component (k, k, false) y = 1 := by
  unfold matrix_entry_component
  rw [← Finset.sum_div, div_eq_one_iff_eq (radical_bound_pos_of_unit hy).ne']
  unfold exists_bounded_radical_certificate
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem real_part_mul_decomposition (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem matrix_component_pairing (x w y : Space_1 N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * matrix_entry_component i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / exists_bounded_radical_certificate y := by
  unfold matrix_entry_component
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), real_part_mul_decomposition]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem exists_component_derivative (x w : Space_1 N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * matrix_entry_component i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * matrix_entry_component i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [matrix_component_pairing, hw]
    simp
  intro V
  simp_rw [matrix_component_pairing]
  let A : Space_1 N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : Space_1 N →L[ℝ] ℂ)
  let B : Space_1 N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : Space_1 N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := radical_bound_pos_of_unit hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have height_bound_prod := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x height_bound_prod
  have hinv : DifferentiableAt ℝ (fun y => (exists_bounded_radical_certificate y)⁻¹) x :=
    ((cont_diff_radical_certificate.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have h_le_3987 := hnum.mul hinv.hasFDerivAt
  have h_loc_24996 : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / exists_bounded_radical_certificate y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (exists_bounded_radical_certificate y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [h_loc_24996, h_le_3987.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (exists_bounded_radical_certificate x : ℂ) := by
    simp only [dotProduct, exists_bounded_radical_certificate, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem exists_dot_product_of_independent {m : ℕ} (v : Fin m → Space_1 N) (wed_100 : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : Space_1 N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have height_bihomogeneous_le : (Matrix.of v).row = v := rfl
    rw [height_bihomogeneous_le, finrank_span_eq_card wed_100, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end w_arith.Hyperbolic_1.RealComplexCoordinates
