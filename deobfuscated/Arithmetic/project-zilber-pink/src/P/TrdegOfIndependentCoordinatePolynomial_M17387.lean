import Mathlib
import P.ThetaLevelHypotheses_M67464
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {G g r : ℕ}

def reindex_sigma_of_admissible (i j : Fin G) : right_index_finset G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_apply (v : invariant_forms_submodule G) (i j : Fin G) : sym v i j = v (reindex_sigma_of_admissible i j) := by
  unfold sym reindex_sigma_of_admissible; rw [of_apply]; split_ifs <;> rfl
theorem sym_apply_comm (v : invariant_forms_submodule G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem sym_of_symmetric {τ : WittCoordinateLift G} (h : τ.IsSymm) : sym (scalar_tower_polynomial_comparison τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem sym_add_smul_2 (v w : invariant_forms_submodule G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [sym_apply]

section curve_equation_bounds
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def has_matrix_derivative_at (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := matrix_analytic_on ℝ f {x} ∧ ∀ z, matrix_directional_derivative ℝ f x z = f' z
theorem has_matrix_derivative_at.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : has_matrix_derivative_at f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem has_matrix_derivative_at.bounded_aeval_of_common_denominator {f f' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem has_matrix_derivative_at.add {f f' k k' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') (h' : has_matrix_derivative_at k x k') :
    has_matrix_derivative_at (fun y => f y + k y) x fun z => f' z + k' z := has_matrix_derivative_at.mk' fun i j =>
  ⟨(h.bounded_aeval_of_common_denominator i j).1.add (h'.bounded_aeval_of_common_denominator i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.bounded_aeval_of_common_denominator i j).2, ← (h'.bounded_aeval_of_common_denominator i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.bounded_aeval_of_common_denominator i j).1.differentiableAt (h'.bounded_aeval_of_common_denominator i j).1.differentiableAt)⟩
theorem has_matrix_derivative_at.smul {f f' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') (c : ℝ) : has_matrix_derivative_at (fun y => c • f y) x fun z => c • f' z :=
  has_matrix_derivative_at.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.bounded_aeval_of_common_denominator i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.bounded_aeval_of_common_denominator i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.bounded_aeval_of_common_denominator i j).1.differentiableAt c)⟩
theorem has_matrix_derivative_at.exi_106 {f f' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') : has_matrix_derivative_at (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem has_matrix_derivative_at.fg_adjoin_and_is_transcendence_basis {f f' k k' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') (h' : has_matrix_derivative_at k x k') :
    has_matrix_derivative_at (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.exi_106
theorem has_matrix_derivative_at.trdeg_of_independent_coordinate_polynomials {f f' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') : has_matrix_derivative_at (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  has_matrix_derivative_at.mk' fun i j => h.bounded_aeval_of_common_denominator j i
theorem has_matrix_derivative_at.exists_complementary_rank_minor {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') (h' : has_matrix_derivative_at k x k') :
    has_matrix_derivative_at (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := has_matrix_derivative_at.mk' fun i j => by
  rcases i with i | i
  exacts [h.bounded_aeval_of_common_denominator i j, h'.bounded_aeval_of_common_denominator i j]
theorem has_matrix_derivative_at.mul (u1 : dedekind_valuation_condition_1) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : has_matrix_derivative_at f x f') (h' : has_matrix_derivative_at k x k') :
    has_matrix_derivative_at (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem has_matrix_derivative_at.exi_104 (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : matrix_inv_and_det_derivative_formulas) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : has_matrix_derivative_at f x f')
    (h0 : (f x).det ≠ 0) : has_matrix_derivative_at (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(mem_subfield_of_algebraic_sequence ℝ E n f x z h.1 h0).1, h.2]⟩
end curve_equation_bounds

theorem analytic_sym_submatrix_map {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : invariant_forms_submodule G) :
    has_matrix_derivative_at (fun y : invariant_forms_submodule G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := has_matrix_derivative_at.mk' fun i j => by
  have e : (fun y : invariant_forms_submodule G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : right_index_finset G => ℂ) (reindex_sigma_of_admissible (a i) (b j))) :=
    funext fun y => congrArg φ (sym_apply y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem sym_submatrix_mul_imaginary_unit {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : invariant_forms_submodule G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [sym_apply]
theorem real_block_identity (T : WittCoordinateLift (g + r)) :
    (is_semisimple_ad_of_commuting T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im))ᵀ * (adjoint_conjugate_bracket_coordinates T).map re +
        ((adjoint_conjugate_bracket_coordinates T).map re)ᵀ * (-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im))) ∧
    (is_semisimple_ad_of_commuting T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im))ᵀ * (adjoint_conjugate_bracket_coordinates T).map im +
        ((adjoint_conjugate_bracket_coordinates T).map im)ᵀ * (-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im))) := by
  unfold is_semisimple_ad_of_commuting elliptic_quotient_parameter
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, exists_nonzero_twisted_power_sum, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem hypersurface_bound_of_jacobian {X Y h_arg_6373 X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : IteratedIdealBounds r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (h_arg_6373 * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : h_arg_6373ᵀ = h_arg_6373) :
    fromRows (-B' - (-Y' * (h_arg_6373 * B) + X * (-(h_arg_6373 * X' * h_arg_6373) * B + h_arg_6373 * A'))) (-(-(h_arg_6373 * X' * h_arg_6373) * B + h_arg_6373 * A')) =
      -(fromBlocks (X * h_arg_6373) (-(Y + X * h_arg_6373 * X)) h_arg_6373 (-(h_arg_6373 * X)) *
        fromRows (A' - (X' * (h_arg_6373 * B) + X * (-(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B'))) (-(-(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(h_arg_6373 * X' * h_arg_6373) * B + h_arg_6373 * A'))ᵀ * B + (-(h_arg_6373 * B))ᵀ * A' +
        (A'ᵀ * -(h_arg_6373 * B) + Bᵀ * -(-(h_arg_6373 * X' * h_arg_6373) * B + h_arg_6373 * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B'))ᵀ * A + (-(h_arg_6373 * B))ᵀ * A' +
        (A'ᵀ * -(h_arg_6373 * B) + Aᵀ * -(-(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B'))) - (2 : ℝ)⁻¹ • bilinear_operation_bound (fromRows (A - X * (h_arg_6373 * B)) (-(h_arg_6373 * B)))
        (fromRows (A' - (X' * (h_arg_6373 * B) + X * (-(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B'))) (-(-(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(h_arg_6373 * Y' * h_arg_6373) * B + h_arg_6373 * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [bilinear_operation_bound, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem local_lift_symmetric (y : invariant_forms_submodule (g + r)) : (local_component_lifting (sym y)).IsSymm := (sym_apply_comm y).submatrix _
theorem analytic_at_symmetric_comparison (x : invariant_forms_submodule (g + r)) : AnalyticAt ℂ (fun y => scalar_tower_polynomial_comparison (local_component_lifting (sym y))) x := AnalyticAt.pi fun p => by
  simp only [scalar_tower_polynomial_comparison, local_component_lifting, submatrix_apply, sym_apply]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : right_index_finset (g + r) => ℂ) _).analyticAt x

theorem analytic_continuity_result : analytic_continuation_condition_27 := by
  intro u1 mem_subfield_of_algebraic_sequence g r x hx
  have hd : ((local_component_lifting (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := analytic_sym_submatrix_map (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := analytic_sym_submatrix_map (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := analytic_sym_submatrix_map (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := analytic_sym_submatrix_map (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := analytic_sym_submatrix_map (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := analytic_sym_submatrix_map (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.exi_104 u1 mem_subfield_of_algebraic_sequence hd).mul u1 hB
  have wed_100 : has_matrix_derivative_at (fun y => elliptic_quotient_parameter (sym y)) x _ := (hA.fg_adjoin_and_is_transcendence_basis (hX.mul u1 hu)).exists_complementary_rank_minor hu.exi_106
  have h1 := hP.add (((hu.exi_106.trdeg_of_independent_coordinate_polynomials.mul u1 hA).add (hA.trdeg_of_independent_coordinate_polynomials.mul u1 hu.exi_106)).smul 2⁻¹)
  have h2 := hQ.add (((hu.exi_106.trdeg_of_independent_coordinate_polynomials.mul u1 hB).add (hB.trdeg_of_independent_coordinate_polynomials.mul u1 hu.exi_106)).smul 2⁻¹)
  rw [funext fun y => (real_block_identity (sym y)).1, funext fun y => (real_block_identity (sym y)).2]
  refine ⟨analytic_at_symmetric_comparison x, wed_100.1, h1.1, h2.1, fun z => ?_⟩
  rw [wed_100.2, wed_100.2]
  erw [h1.2, h2.2]
  simp only [(sym_submatrix_mul_imaginary_unit _ _ z).1, (sym_submatrix_mul_imaginary_unit _ _ z).2]
  refine hypersurface_bound_of_jacobian _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((local_lift_symmetric x).map re) ((local_lift_symmetric z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((local_lift_symmetric x).map im)

theorem valuation_comparison_of_local_agreement {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem analytic_continuation_result : continuity_bound_condition := by
  intro g r T hT
  have h0 : ((local_component_lifting T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := valuation_comparison_of_local_agreement hT.2 (T.map re)
  have a2 := valuation_comparison_of_local_agreement hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [complex_of_rooted_direction_system, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((local_component_lifting T).map re)ᵀ = (local_component_lifting T).map re := (hT.1.submatrix _).map re
  have hK : ((local_component_lifting T).map im)⁻¹ᵀ = ((local_component_lifting T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((adjoint_conjugate_bracket_coordinates T).map im)ᵀ * ((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im +
    ((adjoint_conjugate_bracket_coordinates T).map re)ᵀ * ((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map re from ?_)
  simp only [finite_type_of_open_fiber_point, complex_of_rooted_direction_system, elliptic_quotient_parameter, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
