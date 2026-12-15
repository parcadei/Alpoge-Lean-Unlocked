import P.ExistsBallEventuallyRegular_M33608
import P.BoundedDoubledCoordinates_M38260
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G
section
variable {m n k : Type}
def intermediate_field_of_polynomial_hypotheses (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem complexify_rational_matrix (x : Matrix m n ℚ) : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio x) = intermediate_field_of_polynomial_hypotheses x := by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, intermediate_field_of_polynomial_hypotheses]
theorem adjoint_vanishing_relation (x y : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (x + y) = exists_nonzero_twisted_power_sum x + exists_nonzero_twisted_power_sum y := by ext; simp [exists_nonzero_twisted_power_sum]
theorem matrix_transform_sub (x y : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (x - y) = exists_nonzero_twisted_power_sum x - exists_nonzero_twisted_power_sum y := by ext; simp [exists_nonzero_twisted_power_sum]
theorem twisted_sum_real_smul (a : ℝ) (x : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (a • x) = (a : ℂ) • exists_nonzero_twisted_power_sum x := by ext; simp [exists_nonzero_twisted_power_sum]
theorem real_matrix_map_mul [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : exists_nonzero_twisted_power_sum (x * y) = exists_nonzero_twisted_power_sum x * exists_nonzero_twisted_power_sum y :=
  Matrix.map_mul (f := ofRealHom)
theorem rational_matrix_lift_add (x y : Matrix m n ℚ) : intermediate_field_of_polynomial_hypotheses (x + y) = intermediate_field_of_polynomial_hypotheses x + intermediate_field_of_polynomial_hypotheses y := by ext; simp [intermediate_field_of_polynomial_hypotheses]
theorem matrix_map_sub (x y : Matrix m n ℚ) : intermediate_field_of_polynomial_hypotheses (x - y) = intermediate_field_of_polynomial_hypotheses x - intermediate_field_of_polynomial_hypotheses y := by ext; simp [intermediate_field_of_polynomial_hypotheses]
theorem complexify_matrix_rat_smul (a : ℚ) (x : Matrix m n ℚ) : intermediate_field_of_polynomial_hypotheses (a • x) = (a : ℂ) • intermediate_field_of_polynomial_hypotheses x := by ext; simp [intermediate_field_of_polynomial_hypotheses]
theorem matrix_lift_mul_2 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : intermediate_field_of_polynomial_hypotheses (x * y) = intermediate_field_of_polynomial_hypotheses x * intermediate_field_of_polynomial_hypotheses y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_transfer_add (x y : Matrix m n ℚ) : exists_positive_trace_ratio (x + y) = exists_positive_trace_ratio x + exists_positive_trace_ratio y := by ext; simp [exists_positive_trace_ratio]
theorem trace_ratio_sub (x y : Matrix m n ℚ) : exists_positive_trace_ratio (x - y) = exists_positive_trace_ratio x - exists_positive_trace_ratio y := by ext; simp [exists_positive_trace_ratio]
theorem matrix_transform_mul_1 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : exists_positive_trace_ratio (x * y) = exists_positive_trace_ratio x * exists_positive_trace_ratio y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem map_mem_matrix_span (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ extend_matrix_subspace K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem map_scalar_extension_mem {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ extend_matrix_subspace K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem complexify_mem_extend {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ extend_matrix_subspace ℝ U) : exists_nonzero_twisted_power_sum y ∈ extend_matrix_subspace ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (complexify_rational_matrix x).symm ▸ map_mem_matrix_span ℂ hx
  | zero => exact (show exists_nonzero_twisted_power_sum (0 : Matrix m n ℝ) = 0 by ext; simp [exists_nonzero_twisted_power_sum]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [adjoint_vanishing_relation]; exact add_mem a b
  | smul a _ _ b => rw [twisted_sum_real_smul]; exact Submodule.smul_mem _ _ b
theorem mem_extend_matrix_top [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ extend_matrix_subspace ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (map_mem_matrix_span ℂ trivial)
def integer_matrix_functional [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := thi_100 l
  map_add' x y := by simp [thi_100, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [thi_100, Finset.mul_sum, mul_left_comm]
theorem matrix_pairing_eq_rat_cast [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : integer_matrix_functional l (intermediate_field_of_polynomial_hypotheses x) = (thi_100 l x : ℚ) := by
  change thi_100 l (intermediate_field_of_polynomial_hypotheses x) = _
  simp [thi_100, intermediate_field_of_polynomial_hypotheses]
theorem vanishing_on_extended_matrix_subspace [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, thi_100 l y = 0) :
    ∀ y ∈ extend_matrix_subspace ℂ U, integer_matrix_functional l y = 0 :=
  map_scalar_extension_mem (integer_matrix_functional l) ⊥ fun x hx => (matrix_pairing_eq_rat_cast l x).trans (by rw [h x hx, Rat.cast_zero])
def GeneratedFunctionAlgebra (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem GeneratedFunctionAlgebra.map (z : Matrix m n ℤ) : GeneratedFunctionAlgebra (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem GeneratedFunctionAlgebra.add {x y : Matrix m n ℚ} (h : GeneratedFunctionAlgebra x) (h' : GeneratedFunctionAlgebra y) : GeneratedFunctionAlgebra (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem GeneratedFunctionAlgebra.fg_adjoin_and_is_transcendence_basis {x y : Matrix m n ℚ} (h : GeneratedFunctionAlgebra x) (h' : GeneratedFunctionAlgebra y) : GeneratedFunctionAlgebra (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem GeneratedFunctionAlgebra.smul {x : Matrix m n ℚ} (h : GeneratedFunctionAlgebra x) (q : ℕ) : GeneratedFunctionAlgebra ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem GeneratedFunctionAlgebra.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : GeneratedFunctionAlgebra x) (h' : GeneratedFunctionAlgebra y) : GeneratedFunctionAlgebra (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem one_le_denominator_mul_norm [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : GeneratedFunctionAlgebra ((d : ℚ) • x))
    (h0 : thi_100 l x ≠ 0) : 1 ≤ d * ‖integer_matrix_functional l (intermediate_field_of_polynomial_hypotheses x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * thi_100 l x ∈ (Int.castRingHom ℚ).range := by
    simp only [thi_100, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * thi_100 l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (thi_100 l x : ℚ) := by exact_mod_cast hz'
  rw [matrix_pairing_eq_rat_cast, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem normalized_inverse_pow_mono {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : has_normalized_inverse_data (X ^ a) x) (hab : a ≤ b) : has_normalized_inverse_data (X ^ b) x :=
  normalized_inverse_mono h (pow_le_pow_right₀ (by linarith) hab)
theorem double_pow_le_succ (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem normalized_inverse_data_mul [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : has_normalized_inverse_data (X ^ a) x) (h' : has_normalized_inverse_data (X ^ b) y) : has_normalized_inverse_data (X ^ (a + b + 1)) (x * y) :=
  normalized_inverse_mono (normalized_inverse_data_mul_2 h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem normalized_inverse_sum {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, has_normalized_inverse_data (X ^ a) (x i)) : has_normalized_inverse_data (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem norm_matrix_pairing_le_cube [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : has_normalized_inverse_data X l) (h' : has_normalized_inverse_data μ x) :
    ‖integer_matrix_functional l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def matrix_regularity (F : WittCoordinateLift (g + r) → Matrix m n ℂ) : Prop := ∀ i j, complex_function_condition_2 fun T => F T i j
theorem matrix_regularity.const (x : Matrix m n ℂ) : matrix_regularity fun _ : WittCoordinateLift (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem matrix_regularity.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : matrix_regularity fun T : WittCoordinateLift (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : WittCoordinateLift (g + r) → Matrix m n ℂ}
theorem matrix_regularity.add (h : matrix_regularity F) (h' : matrix_regularity F') : matrix_regularity fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem matrix_regularity.fg_adjoin_and_is_transcendence_basis (h : matrix_regularity F) (h' : matrix_regularity F') : matrix_regularity fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem matrix_regularity.smul (h : matrix_regularity F) (c : ℂ) : matrix_regularity fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem matrix_regularity.trdeg_of_independent_coordinate_polynomials (h : matrix_regularity F) : matrix_regularity fun T => (F T)ᵀ := fun i j => h j i
theorem matrix_regularity.mul [Fintype n] {F' : WittCoordinateLift (g + r) → Matrix n k ℂ} (h : matrix_regularity F) (h' : matrix_regularity F') : matrix_regularity fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem matrix_regularity.pol_100 {ι : Type} [Fintype ι] {F : ι → WittCoordinateLift (g + r) → Matrix m n ℂ} (h : ∀ i, matrix_regularity (F i)) :
    matrix_regularity fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem matrix_regularity.thi_100 [Fintype m] [Fintype n] (h : matrix_regularity F) (l : Matrix m n ℤ) : complex_function_condition_2 fun T => integer_matrix_functional l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem map_symplectic_matrix_1 (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem bilinear_map_base_change (f : R →+* S) (p q : is_admissible_matrix.is_projective_tensor_power g r R) : (bilinear_operation_bound p q).map f = bilinear_operation_bound (p.map f) (q.map f) := by
  rw [bilinear_operation_bound, bilinear_operation_bound, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_symplectic_matrix_1,
    transpose_map, transpose_map]
theorem map_regular_specialization (f : R →+* S) (P : Fin r → Fin r → upper_half_plane_relation g R) (x : is_admissible_matrix.is_projective_tensor_power g r R) :
    (exists_ball_eventually_regular P x).map f = exists_ball_eventually_regular (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [exists_ball_eventually_regular, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def tensor_power_pairing (R : Type) [Field R] : is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun a b c => by simp only [bilinear_operation_bound, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [bilinear_operation_bound, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem block_sum_eq_reindex_1 (p q : is_admissible_matrix.is_projective_tensor_power g r R) : bilinear_operation_bound p q = tensor_power_pairing R p q := rfl
theorem bilinear_self_eq_zero (p : is_admissible_matrix.is_projective_tensor_power g r R) : tensor_power_pairing R p p = 0 := sub_self _
theorem pairing_eq_zero_of_orthogonal {p q : is_admissible_matrix.is_projective_tensor_power g r R} (h : pᵀ * J (Fin g) R * q = 0) : tensor_power_pairing R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← block_sum_eq_reindex_1, bilinear_operation_bound, h, this, sub_zero]
theorem tensor_power_pairing_invariant {γ : upper_half_plane_relation g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : is_admissible_matrix.is_projective_tensor_power g r R) :
    tensor_power_pairing R (γ * p) (γ * q) = tensor_power_pairing R p q := by
  have e : ∀ p q : is_admissible_matrix.is_projective_tensor_power g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← block_sum_eq_reindex_1, ← block_sum_eq_reindex_1, bilinear_operation_bound, bilinear_operation_bound, e, e]
def tensor_power_map (P : Fin r → Fin r → upper_half_plane_relation g R) : is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] is_admissible_matrix.is_projective_tensor_power g r R where
  toFun := exists_ball_eventually_regular P
  map_add' x y := by simp only [exists_ball_eventually_regular, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [exists_ball_eventually_regular, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem transpose_mul_symplectic_from_rows {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem pairing_mem_extend {U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, bilinear_operation_bound v v' ∈ L) {p q}
    (hp : p ∈ extend_matrix_subspace ℂ U) (hq : q ∈ extend_matrix_subspace ℂ U) : tensor_power_pairing ℂ p q ∈ extend_matrix_subspace ℂ L := by
  refine map_scalar_extension_mem (tensor_power_pairing ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine map_scalar_extension_mem _ _ (fun x hx => ?_) p hp
  have e : intermediate_field_of_polynomial_hypotheses (bilinear_operation_bound x y) = bilinear_operation_bound (intermediate_field_of_polynomial_hypotheses x) (intermediate_field_of_polynomial_hypotheses y) := bilinear_map_base_change (Rat.castHom ℂ) x y
  have := map_mem_matrix_span ℂ (h x hx y hy)
  change intermediate_field_of_polynomial_hypotheses _ ∈ _ at this
  rw [e] at this
  exact this
theorem generated_tensor_power_pairing {p q : is_admissible_matrix.is_projective_tensor_power g r ℚ} (hp : GeneratedFunctionAlgebra p) (hq : GeneratedFunctionAlgebra q) : GeneratedFunctionAlgebra (tensor_power_pairing ℚ p q) := by
  have blo_104 : GeneratedFunctionAlgebra (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((GeneratedFunctionAlgebra.mul (fun i j => hq j i) blo_104).mul hp).fg_adjoin_and_is_transcendence_basis ((GeneratedFunctionAlgebra.mul (fun i j => hp j i) blo_104).mul hq)

end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
