import P.IsTermOrderedIsoMulInv_M39530

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.analytic_matrix_data
open Matrix Complex SiegelGeometry Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem block_matrix_add {R : Type} [Field R] (c c' : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : is_admissible_matrix.IteratedIdealBounds r R) :
    bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') :=
  (map_add (assemble_block_linear_map g r R) (c, a, v, S) (c', a', v', S')).symm

theorem block_matrix_congr {R : Type} [Field R] {c : R} {a a' : upper_half_plane_relation g R} {v v' : is_projective_tensor_power g r R} {S S' : is_admissible_matrix.IteratedIdealBounds r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c a' v' S' := by rw [h1, h2, h3]

theorem symmetric_matrix_block_decomposition (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : aeval_zero_of_universal_vanishing A =
    bounded_aeval_of_common_denominator 0 (aeval_zero_of_universal_vanishing (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine matrix_eq_of_specialization_eq fun x y => ?_
  rw [specialization_block_formula, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [aeval_zero_of_universal_vanishing, spe_100, h.apply]

theorem bilinear_from_rows_eq_neg (v : is_projective_tensor_power g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    bilinear_operation_bound v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [bilinear_operation_bound, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def analytic_bound_of_sum (X Z : Matrix (Fin g) (Fin g) ℝ) : upper_half_plane_relation g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def bilinear_indexed_matrix (j : upper_half_plane_relation g ℝ) (v : is_projective_tensor_power g r ℝ) : upper_half_plane_relation (g + r) ℝ := bounded_aeval_of_common_denominator 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • bilinear_operation_bound v (j * v)))

theorem bilinear_matrix_entries_bounded (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : is_projective_tensor_power g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |bilinear_indexed_matrix (analytic_bound_of_sum X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × is_projective_tensor_power g r ℝ => analytic_bound_of_sum p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × is_projective_tensor_power g r ℝ =>
      bilinear_indexed_matrix (analytic_bound_of_sum p.1 p.2.1) p.2.2 := by
    refine (assemble_block_linear_map g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × is_projective_tensor_power g r ℝ => ((0 : ℝ), analytic_bound_of_sum p.1 p.2.1, -(analytic_bound_of_sum p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • bilinear_operation_bound p.2.2 (analytic_bound_of_sum p.1 p.2.1 * p.2.2)))) ?_
    unfold bilinear_operation_bound
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : power_series_order_ideal (g + r) × power_series_order_ideal (g + r), |bilinear_indexed_matrix (analytic_bound_of_sum p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) =>
    |bilinear_indexed_matrix (analytic_bound_of_sum X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem elliptic_coordinate_decomposition {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    bounded_aeval_of_common_denominator 0 (complex_of_rooted_direction_system (local_component_lifting T)) (-(complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) (-(is_semisimple_ad_of_commuting T).map im - (2 : ℝ)⁻¹ • bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) +
      aeval_zero_of_universal_vanishing (T.map im) = bilinear_indexed_matrix (analytic_bound_of_sum ((local_component_lifting T).map re) ((local_component_lifting T).map im)⁻¹) (elliptic_quotient_parameter T) := by
  have e1 : analytic_bound_of_sum ((local_component_lifting T).map re) ((local_component_lifting T).map im)⁻¹ = complex_of_rooted_direction_system (local_component_lifting T) + aeval_zero_of_universal_vanishing ((local_component_lifting T).map im) := by
    simp [analytic_bound_of_sum, complex_of_rooted_direction_system, aeval_zero_of_universal_vanishing, fromBlocks_add]
  have e2 : aeval_zero_of_universal_vanishing ((local_component_lifting T).map im) * elliptic_quotient_parameter T = -fromRows ((adjoint_conjugate_bracket_coordinates T).map im) 0 := by
    rw [aeval_zero_of_universal_vanishing, elliptic_quotient_parameter, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((local_component_lifting T).map im).PosDef from h.2.2).isUnit)]
  rw [symmetric_matrix_block_decomposition _ (h.1.map _), e1, bilinear_indexed_matrix, Matrix.add_mul, e2, block_matrix_add, add_zero]
  refine block_matrix_congr rfl ?_ ?_
  · show _ + fromRows ((adjoint_conjugate_bracket_coordinates T).map im) 0 = -(_ + -_)
    abel
  · have spe_100 : bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T + -fromRows ((adjoint_conjugate_bracket_coordinates T).map im) 0) =
        bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T) - bilinear_operation_bound (elliptic_quotient_parameter T) (fromRows ((adjoint_conjugate_bracket_coordinates T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (tensor_power_pairing g r ℝ (elliptic_quotient_parameter T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • bilinear_operation_bound _ _)
    rw [spe_100, bilinear_from_rows_eq_neg]
    ext i j
    simp [is_semisimple_ad_of_commuting, exists_nonzero_twisted_power_sum, Matrix.mul_apply]
    ring

theorem transform_bilinear_operation (p q : is_projective_tensor_power g r ℝ) : exists_nonzero_twisted_power_sum (bilinear_operation_bound p q) = bilinear_operation_bound (exists_nonzero_twisted_power_sum p) (exists_nonzero_twisted_power_sum q) := by
  have blo_104 : exists_nonzero_twisted_power_sum (J (Fin g) ℝ) = J (Fin g) ℂ := map_symplectic_matrix_1 ofRealHom
  have hs : ∀ A B : is_admissible_matrix.IteratedIdealBounds r ℝ, exists_nonzero_twisted_power_sum (A - B) = exists_nonzero_twisted_power_sum A - exists_nonzero_twisted_power_sum B := fun A B => by ext; simp [exists_nonzero_twisted_power_sum]
  simp only [bilinear_operation_bound, hs, real_matrix_map_mul, blo_104]
  rfl

theorem mab_100 (l1 : coefficientNorm_1) (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (𝔥 : Lie (g + r)) {T : WittCoordinateLift (g + r)} (h : is_admissible_matrix.SmallRangeSequence 𝔥 T) :
    exists_nonzero_twisted_power_sum (bounded_aeval_of_common_denominator 0 (complex_of_rooted_direction_system (local_component_lifting T)) (-(complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))
      (-(is_semisimple_ad_of_commuting T).map im - (2 : ℝ)⁻¹ • bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) ∈ period_matrix_submodule g := finite_span_of_bounded_images ofRealHom ((l1 g).1 (local_component_lifting T) a1.2).2.1
  rw [(number_field_polynomial_data_2 g r T a1).2.2.1] at a3
  have antilinear_part_eq : tensor_power_pairing g r ℂ (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) = exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) :=
    (transform_bilinear_operation _ _).symm
  have period_pairing_sequence := real_matrix_map_mul (complex_of_rooted_direction_system (local_component_lifting T)) (elliptic_quotient_parameter T)
  generalize complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T = w at *
  generalize bilinear_operation_bound (elliptic_quotient_parameter T) w = β at *
  have iterate_two_pow_le_ack : assemble_block_linear_map g r ℂ (I, exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)), I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum w, (2 * I) • is_semisimple_ad_of_commuting T - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum β) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := a3
  have hcj : ∀ c a b S, exists_alg_equiv_of_fixed_values (assemble_block_linear_map g r ℂ (c, a, b, S)) = assemble_block_linear_map g r ℂ (starRingEnd ℂ c, exists_alg_equiv_of_fixed_values a, exists_alg_equiv_of_fixed_values b, exists_alg_equiv_of_fixed_values S) :=
    (exists_block_matrix_of_scale_conditions m1 𝔥 hp).conj
  have h_loc_19016 : ∀ c a b S c' a' b' S', a ∈ period_matrix_submodule g → a' ∈ period_matrix_submodule g → ad (assemble_block_linear_map g r ℂ (c, a, b, S)) (assemble_block_linear_map g r ℂ (c', a', b', S')) =
      assemble_block_linear_map g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', tensor_power_pairing g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (exists_block_matrix_of_scale_conditions m1 𝔥 hp).exists_integral_commutator_expansion
  have le_one_sub_inv_mul : exists_alg_equiv_of_fixed_values _ ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := lie_uniform_bound 𝔥 iterate_two_pow_le_ack
  rw [hcj] at le_one_sub_inv_mul
  have R : assemble_block_linear_map g r ℂ (0, exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)), -exists_nonzero_twisted_power_sum w, -(2 : ℂ) • exists_nonzero_twisted_power_sum ((is_semisimple_ad_of_commuting T).map im) - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum β) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := by
    convert (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem iterate_two_pow_le_ack le_one_sub_inv_mul) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [exists_nonzero_twisted_power_sum, exists_alg_equiv_of_fixed_values] <;> ring
  have W : assemble_block_linear_map g r ℂ (1, 0, exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T), is_semisimple_ad_of_commuting T + exists_alg_equiv_of_fixed_values (is_semisimple_ad_of_commuting T)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := by
    convert (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem iterate_two_pow_le_ack le_one_sub_inv_mul) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [exists_nonzero_twisted_power_sum, exists_alg_equiv_of_fixed_values] <;> ring
  have U := commutator_mem_scalar_extension 𝔥 _ W _ R
  rw [h_loc_19016 _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, antilinear_part_eq, ← period_pairing_sequence] at U
  convert add_mem R ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (map_block_construction_1 ofRealHom _ _ _ _).trans ?_
  show assemble_block_linear_map g r ℂ (ofRealHom 0, exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)), exists_nonzero_twisted_power_sum (-w), exists_nonzero_twisted_power_sum (-(is_semisimple_ad_of_commuting T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [ad_apply_eq_sum]) (Prod.ext ?_ ?_)))
  · ext
    simp [exists_nonzero_twisted_power_sum]
  · ext
    simp [exists_nonzero_twisted_power_sum]
    ring

theorem graded_domain_degree_bound (l1 : coefficientNorm_1) (exi_119 : period_coordinate_list) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) : differential_estimate_1 := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨period_change_of_coordinates l1 exi_119 polynomial_matrix_data_5 m1 number_field_polynomial_data_2 algebra_identity_eq_1 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (commutator_mem_scalar_extension 𝔥) T Δ h
    have b := shift _ (commutator_mem_scalar_extension 𝔥) (T + Δ) (-Δ) (by rw [operator_neg]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(exists_invariant_square_neg_one number_field_polynomial_data_2 h₀.1).2.1, Matrix.smul_mul, derivation_mul_period_eq_zero_1, smul_zero]
  · rw [(exists_invariant_square_neg_one number_field_polynomial_data_2 h₀.1).2.1, Matrix.mul_assoc, (exists_invariant_square_neg_one number_field_polynomial_data_2 h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := bilinear_matrix_entries_bounded g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).smul_mem (-I) (mab_100 l1 m1 number_field_polynomial_data_2 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, blm_100, -, par_102, auxiliary_height_bound⟩ := hT.2.1
  obtain ⟨Z, map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le⟩ := SiegelGeometry.Count_1.is_dependent_over_set.exists_bounded_inverse_1 ((local_component_lifting T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (blm_100 a) (sq_nonneg _)) hc.le) (par_102 m)
  have k := hC ((local_component_lifting T).map re) Z (elliptic_quotient_parameter T) (fun a b => le_max_of_le_left ((auxiliary_height_bound a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (unit_equation_ratio_height_le a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv map_zeta_ratio_inv_action, ← elliptic_coordinate_decomposition h.1] at k
  generalize bounded_aeval_of_common_denominator 0 (complex_of_rooted_direction_system (local_component_lifting T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (reduced_period_matrix_bound hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [exists_nonzero_twisted_power_sum, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [exists_nonzero_twisted_power_sum, aeval_zero_of_universal_vanishing, add_comm]

end is_admissible_matrix.analytic_matrix_data
