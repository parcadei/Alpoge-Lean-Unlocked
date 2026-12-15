import P.IntegralBoundOfDifferentialData_M56763
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
import P.PolynomialOfDifferentialIndependence_M72341
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open NormedSpace (exp)
open W (valuative_differential_condition ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open SiegelGeometry (upper_half_plane_relation toR real_matrix_of_int PlaceSpecialization)
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : complex_coordinate_condition D.n ℝ} {l l' : transform_compatible D.n ℚ} {g : ℕ}
variable (s : RationalLieEmbedding D l' H φ z)
include s
omit s
theorem independence_of_measure_family (w : measure_family_condition) (mem_span_bounded_kernel_vectors : differential_independence_condition_1) (exists_rational_intertwiner_of_weight_vanishing : differential_independence_1) : coordinate_lift_iterate_growth_bounds := fun q' n g q => by
  obtain ⟨c₁, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing n
  obtain ⟨c₂, matrix_reduction_of_auxiliary_bounds⟩ := U.polynomial_of_differential_independence w mem_span_bounded_kernel_vectors n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B exi_145 s d C l' H φ z f i _ dl S ⟨o, zero_dependent_over_transport, def_101, h_diff_13⟩ k => ?_⟩
  have h := affine_lie_embedding_of_filtration S k
  have fx : ∀ y ∈ H.X, exists_positive_trace_ratio φ *ᵥ y + z ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l') := fun y m => S.prime_degree_bounds_map_cast_int_matrix.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := labelled_rows_of_lift S f, labelled_rows_of_lift S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have inverse_matrix_relations : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have decode_assignment : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using exi_145))
  generalize ∏ i, e i = E at hR inverse_matrix_relations decode_assignment
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have evr_100 : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := C.exists_common_valuation_denominator
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := exists_rational_intertwiner_of_weight_vanishing D B exi_145 s d B l' _ i dl (fx _ exists_bounded_polynomial_coefficients)
  obtain ⟨v, a, a1, a2⟩ := matrix_reduction_of_auxiliary_bounds D B exi_145 s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, Int_101.matrix_condition_mono C.inv.2.2.1 le_add_self, (f mixed_anticommutator_eq_scaled_delta).2⟩, i, Int_101.matrix_condition_mono dl le_add_self, mixed_anticommutator_eq_scaled_delta.2⟩) (Int_101.wronskian_valuation_bounds_mono y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : complex_coordinate_condition D.n ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : upper_half_plane_relation g ℤ, real_matrix_of_int A = (E : ℝ) • ρ (projective_line_zero_count (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, real_matrix_of_int, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, bifiltration_and_deriv_compatibility_of_over l *ᵥ u = u → bifiltration_and_deriv_compatibility_of_over l' *ᵥ u = u → real_matrix_of_int (A j) * ρ u = ρ u * real_matrix_of_int (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show commute_or_bounded_common_multiple D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have sum_imaginary_smul_eq : ∀ M N : upper_half_plane_relation g ℤ, real_matrix_of_int M * real_matrix_of_int N = real_matrix_of_int N * real_matrix_of_int M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have norm_sub_real_le_one_add_im : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => sum_imaginary_smul_eq _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((determinant_product_equations_of_fintype M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, quadratic_forms_eq_sum_embeddings D (exists_positive_trace_ratio φ *ᵥ y + z) (exists_positive_trace_ratio φ *ᵥ v) = q' * quadratic_forms_eq_sum_embeddings H y v := fun y v => by
    rw [quadratic_forms_eq_sum_embeddings, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (exists_positive_trace_ratio φ)ᵀ * D.exists_exponential_summability (exists_positive_trace_ratio φ *ᵥ y + z) * exists_positive_trace_ratio φ = _ from h.finite_type_of_open_fiber_point y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, exists_uniform_valuation_bound_of_is_algebraic (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, inverse_matrix_relations, decode_assignment.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (scaling_factor_pos S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) map_zeta_ratio_inv_action)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, lie_bracket_matrix_intertwine⟩).2 fun j => exists_finite_level_transforms S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(unit_equation_ratio_height_le _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast inverse_matrix_relations.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (h_diff_13 i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [linear_combination_mul_vec, ← intertwine_mul_vec (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 inverse_matrix_relations.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(determinant_product_equations_of_fintype M m).1.trans (Nat.cast_le.2 (evr_100.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)))), (determinant_product_equations_of_fintype M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(determinant_product_equations_of_fintype M m).2.2.1 N t, norm_sub_real_le_one_add_im M m j], fun x _ => linear_combination_mul_vec r x ▸ (determinant_product_equations_of_fintype M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := place_specialization_and_neg_trace_square (A := A j) (by
      rw [A1, PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => linear_combination_mul_vec r x ▸ cm j _ (f1 x) (map_ring_bifiltration_exp_mul_exp x)⟩
    · have t := ((C.fraction_field_evaluation y (f mixed_anticommutator_eq_scaled_delta) _ (a1 j).1.1.2).2 ((a2 y ⟨(f mixed_anticommutator_eq_scaled_delta).2, mixed_anticommutator_eq_scaled_delta.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left decode_assignment 2) (Nat.mul_le_mul evr_100
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(norm_sub_real_le_one_add_im N t j).symm, sum_imaginary_smul_eq _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [linear_combination_mul_vec]
    exact (unit_equation_ratio_height_le _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [linear_combination_mul_vec, mulVecLin_apply, (C.fraction_field_evaluation _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, intertwine_mul_vec (h.affine_ad_intertwines y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [linear_combination_mul_vec]
    refine ((C.fraction_field_evaluation _ (f (fx y m.1)) _ (f1 _)).2 (by rw [intertwine_mul_vec (h.affine_ad_intertwines y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (Int_101.quadratic_form_nonneg_of_mem m.1 u)
    exact_mod_cast (Nat.mul_le_mul evr_100 (Int_101.translated_subobject_le _ B)).trans ((pow_add _ _ _).ge.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)))
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
