import P.DifferentiableAtDetOfEntries_M58639
import P.TensorPowerHeightLe_M32556
import P.MatrixSubmoduleBoundCombined_M95602
import P.CoordinateDegreeHolds_M79144
import P.DifferentialHeightDataMono_M70020
import P.BinaryPolynomialRelations_M87296

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul to_real_of_int up)
open finite_scale_index.polynomial_differentiation_condition_1.T (map_pow_and_aeval_of_map_mul_right clear)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y v : complex_coordinate_condition D.n ℝ} {T : ℝ}

theorem eventually_norm_sub_fderiv_le_second_variable {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem mul_le_pow_add_of_le_pow (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem nat_cast_le_pow_self (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using map_pow_and_aeval_of_map_mul_right C 0 t
theorem abs_le_pow_of_sq_le {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def sum_sq_norm_inner_matrix_mul_vec_eq (J A : upper_half_plane_relation g ℝ) : ℝ := (J * A * J * A).trace
theorem real_matrix_descent_eq_int_cast {σ : WittCoordinateLift g} (h : σ ∈ exi_130 g) {A : upper_half_plane_relation g ℤ} (s : PlaceSpecialization (real_matrix_of_int A)) (c : complex_of_rooted_direction_system σ * real_matrix_of_int A = real_matrix_of_int A * complex_of_rooted_direction_system σ) :
    sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) (real_matrix_of_int A) = (eval_ratio_field_descent A : ℤ) := by
  have j := ((coefficient_norm_estimate g).1 σ h).1
  replace s : _ = _ := s
  rw [eval_ratio_field_descent, Int.cast_neg, ← Rat.cast_intCast, ← SiegelGeometry.finite_place_chordal_distance_properties.T.trace_extension, ← SiegelGeometry.finite_place_chordal_distance_properties.T.trace_to_real_1, to_real_of_int, real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, sum_sq_norm_inner_matrix_mul_vec_eq,
    ← trace_neg, show real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show real_matrix_of_int Aᵀ = (real_matrix_of_int A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * complex_of_rooted_direction_system σ + real_matrix_of_int A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * real_matrix_of_int A) * real_matrix_of_int A)
theorem specialization_cast_real_iff {A : upper_half_plane_relation g ℤ} : PlaceSpecialization (real_matrix_of_int A) ↔ PlaceSpecialization A := by
  rw [PlaceSpecialization, PlaceSpecialization, ← show real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (real_matrix_of_int A)ᵀ = real_matrix_of_int Aᵀ from rfl,
    ← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [real_matrix_of_int, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem card_le_pow_of_binary_map_height_bound (pow_100 : SiegelGeometry.valuation_reduction_principle) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ exi_130 g, ∀ (𝒜 : Set (upper_half_plane_relation g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, PlaceSpecialization (real_matrix_of_int A) ∧ sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) (real_matrix_of_int A) ≤ ν) → complex_of_rooted_direction_system σ ∈ Submodule.span ℝ (real_matrix_of_int '' 𝒜) → ∃ δ : SiegelGeometry.GermExpressionBound g,
      (∀ i j, |complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, PlaceSpecialization A → ∀ i j, (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A := by
  obtain ⟨c, hc, pow_100⟩ := pow_100 g
  obtain ⟨a, ha, H⟩ := SiegelGeometry.binary_polynomial_relations g c hc
  obtain ⟨b, hb, H'⟩ := SiegelGeometry.coordinate_degree_holds (power_series_order_ideal g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, maximal_valuation_difference, has_prescribed_valuation_weights_1, has_prime_valuation_power_bound, coordinate_valuation_1⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν denominator_ne_zero_and_spec h hs => ?_⟩
  obtain ⟨δ, r⟩ := pow_100 σ hσ
  have e := SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold δ hσ
  obtain ⟨χ, x1, deformed_anticommutator⟩ : ∃ χ : power_series_order_ideal g → ℝ, (∀ i, χ (.inl i) = ((SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im) ∧
    SiegelGeometry.DifferentialHeightData a (SiegelGeometry.finite_type_of_open_fiber_point (SiegelGeometry.arithmeticAction_1 δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((SiegelGeometry.type_a_root_relations_1 _ _ _ _ _ m0 ((SiegelGeometry.type_a_root_relations_1 _ Unit _ _ _ ha deformed_anticommutator).1 _ m0 (min_le_left _ _))).2 _ _
    ((SiegelGeometry.type_a_root_relations_1 _ Unit _ _ _ hb (H' _ _ deformed_anticommutator).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, PlaceSpecialization A → ∀ i j, χ i * (χ j)⁻¹ * (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j ^ 2 ≤ R * sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A := fun A s i j => by
    have n : sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A = sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ)) (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) := by
      rw [sum_sq_norm_inner_matrix_mul_vec_eq, sum_sq_norm_inner_matrix_mul_vec_eq, e, ← mul_assoc, trace_mul_comm _ (real_matrix_of_int δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (real_matrix_of_int δ⁻¹.1) (real_matrix_of_int δ.1), real_matrix_inv_mul, one_mul]
    have s' := SiegelGeometry.finite_place_chordal_distance_properties.T.place_specialization_mul_1 δ s
    generalize real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A by
      rw [n, sum_sq_norm_inner_matrix_mul_vec_eq, ← SiegelGeometry.finite_place_chordal_distance_properties.T.exists_spanning_families_of_power_bound coefficient_norm_estimate r.1 s', ← SiegelGeometry.finite_place_chordal_distance_properties.T.kronecker_apply_1, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) coordinate_valuation_1).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have h_le_4323 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le maximal_valuation_difference denominator_ne_zero_and_spec
  have mixed_anticommutator_eq_scaled_delta : ∀ i, (SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (real_matrix_of_int δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (real_matrix_of_int δ.1 * real_matrix_of_int A * real_matrix_of_int δ⁻¹.1) _ _ = 0
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3, real_matrix_of_int, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have map_zeta_ratio_inv_action : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left map_zeta_ratio_inv_action (mul_self_nonneg (SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im)]
  have y2 : ∀ i, ((SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 has_prescribed_valuation_weights_1).trans (le_mul_of_one_le_right R.cast_nonneg denominator_ne_zero_and_spec))
  have h_le_4472 : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, mixed_anticommutator_eq_scaled_delta i⟩, by rw [(x1 i).2]; exact ⟨mixed_anticommutator_eq_scaled_delta i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |SiegelGeometry.aeval_zero_of_universal_vanishing ((SiegelGeometry.arithmeticAction_1 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) has_prescribed_valuation_weights_1).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (mixed_anticommutator_eq_scaled_delta i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have power_growth_estimate_of_le_pow := (le_mul_of_one_le_left (abs_nonneg _) has_prime_valuation_power_bound).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ) + SiegelGeometry.aeval_zero_of_universal_vanishing ((SiegelGeometry.arithmeticAction_1 δ.1 σ).map im)) i j) (SiegelGeometry.aeval_zero_of_universal_vanishing ((SiegelGeometry.arithmeticAction_1 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_le_4323 R.cast_nonneg, mul_le_mul_of_nonneg_right maximal_valuation_difference (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := deformed_anticommutator.2.1 i
    have p2 := deformed_anticommutator.2.1 j
    have shifted_commutator_sandwich_eq_zero := k A s i j
    have := mul_le_mul (mul_le_mul (h_le_4472 i).2 (h_le_4472 j).1 p2.le (by positivity)) shifted_commutator_sandwich_eq_zero (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j)]

theorem cast_mul_vec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : complex_coordinate_condition b ℤ) : projective_line_zero_count (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ projective_line_zero_count v :=
  funext fun i => by simp [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
theorem real_pairing_eq_int_cast (a b : complex_coordinate_condition D.n ℤ) : projective_line_zero_count a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ projective_line_zero_count b = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ b : ℤ) := by
  simp [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct, scaled_mul_mem_filtration]
theorem map_ad_int_eq_real (a : complex_coordinate_condition D.n ℤ) : ad D.L ℝ (projective_line_zero_count a) = real_matrix_of_int (ad D.L ℤ a) := by
  ext i j; simp [ad, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, real_matrix_of_int, Matrix.sum_apply, -zsmul_eq_mul]
theorem quadratic_forms_bound (h : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D y v := (fiber_matrix_pos_def (mem_homogeneous_system_1 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem eq_zero_of_quadratic_form_nonpos (h : y ∈ D.X) (e : quadratic_forms_eq_sum_embeddings D y v = 0) : v = 0 := by_contra fun z => ((fiber_matrix_pos_def (mem_homogeneous_system_1 h)).dotProduct_mulVec_pos z).ne' e
theorem metric_eq_neg_killing_on_subspace (e : ad D.L ℝ y *ᵥ v = 0) : D.exists_exponential_summability y *ᵥ v = -(scaled_mul_mem_filtration D.L ℝ *ᵥ v) := by
  rw [IsHypersurfacePresentation.exists_exponential_summability, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem pairing_eq_of_polynomial_constraint (e : ad D.L ℝ y *ᵥ v = 0) : quadratic_forms_eq_sum_embeddings D y v = -(v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := by rw [quadratic_forms_eq_sum_embeddings, metric_eq_neg_killing_on_subspace e, dotProduct_neg]
theorem quadratic_form_smul_2 (c : ℝ) : quadratic_forms_eq_sum_embeddings D y (c • v) = c ^ 2 * quadratic_forms_eq_sum_embeddings D y v := by
  simp only [quadratic_forms_eq_sum_embeddings, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem quadratic_form_add_le (h : y ∈ D.X) (u v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D y (u + v) ≤ 2 * quadratic_forms_eq_sum_embeddings D y u + 2 * quadratic_forms_eq_sum_embeddings D y v := by
  have := quadratic_forms_bound h (u - v)
  simp only [quadratic_forms_eq_sum_embeddings, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem exists_transpose_row_expansion (P : matrix_transformation_group D.n) (v : complex_coordinate_condition D.n ℝ) : ∃ c : complex_coordinate_condition D.n ℝ, v = ∑ i, c i • projective_line_zero_count (P.1ᵀ i) := ⟨exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (lift_mul_inv_and_inv_mul P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mul_comm]⟩
def sum_mul_vec_smul (R : Fin D.n → upper_half_plane_relation g ℤ) (v : complex_coordinate_condition D.n ℤ) : upper_half_plane_relation g ℤ := ∑ k, v k • R k
variable (l r) in
structure IntegralMatrixRealization (m : ℕ) (V : transform_compatible D.n ℤ) (R : Fin D.n → upper_half_plane_relation g ℤ) : Prop where
  m0 : 0 < m
  hV : real_matrix_of_int V = (m : ℝ) • (1 + bifiltration_and_deriv_compatibility_of_over l)
  hR : ∀ v, real_matrix_of_int (sum_mul_vec_smul R v) = (m : ℝ) • real_linear_combination r (projective_line_zero_count v)
variable (D τ) in
structure ProjectiveLatticeEmbedding (y : complex_coordinate_condition D.n ℝ) (T : ℝ) (P : matrix_transformation_group D.n) (δ : SiegelGeometry.GermExpressionBound g) : Prop where
  hP : ∀ i, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (P.1ᵀ i)) ≤ T
  blo_104 : ∀ i j, |complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, PlaceSpecialization A → ∀ i j, (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j ^ 2 ≤ T * sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system (τ y)) A

variable (h : IterateGrowthBounds D l r τ B q) {m : ℕ} {V : transform_compatible D.n ℤ} {R : Fin D.n → upper_half_plane_relation g ℤ}
include h
theorem conjugate_matrix_action_bound : ∃ m V R, IntegralMatrixRealization l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b exi_122 evr_100 blm_100 using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (blm_100 k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => exi_122 k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => evr_100 k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [real_matrix_of_int, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [bifiltration_and_deriv_compatibility_of_over, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [real_matrix_of_int, sum_mul_vec_smul, real_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply, this, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem quadratic_form_action_invariant (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D y (bifiltration_and_deriv_compatibility_of_over l *ᵥ v) = quadratic_forms_eq_sum_embeddings D y v := by
  have := (exists_graded_family_model h).quadratic_forms_eq_sum_embeddings (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem real_linear_combination_period_formula (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : complex_of_rooted_direction_system (τ y) * real_linear_combination r v = real_linear_combination r v * complex_of_rooted_direction_system (τ y) :=
  sub_eq_zero.1 (by rw [fixed_vector_theta_identity h hy b, e, map_zero, smul_zero])
theorem quadratic_form_transform_le (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v) : sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system (τ y)) (real_linear_combination r v) ≤ (B + q) * quadratic_forms_eq_sum_embeddings D y v := by
  obtain ⟨p, k, p1, p2, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩ : ∃ p k, bifiltration_and_deriv_compatibility_of_over l *ᵥ p = p ∧ p ∈ D.pp y ∧ bifiltration_and_deriv_compatibility_of_over l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := prime_ideal_chart_criterion h hy.2 (prime_ideal_chart_criterion h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, ad_sq_eq_neg (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : quadratic_forms_eq_sum_embeddings D y (k + p) = quadratic_forms_eq_sum_embeddings D y k + quadratic_forms_eq_sum_embeddings D y p := by
    rw [pairing_eq_of_polynomial_constraint mul_106, quadratic_form_eq_dot_product hy.1 p2, quadratic_forms_eq_sum_embeddings, mulVec_add, metric_eq_neg_killing_on_subspace mul_106, show D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (mem_fiber_iff (mem_homogeneous_system_1 hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, scaled_pairing_comm p k]
    ring
  have t1 := (h.fraction_field_evaluation y hy p p1).1 p2
  have t2 := (h.fraction_field_evaluation y hy k shifted_commutator_sandwich_eq_zero).2 mul_106
  have a1 := (dist_le_of_approximates_linear h hy p1 p2).1
  have a2 := real_linear_combination_period_formula h hy shifted_commutator_sandwich_eq_zero mul_106
  have j := ((coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [coordinate_map_eq_sum] at t1 t2
  rw [e, map_add, sum_sq_norm_inner_matrix_mul_vec_eq, show complex_of_rooted_direction_system (τ y) * (real_linear_combination r k + real_linear_combination r p) * complex_of_rooted_direction_system (τ y) = real_linear_combination r p - real_linear_combination r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * complex_of_rooted_direction_system (τ y) + real_linear_combination r k * j + complex_of_rooted_direction_system (τ y) * a1 - j * real_linear_combination r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (real_linear_combination r p) (real_linear_combination r k), ← sq]
  nlinarith [mul_nonneg q0.le (quadratic_forms_bound hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (quadratic_forms_bound hy.1 p)]
theorem IntegralMatrixRealization.exists_base_coordinates_of_galois_stable_line (z : IntegralMatrixRealization l r m V R) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (u : complex_coordinate_condition D.n ℤ) :
    bifiltration_and_deriv_compatibility_of_over l *ᵥ projective_line_zero_count (V *ᵥ u) = projective_line_zero_count (V *ᵥ u) ∧ quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (V *ᵥ u)) ≤ m ^ 2 * (4 * quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count u)) := by
  rw [cast_mul_vec, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (exists_graded_family_model h).matrix_evaluations_eq_on_domain, quadratic_form_smul_2, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((quadratic_form_add_le hy.1 _ _).trans_eq (by rw [quadratic_form_action_invariant h hy]; ring)) (sq_nonneg _)⟩
theorem IntegralMatrixRealization.sum_sq_norm_inner_matrix_mul_vec_eq (z : IntegralMatrixRealization l r m V R) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {u : complex_coordinate_condition D.n ℤ} (b : bifiltration_and_deriv_compatibility_of_over l *ᵥ projective_line_zero_count u = projective_line_zero_count u) :
    PlaceSpecialization (real_matrix_of_int (sum_mul_vec_smul R u)) ∧ sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system (τ y)) (real_matrix_of_int (sum_mul_vec_smul R u)) ≤ (B + q) * (m ^ 2 * quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count u)) := by
  have b' : bifiltration_and_deriv_compatibility_of_over l *ᵥ (m : ℝ) • projective_line_zero_count u = (m : ℝ) • projective_line_zero_count u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← quadratic_form_smul_2]
  exact ⟨(h.lie _ _ b' b').1, quadratic_form_transform_le h hy b'⟩
theorem exists_common_valuation_denominator : ∃ Z : Set (upper_half_plane_relation g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ PlaceSpecialization (real_matrix_of_int A) ∧ eval_ratio_field_descent A ≤ B ∧
    ∀ v, bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v → real_matrix_of_int A * real_linear_combination r v = real_linear_combination r v * real_matrix_of_int A) ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), (∀ A ∈ Z, complex_of_rooted_direction_system (τ y) * real_matrix_of_int A = real_matrix_of_int A * complex_of_rooted_direction_system (τ y)) ∧
      ∀ m V R, IntegralMatrixRealization l r m V R → ∀ U : Set (complex_coordinate_condition D.n ℤ), y ∈ Submodule.span ℝ (projective_line_zero_count '' U) →
        complex_of_rooted_direction_system (τ y) ∈ Submodule.span ℝ (real_matrix_of_int '' (sum_mul_vec_smul R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, k⟩ := h.exists_common_valuation_denominator
  refine ⟨Z, fun A a => ⟨(determinant_product_equations_of_fintype A a).2.2.1, specialization_cast_real_iff.2 (determinant_product_equations_of_fintype A a).2.1, (determinant_product_equations_of_fintype A a).1, (determinant_product_equations_of_fintype A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := real_linear_combination r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) map_zeta_ratio_inv_action)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (determinant_product_equations_of_fintype A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int ((determinant_product_equations_of_fintype A' a').2.2.1 A a)).trans (real_matrix_of_int_mul_3 _ _))) ζ map_zeta_ratio_inv_action).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem integer_matrix_certificate_spec (pow_100 : SiegelGeometry.valuation_reduction_principle) (derivative_transformed_section : adjoint_differential_measure_condition) : uniform_analytic_principle fun c q D _ l r τ B => ∃ m V R, IntegralMatrixRealization l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D Z y → ∃ P δ, ProjectiveLatticeEmbedding D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, exists_rational_intertwiner_of_weight_vanishing⟩ := card_le_pow_of_binary_map_height_bound pow_100 g
  obtain ⟨c, derivative_transformed_section⟩ := derivative_transformed_section n
  obtain ⟨e, e1, e2, spe_100⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := conjugate_matrix_action_bound h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have ScaledDerivationConditions : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k com_109 => le_self_pow₀ (by linarith) com_109.ne'
  have dot_product_singleton_words : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ constantZero_1 (by linarith) _).trans (pow_le_restrict_scalars t (by omega)))
  have bracket_quadratic_form_le : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((nat_cast_le_pow_self t _).trans (pow_le_restrict_scalars t (Nat.le_succ _))))).trans ((ana_101 t _).trans (pow_le_restrict_scalars t spe_100))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := pow_le_restrict_scalars t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (nat_cast_le_pow_self t _).trans (pow_le_restrict_scalars t (by omega)), dot_product_singleton_words.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    bracket_quadratic_form_le.trans l1⟩, fun y hy int_109 => ?_⟩
  obtain ⟨P, hP⟩ := (derivative_transformed_section D B n1 s1 shifted_commutator_sandwich_eq_zero 3 Z y int_109).1
  replace hP : ∀ i, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ pow_le_restrict_scalars (hx ▸ t) e2)
  obtain ⟨Z', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_common_valuation_denominator h
  have log_product_ratio_le_matrix_bound : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := exists_rational_intertwiner_of_weight_vanishing _ (exists_combined_theta_data h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.exists_base_coordinates_of_galois_stable_line h hy (P.1ᵀ i)
        refine ⟨(z.sum_sq_norm_inner_matrix_mul_vec_eq h hy f1).1, (z.sum_sq_norm_inner_matrix_mul_vec_eq h hy f1).2.trans ?_⟩
        have := quadratic_forms_bound hy.1 (projective_line_zero_count (P.1ᵀ i))
        have := quadratic_forms_bound hy.1 (projective_line_zero_count (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(map_zeta_ratio_inv_action A a).2.1, (real_matrix_descent_eq_int_cast (exists_combined_theta_data h hy) (map_zeta_ratio_inv_action A a).2.1 ((determinant_product_equations_of_fintype y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (map_zeta_ratio_inv_action A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((determinant_product_equations_of_fintype y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := exists_transpose_row_expansion P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = real_matrix_of_int V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, cast_mul_vec _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((map_pow_and_aeval_of_map_mul_right _ _ t).trans (pow_le_restrict_scalars t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (map_pow_and_aeval_of_map_mul_right _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))

end finite_scale_index.polynomial_differentiation_condition_1.R
