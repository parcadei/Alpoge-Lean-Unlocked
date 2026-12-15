import P.BackwardOrbitLevelCompatibility_M49571

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 theta_transformation_law_1)
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem symmetric_theta_factorization (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : weight_lt_of_boundary_bound τ x y = PeriodUniformization (-J (Fin g) ℤ) x (finite_place_chordal_distance_properties.complex_series_value τ) y := by
  rw [weight_lt_of_boundary_bound, PeriodUniformization, add_comm, exists_integral_adjoint_separator, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over (-J (Fin g) ℤ) from rfl, map_neg, number_field_prime_condition_16.map_symplectic_matrix_real,
    neg_mulVec, dotProduct_neg, MatrixSubmoduleGeometry.eval_product_coeff_relation, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem matrix_group_data_comparison (M : ℕ) (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : exi_113 M τ y = is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M y := funext fun c => by
  rw [exi_113, symmetric_theta_factorization, is_algebraic_of_mem_adjoin_1]
  congr 1

abbrev e721402 {R : Type} (x : power_series_order_ideal g → R) (b n : Fin r → R) : power_series_order_ideal (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (spe_100 g r).symm

theorem symplectic_pairing_blocks (x x' : power_series_order_ideal g → ℤ) (b n b' n' : Fin r → ℤ) :
    e721402 x b n ⬝ᵥ J _ ℤ *ᵥ e721402 x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : power_series_order_ideal G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [spe_100, dotProduct, Fin.sum_univ_add]
  ring

theorem period_uniformization_reindex (evr_100 : vector_submodule_of_matrix) (N : ℕ) (n : Fin r → ℤ) (T : WittCoordinateLift (g + r)) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (j : ℤ) (x : power_series_order_ideal g → ℤ)
    (b : Fin r → ℤ) : (exists_bounded_rational_witness T fun i => ((e721402 x b (j • -n) i : ℤ) : ℚ) / N) =
      PeriodUniformization (-J (Fin g) ℤ) (exists_fraction_of_adjoin_eq N x) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T)) (((j : ℝ) / N) • elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        is_semisimple_ad_of_commuting T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((evr_100 g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((spe_100 g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [symmetric_theta_factorization, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate]
    ring
  · rw [← ex_int_div, ← number_field_prime_condition_16.determinant_product_equations_add, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem exists_transformed_coordinates {U : upper_half_plane_relation (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ e721402 x b n = e721402 x' b' n :=
  ⟨fun i => (U *ᵥ e721402 x b n) (spe_100 g r (.inl i)), fun i => (U *ᵥ e721402 x b n) (spe_100 g r (.inr (.inl i))),
    funext ((spe_100 g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [spe_100]))))⟩

theorem specialized_vector_coordinate (U : upper_half_plane_relation (g + r) ℤ) (a i) : (algebraic_descent_of_valuation_tests U *ᵥ a) i = (U *ᵥ e721402 a 0 0) (spe_100 g r (.inl i)) := by
  rcases i with i | i <;> simp [algebraic_descent_of_valuation_tests, spe_100, mulVec, dotProduct, Fin.sum_univ_add]

theorem coordinate_vector_add_zsmul (j : ℤ) (n : Fin r → ℤ) (x x' : power_series_order_ideal g → ℤ) (b b') :
    e721402 (j • x' + x) (b + j • b') (j • -n) = e721402 x b 0 + j • e721402 x' b' (-n) :=
  funext ((spe_100 g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem complex_series_coefficient_identity (evr_100 : vector_submodule_of_matrix) {σ} {T T' : WittCoordinateLift (g + r)} {u} (mk : ConjugateLiftConditions σ T T' u) {N : ℕ} (is_compatible_lie_extension : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (PeriodUniformization (-J (Fin g) ℤ) (exists_fraction_of_adjoin_eq N a) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T)) (((j : ℝ) / N) • elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate n)) =
      s * PeriodUniformization (-J (Fin g) ℤ) (exists_fraction_of_adjoin_eq N (algebraic_descent_of_valuation_tests (u (2 * N ^ 2)) *ᵥ a)) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T')) (((j : ℝ) / N) • (elliptic_quotient_parameter T' *ᵥ mixed_monomial_coordinate n + mixed_monomial_coordinate c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := exists_transformed_coordinates row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have auxiliary_polynomial_substitution_1 := period_uniformization_reindex (g := g) evr_100 N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : algebraic_descent_of_valuation_tests U *ᵥ a = x := funext fun i => (specialized_vector_coordinate U a i).trans (by simp [ha])
  have o := symplectic_pairing_blocks (algebraic_descent_of_valuation_tests U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, symplectic_pairing_blocks] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := coordinate_vector_add_zsmul (g := g) j n
  have := h (e721402 (j • 0 + a) (0 + j • 0) (j • -n))
  have z := ex_one_div_is_primitive_root (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (period_uniformization_comp (E := -J (Fin g) ℤ) (exists_fraction_of_adjoin_eq N (j • c)) (exists_fraction_of_adjoin_eq N (algebraic_descent_of_valuation_tests U *ᵥ a)) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T')))
    (((j : ℝ) / N) • elliptic_quotient_parameter T' *ᵥ mixed_monomial_coordinate n)
  rw [PeriodUniformization, ← reduce_vector_add, finite_place_chordal_distance_properties.period_block_identities, Pi.smul_apply, smul_eq_mul, show algebraic_descent_of_valuation_tests U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * e721402 a 0 0 ⬝ᵥ m *ᵥ e721402 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (number_field_prime_condition_16.ex_pow_succ_ne_zero _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [auxiliary_polynomial_substitution_1 T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, auxiliary_polynomial_substitution_1 T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (number_field_prime_condition_16.ex_pow_succ_ne_zero _) (zpow_ne_zero _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (number_field_prime_condition_16.ex_pow_succ_ne_zero _), mul_left_comm (ex _), ← mul_assoc (PeriodUniformization _ _ _ _), mul_comm (PeriodUniformization _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • mixed_monomial_coordinate c = exists_fraction_of_adjoin_eq N (j • c) from funext fun i => by simp [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate]; ring]

open IntermediateField in
theorem exists_extension_containing_root (k : galois_equivariant_correspondence_growth.Equ_100) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : galois_equivariant_correspondence_growth.Equ_100, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := ex_one_div_is_primitive_root h
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank sum_imaginary_smul_eq, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem mem_centralizer_of_ad_zero : prime_power_residue_ring_of_expansion := by
  intro ⟨f, _, _, scaled_det_eq_of_mem_span, _, b, exists_independent_descent⟩ g
  have d := integral_extension_of_frame f
  obtain ⟨M₀, p, h⟩ := polynomial_backward_orbit_and (f.absolute_value_compatibility_15 g 1 one_pos) (backward_orbit_level_compatibility f.absolute_value_compatibility_15 f.intermediate_field_differential f.ring_condition_5 f.hL2 d g)
  refine ⟨M₀, p, fun M hM matrix_directional_derivative => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (matrix_directional_derivative.pow two_ne_zero)
  obtain ⟨⟨number_field_polynomial_data_2, -⟩, g1⟩ := h M hM matrix_directional_derivative
  obtain ⟨C, integral_base_of_positive_level⟩ := T.integral_base_of_positive_level f.hL2 d (MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := exists_extension_containing_root k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := integral_base_of_positive_level τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (upper_half_plane_action · τ) MatrixSubmoduleGeometry.det_bound_one).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le wed_100 σ hσ N is_compatible_lie_extension n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (scaled_det_eq_of_mem_span.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := exists_independent_descent.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N is_compatible_lie_extension n => complex_series_coefficient_identity b.2.1 mk (N := N) is_compatible_lie_extension n
  simp only [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at H
  obtain ⟨constraint_indicator_product, joint_observable_filtration, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ number_field_polynomial_data_2) τ hk.1
  have : ∀ j, ∃ l : power_series_order_ideal g → ℤ, (elliptic_quotient_parameter T')ᵀ j = vᵀ j + mixed_monomial_coordinate l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : is_admissible_matrix.is_projective_tensor_power g r ℝ, v *ᵥ mixed_monomial_coordinate (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, mixed_monomial_coordinate, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (exi_113 M τ (vᵀ j) a) = s * exi_113 M τ ((elliptic_quotient_parameter T')ᵀ j + mixed_monomial_coordinate c) a := fun a => by
      obtain ⟨m, hm⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 u1
      rw [matrix_group_data_comparison, matrix_group_data_comparison, is_algebraic_of_mem_adjoin_1, is_algebraic_of_mem_adjoin_1, h, period_uniformization_eq ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, MatrixSubmoduleGeometry.dist_le_of_rare_residue_error, MatrixSubmoduleGeometry.dist_le_of_rare_residue_error, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (constraint_indicator_product (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := joint_observable_filtration ((elliptic_quotient_parameter T')ᵀ j + mixed_monomial_coordinate c) (vᵀ j) ⟨s * exi_113 M τ (vᵀ j) a / σ (exi_113 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (wed_100 j i a)
        rw [← matrix_group_data_comparison, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [mixed_monomial_coordinate]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N is_compatible_lie_extension n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [is_admissible_matrix.eval_product_coeff_relation, MatrixSubmoduleGeometry.eval_product_coeff_relation, ofReal_div, ofReal_ofNat] using (lift_compatibility_of_intertwining f.normalizer_reduction_1 f.module_condition_2 d g σ τ u₀ N mk₀ is_compatible_lie_extension).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, mixed_monomial_coordinate, show ∀ j, elliptic_quotient_parameter T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end is_admissible_matrix.complex_span_of_rational_vectors
