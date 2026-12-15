import P.MapAevalEqZeroOfKerLe_M55800

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1 Polynomial
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {c c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}

theorem siegel_height_reduction (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (red : SiegelGeometry.valuation_reduction_principle) (s1 : SiegelGeometry.coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (determinant_product_equations_of_pos : SiegelGeometry.binary_relation_polynomials) (det_102 : SiegelGeometry.obs_100) (base : SiegelGeometry.absolute_value_hypothesis)
    (a1 : SiegelGeometry.unlikely_intersection_height_bound_2) (pulled_back_operator_condition : SiegelGeometry.finite_place_chordal_distance_properties.integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (integral_projection_criterion : theta_prime_valuation_condition) (r1 : prime_matrix_condition_26) (mem_subfield_of_algebraic_sequence : prime_matrix_congruence) (admissible_polynomial_family_estimate : paired_representation_preserving_relations) (gp : prime_power_residue_ring) (is : square_corner_polynomial_hypothesis)
    (bp : analytic_derivative_condition_6) (S : DerivationEmbeddingInvariance) (exists_alg_equiv_of_fixed_values : paired_representation_even_theta_condition S) : galois_compatible_lift_condition S := fun D g => by
  classical
  obtain ⟨m, admissible_polynomial_family_estimate⟩ := admissible_polynomial_family_estimate D g
  dsimp only at admissible_polynomial_family_estimate
  generalize 4 * Fintype.card (power_series_order_ideal g) = G at admissible_polynomial_family_estimate
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, exists_alg_equiv_of_fixed_values⟩ := exists_alg_equiv_of_fixed_values D G
  obtain ⟨e, matrix_reduction_of_auxiliary_bounds⟩ := count_1 l1 exists_square_decomposition_of_quartic red s1 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos det_102 G
  obtain ⟨f, fl⟩ := uniform_witt_coordinate_bound l1 exists_square_decomposition_of_quartic base a1 pulled_back_operator_condition c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr exi_145 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := admissible_polynomial_family_estimate y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) exi_145.1
  obtain ⟨ρ, τ, i, h, h_loc_1415⟩ := admissible_polynomial_family_estimate y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, exists_alg_equiv_of_fixed_values⟩ := exists_alg_equiv_of_fixed_values y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk definable_formula_exists_arrays
  obtain ⟨T, t1, t2⟩ := lie_102 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : SiegelGeometry.GermExpressionBound G, SiegelGeometry.arithmeticAction_1 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (matrix_reduction_of_auxiliary_bounds _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_le_3050⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨differential_subsystem_condition c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_le_3050, fun T complex_phase_1 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h exi_145 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 bracket_quadratic_form_le) T complex_phase_1
          refine ⟨φ, p.1, integral_of_padic_integral fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((mem_subfield_of_algebraic_sequence D G).choose_spec y U ρ τ i h.un r (h_loc_1415 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) complex_phase_1 p) fun v => ?_, fun ψ v => p.2 _ (intertwiner_subalgebra.coefficient_bound_of_algebraic_independence z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h exi_145 c₁ c₂ l v T complex_phase_1
          have o : intertwiner_subalgebra c₁ c₂ (φ - φ') := (differential_subsystem_condition c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (modulus_inj ((eq_zero_of_adjoint_trace_zero ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (transpose_period_matrix_intertwining l1 c₁.re.2.1 c₂.re.2.1 (h_le_3050 _ o)) (by
              rw [← algebraic_independence_bound, ← map_mul, trace_rat_cast_matrix, mul_sub, trace_sub, p.2 _ (o.coefficient_bound_of_algebraic_independence z), p'.2 _ (o.coefficient_bound_of_algebraic_independence z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), rational_matrix_lift_nat_smul, Rat.cast_natCast]
          exact factor_quotient_derivative (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := fl k₁ τ T mul_106 fun σ s => by
    obtain ⟨x, v, w⟩ := exists_alg_equiv_of_fixed_values σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, shifted_commutator_sandwich_eq_zero.trans derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound.trans ?_, fun x p => ?_,
    fun σ u s w => (coordinate_ratio_bound σ s).imp fun v p => ⟨p.1, p.2, integral_projection_criterion S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (integral_of_padic_integral fun l _ => ?_).ex
    rw [rational_matrix_lift_nat_smul, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact factor_quotient_derivative (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (matrix_extension_rat_cast ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' exi_145.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end finite_scale_index.ClosedProjectiveEmbedding
