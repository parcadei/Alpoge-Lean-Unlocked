import P.AevalPderivPolynomialAeval_M54659
import P.FilteredPrimePowerOfRatios_M78078
import P.ExistsLinearIndependentExtension_M36754
import P.NormSqMulPowLeSumOfSquares_M35809
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open differentiable_function_integral_estimate.H (rational_coefficient_bound)
theorem exists_bounded_relation_witnesses (h4 : 4 ∣ M) (h : 0 < M) (a b c d : FiniteRelationWitnesses g M) (e : ∀ i, 2 ∣ (relation_idempotent_presentation a + relation_idempotent_presentation b + relation_idempotent_presentation d) i + relation_idempotent_presentation c i) :
    ∃ (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : (power_series_order_ideal g → Fin 2) → Fin 4 → FiniteRelationWitnesses g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ exi_130 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (exists_uniform_fixed_space_bounds M τ (p η 0) z / A * (exists_uniform_fixed_space_bounds M τ (p η 1) z / A)) *
        (exists_uniform_fixed_space_bounds M τ (p η 2) w / B * (exists_uniform_fixed_space_bounds M τ (p η 3) w / B)) =
      2 ^ g * (exists_uniform_fixed_space_bounds M τ a (z + w) * exists_uniform_fixed_space_bounds M τ b (z - w) * number_field_evaluation_estimate M τ c * number_field_evaluation_estimate M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := exists_quartic_theta_relation h4 h a b c d e
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [ex_pow]; exact (congrArg ex (by push_cast; field_simp)).trans (quadratic_exp_invariant_int_shift 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem rational_coeff_bound_monomial {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : rational_coefficient_bound (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((rational_coefficient_bound.exists_complex_lattice_realization a).pow n).mul ((rational_coefficient_bound.exists_complex_lattice_realization b).mul (rational_coefficient_bound.exists_complex_lattice_realization c))).mono (by omega)
theorem linear_fraction_coefficient_bound {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, rational_coefficient_bound a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : rational_coefficient_bound (a + 2 + Fintype.card H) (polynomial_expression_bound_map_of_monomials w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, rational_coefficient_bound 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [rational_coefficient_bound.exists_complex_lattice_realization _, rational_coefficient_bound.exists_bounded_local_ideal_expansion]
  rational_coefficient_bound.pol_100 fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem exists_bounded_relation_data (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (FiniteRelationWitnesses g M) ≤ N)
    (hH : Fintype.card (power_series_order_ideal g → Fin 2) ≤ N) (Z : Set (FiniteRelationWitnesses g M)) (c₀ c₁ : FiniteRelationWitnesses g M) :
    ∃ 𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ, (∀ a b, rational_coefficient_bound (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0 → ∀ c, theta_relation_value M τ c₁ z v c =
        ∑ b, aeval (relation_coefficients M τ c₀ y fun e => exists_uniform_fixed_space_bounds M τ e z / exists_uniform_fixed_space_bounds M τ c₁ z) (𝒟 c b) * theta_relation_value M τ c₀ 0 v b := by
  by_cases! int_109 : ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => rational_coefficient_bound.exists_bounded_local_ideal_expansion, fun τ a b => (int_109 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := int_109
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using fun c => exists_multiple_of_eigenvalue_mem h4 h h₀ (relation_idempotent_presentation c + relation_idempotent_presentation c₁ + relation_idempotent_presentation c₀)
  choose n p recursive_bound_iff_norm_le H using fun c => exists_bounded_relation_witnesses h4 h c c₁ (q c) c₀ (definable_formula_exists_arrays c)
  obtain ⟨n', p', h_arg_14681, H'⟩ := exists_bounded_relation_witnesses h4 h c₁ c₁ c₀ c₀ (exists_bounded_integral_realization _ _)
  let L : _ → _ → FiniteRelationWitnesses g M → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : _ → Fin 4 → FiniteRelationWitnesses g M) =>
    polynomial_expression_bound_map_of_monomials (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((rational_coefficient_bound.mat_110 g).mul (((rational_coefficient_bound.exists_complex_lattice_realization _).mul (linear_fraction_coefficient_bound (fun η => rational_coeff_bound_monomial ((recursive_bound_iff_norm_le c η).trans hM) _ _ _) _ _ _ b)).fg_adjoin_and_is_transcendence_basis
      ((rational_coefficient_bound.exists_complex_lattice_realization _).mul (linear_fraction_coefficient_bound (fun η => rational_coeff_bound_monomial ((h_arg_14681 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
    fun τ hτ e z0 z v y map_zeta_ratio_inv_action c => ?_⟩
  rw [← e] at z0
  replace z0 : number_field_evaluation_estimate M τ c₀ ≠ 0 := z0
  have determinant_product_equations_of_fintype : number_field_evaluation_estimate M τ (q c) ≠ 0 := fun x => bracket_quadratic_form_le c (e.le x)
  have unit_equation_ratio_height_le := (evaluation_at_zero τ c₀).trans_ne z0
  have := product_expansion_of_local_factors (κ := tangent_minor_cross_identity M c₀ τ (q c)) (κ' := 1) (has_deriv_at_theta_ratio_zero hτ v map_zeta_ratio_inv_action c) (has_deriv_at_weighted_sum _ (p c · 2) (p c · 3) (has_deriv_at_theta_ratio_zero hτ v unit_equation_ratio_height_le))
    (has_deriv_at_weighted_sum _ (p' · 2) (p' · 3) (has_deriv_at_theta_ratio_zero hτ v unit_equation_ratio_height_le)) (by
      filter_upwards [eventually_ne_of_injective_fderiv hτ v map_zeta_ratio_inv_action, eventually_ne_of_injective_fderiv hτ v unit_equation_ratio_height_le] with s a b
      rw [H c τ hτ z _ (exists_uniform_fixed_space_bounds M τ c₁ z), H' τ hτ z _ (exists_uniform_fixed_space_bounds M τ c₁ z), zero_add, tangent_minor_cross_identity]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, evaluation_at_zero] at this
  simp only [L, map_mul, map_sub, map_fraction_generators, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((tangent_minor_cross_identity M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show tangent_minor_cross_identity M c₀ τ (q c) ≠ 0 from div_ne_zero determinant_product_equations_of_fintype z0)]
  erw [add_sub_cancel_right]
  field_simp
theorem exists_relation_polynomial (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (FiniteRelationWitnesses g M) ≤ N)
    (hH : Fintype.card (power_series_order_ideal g → Fin 2) ≤ N) (Z : Set (FiniteRelationWitnesses g M)) (c₀ c₁ : FiniteRelationWitnesses g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ, rational_coefficient_bound (80 * N) W ∧ ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => exists_uniform_fixed_space_bounds M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => exists_uniform_fixed_space_bounds M τ c₀ (0 + s • v)) 0 =
        aeval (relation_coefficients M τ c₀ (theta_relation_value M τ c₀ 0 v) fun e => exists_uniform_fixed_space_bounds M τ e z / exists_uniform_fixed_space_bounds M τ c₁ z) W := by
  obtain ⟨𝒟, hecke_transform, hD⟩ := exists_bounded_relation_data h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, recursive_bound_iff_norm_le, H⟩ := exists_bounded_relation_witnesses h4 h c₁ c₁ c₀ c₀ (exists_bounded_integral_realization _ _)
  let D : Option (Fin 4 × FiniteRelationWitnesses g M) → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × FiniteRelationWitnesses g M) → Option (Fin 4 × FiniteRelationWitnesses g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × FiniteRelationWitnesses g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, rational_coefficient_bound (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact rational_coefficient_bound.exists_bounded_local_ideal_expansion
    fin_cases i
    iterate 3 exact rational_coefficient_bound.exists_bounded_local_ideal_expansion
    exact (rational_coefficient_bound.pol_100 fun b _ => (hecke_transform c b).mul (rational_coefficient_bound.exists_complex_lattice_realization _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, rational_coefficient_bound (12 * N) (δ (F η)) := fun η => (((rational_coefficient_bound.exists_complex_lattice_realization _).mul (rational_coefficient_bound.exists_complex_lattice_realization _)).aev_100 s1).mono (by omega)
  have mul_vec_eq_zero_of_det_ne_zero : ∀ G, (∀ η, rational_coefficient_bound (35 * N) (G η)) → rational_coefficient_bound (38 * N) (S G) := fun G x =>
    (rational_coefficient_bound.pol_100 fun η _ => (rational_coeff_bound_monomial ((recursive_bound_iff_norm_le η).trans hM) _ _ _).mul ((x η).exists_polynomial_lift_with_support ρ)).mono (by rw [Finset.card_univ]; omega)
  have determinant_product_equations_of_pos := mul_vec_eq_zero_of_det_ne_zero _ fun η => (s2 η).mono (by omega)
  have det_102 : rational_coefficient_bound 2 (2 : MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ) := by simpa using rational_coefficient_bound.int (n := 2) le_rfl
  have dominates_ackermann_of_graded_generators := rational_coefficient_bound.mat_110 (σ := Option (Fin 4 × FiniteRelationWitnesses g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at dominates_ackermann_of_graded_generators
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (dominates_ackermann_of_graded_generators.mul ((((mul_vec_eq_zero_of_det_ne_zero _ fun η => ((s2 η).aev_100 s1).mono (by omega)).mul (det_102.pow g)).mono (by omega)).fg_adjoin_and_is_transcendence_basis (determinant_product_equations_of_pos.mul determinant_product_equations_of_pos))).mono
      (by omega),
    fun τ hτ e z0 z v map_zeta_ratio_inv_action => ?_⟩
  have determinant_product_equations_of_fintype : number_field_evaluation_estimate M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have unit_equation_ratio_height_le := (evaluation_at_zero τ c₀).trans_ne determinant_product_equations_of_fintype
  let ξ : ℂ → _ := fun s => relation_coefficients M τ c₀ (theta_relation_value M τ c₀ 0 v) fun e => exists_uniform_fixed_space_bounds M τ e (0 + s • v) / exists_uniform_fixed_space_bounds M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (exists_uniform_fixed_space_bounds M τ (p η 0) z / exists_uniform_fixed_space_bounds M τ c₁ z * (exists_uniform_fixed_space_bounds M τ (p η 1) z / exists_uniform_fixed_space_bounds M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (eventually_ne_of_injective_fderiv hτ v unit_equation_ratio_height_le).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (exists_derivation_of_relations D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (has_deriv_at_theta_ratio hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (theta_relation_value M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * number_field_evaluation_estimate M τ c₀ ^ 2 / exists_uniform_fixed_space_bounds M τ c₁ z ^ 2 * (exists_uniform_fixed_space_bounds M τ c₁ (z + s • v) * exists_uniform_fixed_space_bounds M τ c₁ (z + -s • v)) /
      exists_uniform_fixed_space_bounds M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (exists_uniform_fixed_space_bounds M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := derivation_basis_independence_criterion (differentiable_automorphic_norm_along_line hτ _ z v) (differentiable_automorphic_norm_along_line hτ _ 0 v) (eventually_ne_of_injective_fderiv hτ v map_zeta_ratio_inv_action).self_of_nhds (eventually_ne_of_injective_fderiv hτ v unit_equation_ratio_height_le).self_of_nhds
    (by simp [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, evaluation_at_zero]; field_simp
  have r : ∀ G, aeval (relation_coefficients M τ c₀ (theta_relation_value M τ c₀ 0 v) fun e => exists_uniform_fixed_space_bounds M τ e z / exists_uniform_fixed_space_bounds M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, evaluation_at_zero]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp
end is_admissible_matrix.CompatibleRealComplexCoordinates
end
section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition
open Real (posLog)
variable {g M : ℕ}
theorem root_of_unity_evaluation_estimate (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ exi_130 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : FiniteRelationWitnesses g M) z
    (u x : FiniteRelationWitnesses g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → number_field_evaluation_estimate M τ c₀ ≠ 0 → exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = tangent_minor_cross_identity M c₀ τ c ∧ φ (x c) = exists_uniform_fixed_space_bounds M τ c z / exists_uniform_fixed_space_bounds M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (FiniteRelationWitnesses g M) (FiniteRelationWitnesses g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (power_series_order_ideal g → Fin 2))) ∧
      ∀ w b, theta_relation_value M τ c₀ 0 w b = ∑ c, φ (A b c) * theta_relation_value M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 map_zeta_ratio_inv_action hx h1 hA blm_100
  choose hu hx uniform_arithmetic_bounds bu bi using hx
  replace blm_100 : recursive_degree_bound_1 v E 1 2⁻¹ := blm_100.trans (pow_one E).ge
  replace bu : ∀ e, recursive_degree_bound_1 v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, recursive_degree_bound_1 v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace uniform_arithmetic_bounds : ∀ c, recursive_degree_bound_1 v E 0 (x c) := fun c => (uniform_arithmetic_bounds c).trans (pow_zero E).ge
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have exists_common_pullback_ring : ∀ n : ℕ, recursive_degree_bound_1 v E 0 (ζ ^ n) := fun n => by
    rw [recursive_degree_bound_1, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, ex_pow, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (quadratic_exp_invariant_int_shift 1)), map_one]),
      one_pow, pow_zero]
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using fun a b => exists_multiple_of_eigenvalue_mem h4 h hτ (relation_idempotent_presentation a + relation_idempotent_presentation b + relation_idempotent_presentation c₀)
  choose n p H using fun a b => exists_quartic_theta_relation h4 h a b (q a b) c₀ (definable_formula_exists_arrays a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (exists_uniform_fixed_space_bounds M τ c₁ t) (exists_uniform_fixed_space_bounds M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : FiniteRelationWitnesses g M → k, ∀ a, φ (y a) = 2 ^ g * exists_uniform_fixed_space_bounds M τ a (z + z) * number_field_evaluation_estimate M τ c₀ ^ 3 / exists_uniform_fixed_space_bounds M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := bracket_quadratic_form_le a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, evaluation_at_zero, tangent_minor_cross_identity]
        field_simp⟩
  obtain ⟨n', p', D⟩ := exists_uniform_relation_witnesses (.trans ⟨2, rfl⟩ h4) h (a := relation_idempotent_presentation c₁) (b := relation_idempotent_presentation c₁) (c := relation_idempotent_presentation c₁) (d := -relation_idempotent_presentation c₁) (s := relation_idempotent_presentation c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [combined_coordinate_neg_neg, add_neg_cancel, neg_zero, evaluation_at_zero, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero map_zeta_ratio_inv_action map_zeta_ratio_inv_action) map_zeta_ratio_inv_action) map_zeta_ratio_inv_action)),
      map_sum, eq_comm, div_eq_iff (by simpa using map_zeta_ratio_inv_action), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, tangent_minor_cross_identity, inv_pow, pow_add]
    field_simp)
  have : Nonempty (FiniteRelationWitnesses g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have frame_residual : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : recursive_degree_bound_1 v E (1 * (g + g) + 3 + Fintype.card (power_series_order_ideal g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact recursive_degree_bound_1.pol_100 h1 hA (fun η => (((((blm_100.pow _).mul (exists_common_pullback_ring _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → k := fun b =>
    polynomial_expression_bound_map_of_monomials (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, recursive_degree_bound_1 v E (1 + Fintype.card (power_series_order_ideal g → Fin 2)) (L b c) := fun b => recursive_degree_bound_1.polynomial_expression_bound_map_of_monomials h1 hA (fun η => (exists_common_pullback_ring _).mul ((uniform_arithmetic_bounds _).mul (uniform_arithmetic_bounds _))) uniform_arithmetic_bounds _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    recursive_degree_bound_1.mono h1 (bi'.mul (recursive_degree_bound_1.add h1 hA (recursive_degree_bound_1.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).exi_106))
      (by omega), fun w b => ?_⟩
  have unit_equation_ratio_height_le := (evaluation_at_zero τ c₀).trans_ne z0
  have := product_expansion_of_local_factors (κ := tangent_minor_cross_identity M c₀ τ (q a b)) (κ' := tangent_minor_cross_identity M c₀ τ (q a c₀)) (has_deriv_at_theta_ratio_zero hτ w unit_equation_ratio_height_le b)
    (has_deriv_at_weighted_sum _ (p a b · 0) (p a b · 1) (has_deriv_at_theta_ratio_zero hτ w map_zeta_ratio_inv_action)) (has_deriv_at_weighted_sum _ (p a c₀ · 0) (p a c₀ · 1) (has_deriv_at_theta_ratio_zero hτ w map_zeta_ratio_inv_action)) (by
      filter_upwards [eventually_ne_of_injective_fderiv hτ w map_zeta_ratio_inv_action, eventually_ne_of_injective_fderiv hτ w unit_equation_ratio_height_le] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, tangent_minor_cross_identity, tangent_minor_cross_identity]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, evaluation_at_zero, tangent_minor_cross_identity] at this
  have mixed_anticommutator_eq_scaled_delta := (map_ne_zero φ).2 frame_residual
  have e : 2 ^ g * (exists_uniform_fixed_space_bounds M τ a (z + z) * number_field_evaluation_estimate M τ c₀ * number_field_evaluation_estimate M τ (q a c₀) * number_field_evaluation_estimate M τ c₀) / (exists_uniform_fixed_space_bounds M τ c₁ z ^ 2 * exists_uniform_fixed_space_bounds M τ c₁ z ^ 2) =
      φ (y a) * (number_field_evaluation_estimate M τ (q a c₀) / number_field_evaluation_estimate M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, map_fraction_generators, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, tangent_minor_cross_identity]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (bracket_quadratic_form_le a c₀) z0)).2 this]
  have := bracket_quadratic_form_le a b
  have := bracket_quadratic_form_le a c₀
  field_simp
  ring
end is_admissible_matrix.CompatibleRealComplexCoordinates
end
section
namespace is_admissible_matrix.PolynomialIndependence_7
open Matrix Module Submodule
theorem exists_bounded_specializations : differentiable_function_integral_estimate.H.projective_box_power_comparison := by
  intro F _ k₀ ρ a α β _ _ Ω l h_mem_2487 szp_100 hρ log_height_rat_cast_le_1
  classical
  have h_le_6804 : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [h_mem_2487] at h
    exact h.symm
  have h_loc_19251 : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [szp_100] at h
    exact h.symm
  have h_loc_21011 : a ≤ ρ := by
    rw [← h_mem_2487]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, h_arg_9695⟩ := exists_linear_independent_extension (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, h_le_6804]
      omega)
  have h_mem_497 : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := h_arg_9695 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, h_le_6804]
      omega
  obtain ⟨I₂, hI₂, h_arg_2728, h_arg_3998⟩ := exists_linear_independent_extension (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [h_mem_497]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [h_loc_19251] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := h_arg_9695 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, h_arg_2728, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := h_arg_3998 (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, h_arg_5284⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have height_bihomogeneous_le : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [h_arg_5284]
    rfl
  have dif_105 : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [height_bihomogeneous_le, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr dif_105
  rcases Nat.lt_or_ge a ρ with hlt | has_independent_restrictions
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have h_le_69 : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at h_le_69
      have h := congrFun h_le_69 a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [h_mem_497]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [height_bihomogeneous_le, hI, hcc, h_arg_2728]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [h_le_69]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, vec_mul_inv_eq_det_update_row_div M dif_105]
      have height_linear_forms_le : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, height_bihomogeneous_le]
      rw [height_linear_forms_le, h_arg_5284]
      apply log_height_rat_cast_le_1
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases h_loc_6593 : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [h_loc_6593] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [height_bihomogeneous_le, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [vec_mul_inv_eq_det_update_row_div M dif_105]
      have height_linear_forms_le : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, height_bihomogeneous_le]
      rw [height_linear_forms_le, h_arg_5284]
      apply log_height_rat_cast_le_1
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end is_admissible_matrix.PolynomialIndependence_7
end
namespace differentiable_function_integral_estimate.H
open SiegelGeometry is_admissible_matrix is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.CompatibleRealComplexCoordinates
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
theorem large_degree_power_bounds {g M R : ℕ} (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ exists_ring_maps_with_nilpotent_images 3 R ∧ g ≤ exists_ring_maps_with_nilpotent_images 3 R ∧ 8 * M ^ 2 ≤ exists_ring_maps_with_nilpotent_images 3 R ∧
    Fintype.card (FiniteRelationWitnesses g M) ≤ exists_ring_maps_with_nilpotent_images 3 R ∧ Fintype.card (power_series_order_ideal g → Fin 2) ≤ exists_ring_maps_with_nilpotent_images 3 R ∧ 80 * exists_ring_maps_with_nilpotent_images 3 R ≤ exists_ring_maps_with_nilpotent_images 5 R :=
  have a : 80 ≤ exists_ring_maps_with_nilpotent_images 3 R := le_trans (by norm_num) (hR.exists_ring_maps_with_nilpotent_images 3)
  have i : Le 1 R (Fintype.card (power_series_order_ideal g)) := (Le.measure_singleton_eq_zero hg).le_card_fin.le_card_sum (Le.measure_singleton_eq_zero hg).le_card_fin
  ⟨a, hg.trans (PolynomialMatrix_4.term_le_fibre_bound 3 R), (Le.mul Le.exists_exponential_counting_parameters ((Le.measure_singleton_eq_zero hM).pow Le.exists_exponential_counting_parameters) : Le 3 R _) hR, i.le_card_fun (Le.measure_singleton_eq_zero hM).le_card_fin hR,
    i.le_card_fun (Le.le_card_fin Le.exists_exponential_counting_parameters) hR, (Nat.mul_le_mul_right _ a).trans ((PolynomialMatrix_4.reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images 3)).trans (PolynomialMatrix_4.refinement_mono_left (a := 4) (by norm_num) R))⟩
theorem number_field_height_bound_6 : bounded_data_for_prescribed_zero_set := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := large_degree_power_bounds hR hg hM
  choose D s a using exists_bounded_relation_data h4 h (le_trans (by norm_num) a1) a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack Z c₀
  choose W t b using exists_relation_polynomial h4 h (le_trans (by norm_num) a1) a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono iterate_ack_le_higher_ack, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold has_bounded_valuation_representation.GradedVanishingFiltration deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum
  rw [filtered_prime_power_of_ratios]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem root_of_unity_evaluation_estimate : number_field_product_bound := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := large_degree_power_bounds hR hg hM
  unfold deriv_div_sub_of_eigenvectors
  rw [filtered_prime_power_of_ratios]
  exact fun p q U h2 y => (CompatibleRealComplexCoordinates.root_of_unity_evaluation_estimate h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end differentiable_function_integral_estimate.H
