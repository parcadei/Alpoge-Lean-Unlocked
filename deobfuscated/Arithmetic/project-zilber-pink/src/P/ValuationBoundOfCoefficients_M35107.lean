import P.ExistsBaseCoordinatesOfGaloisStableLin_M68745
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.IdealCondition_M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix Polynomial growth_subalgebra
open IntegralValuations_3 (NumberFieldApproximationData)
section
variable {n : ℕ} {Lt : IntegralLieBracket n} {F : Type} [Field F] [CharZero F]
variable {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : transform_compatible n F}
end
def fixed_matrix_coefficient_condition : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ x b j : transform_compatible e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.SiegelGeometryCoreHypotheses ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ rel_101 x → ∃ h : ℕ → transform_compatible e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.SiegelGeometryCoreHypotheses ⊤ e.μ b (h i) ∧ e.transform_relation (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.transform_relation (h i) (g * h i')
theorem valuation_bound_of_coefficients (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : fixed_matrix_coefficient_condition := fun s => by
  obtain ⟨c, c0, exists_factorial_unit_threshold_of_std⟩ := s.hH.1.standard_determinant_equations
  refine ⟨c, c0, fun p e eval_sum_smul_basis hc x b j x1 deformed_anticommutator blm_100 deriv_eq_sub_base_value def_100 tensor_valuation_bound filtration_height_data derivation_coordinate_eq_sum exists_bezout_on_zero_locus => ?_⟩
  subst eval_sum_smul_basis
  have σ := e.hH.1
  have exists_monic_division_degree_bound := (exists_bounded_degree_coefficients.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := exists_monic_division_degree_bound.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : transform_compatible e.s.N e.K, y.map e.σ = y → ∃ y₀ : transform_compatible e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : transform_compatible e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.exists_fixed_tripotent_of_idempotent (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := exists_factorial_unit_threshold_of_std c le_rfl _ (is_unit_nat_cast_of_inv_mem e.W.toSubring c.factorial_ne_zero ((e.valuation_le_pow_of_mem_pow _).2 u))
  obtain ⟨x, rfl⟩ := up x deformed_anticommutator
  obtain ⟨k₀, com_109, ν, z, z0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_conjugate_positive_weight_support (O := e.W.comap F.subtype) (exists_factorial_unit_threshold_of_std c le_rfl _ (is_unit_nat_cast_of_inv_mem
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.valuation_le_pow_of_mem_pow _).2 u))).2 (automorphism_of_map _ ((exists_of_even_theta_bounds σ _).product_automorphism_of_fixed_vectors x1)) (mt (rel_101.map _) exists_bezout_on_zero_locus)
  have shifted_commutator_sandwich_eq_zero : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := map_mem_growth_subalgebra two_ne_zero.isUnit _ (fun _ h => h) com_109
  have mul_106 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have bracket_quadratic_form_le : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      RingBifiltration e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (is_unit_of_mem_growth_group σ com_109), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have definable_formula_exists_arrays : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at shifted_commutator_sandwich_eq_zero mul_106 bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨i0, ist_101, ite_101⟩ := inv_mem_and_mul_inv σ shifted_commutator_sandwich_eq_zero
  have exists_uniform_adjoint_residual_bound : ∀ ν, k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic (-ν) e.ϖ * (e.H.exists_uniform_valuation_bound_of_is_algebraic ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, weight_neg_mul_weight, Matrix.one_mul, ite_101]
  have hσ : ∀ ν, (k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic ν e.ϖ).map e.σ = k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (is_unit_of_mem_growth_group σ shifted_commutator_sandwich_eq_zero) e.σ.toRingHom).trans (congrArg _ mul_106)) ((map_end_pow_apply e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (growth_subalgebra_mono_1 le_rfl le_top i0) (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _)), ?_⟩,
    ⟨_, root_pairing_integrality δ hϖ (mul_mem (mul_mem shifted_commutator_sandwich_eq_zero derivation_coordinate_eq_sum) i0) (bracket_quadratic_form_le i j deriv_eq_sub_base_value tensor_valuation_bound), ?_⟩, fun i' lt g g1 g2 lift_compatibility_of_intertwining ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := filtration_height_data
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := approximation_data_of_weight_conjugation (μ := e.μ) γ δ exists_monic_division_degree_bound (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem shifted_commutator_sandwich_eq_zero a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (bracket_quadratic_form_le i b blm_100 def_100)
    rw [hσ, inv_eq_right_inv (exists_uniform_adjoint_residual_bound _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← exists_uniform_adjoint_residual_bound ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [projection_eq_of_bracket_eq_zero g (automorphism_of_map _ ((exists_of_even_theta_bounds σ _).product_automorphism_of_fixed_vectors g1)) (cm lift_compatibility_of_intertwining)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.exists_uniform_valuation_bound_of_is_algebraic ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.exists_uniform_valuation_bound_of_is_algebraic (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (definable_formula_exists_arrays a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.exists_base_coordinates_of_galois_stable_line (Loc.S.mul (matrix_entry_mem_1 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.weight_lt_of_boundary_bound.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.exists_uniform_valuation_bound_of_is_algebraic ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), exists_uniform_adjoint_residual_bound, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← exists_uniform_adjoint_residual_bound ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]
end finite_scale_index.RankedValueSpace
