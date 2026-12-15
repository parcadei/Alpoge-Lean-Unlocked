import P.DistLeOfRareResidueError_M15767
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def polynomial_expression_bound_map_of_monomials (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem map_fraction_generators {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (polynomial_expression_bound_map_of_monomials w i j y b) = polynomial_expression_bound_map_of_monomials (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [polynomial_expression_bound_map_of_monomials, apply_ite f]
theorem has_deriv_at_weighted_sum [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, polynomial_expression_bound_map_of_monomials w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [polynomial_expression_bound_map_of_monomials, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem product_expansion_of_local_factors {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem exists_derivation_of_relations {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem derivation_basis_independence_criterion {f b Q has_maximal_galois_displacement : ℂ → ℂ} {κ weighted_value_condition : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (pair_eq_code_of_equality : f 0 ≠ 0) (exi_122 : b 0 ≠ 0)
    (h_ne_zero_319 : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (has_maximal_galois_displacement s) s) (h2 : HasDerivAt has_maximal_galois_displacement weighted_value_condition 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (weighted_value_condition * Q 0 - has_maximal_galois_displacement 0 * has_maximal_galois_displacement 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf pair_eq_code_of_equality).fun_sub ((L hf pair_eq_code_of_equality).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb exi_122).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, pair_eq_code_of_equality, exi_122, h_ne_zero_319])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne pair_eq_code_of_equality, hb.continuous.continuousAt.eventually_ne exi_122,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using pair_eq_code_of_equality)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev exists_uniform_fixed_space_bounds (M : ℕ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : (Fin g → ℂ) → ℂ := combined_coordinate_index M τ (relation_idempotent_presentation c)
def theta_relation_value (M : ℕ) (τ : WittCoordinateLift g) (c₁ : FiniteRelationWitnesses g M) (z v : Fin g → ℂ) (c : FiniteRelationWitnesses g M) : ℂ :=
  deriv (fun s : ℂ => exists_uniform_fixed_space_bounds M τ c (z + s • v) / exists_uniform_fixed_space_bounds M τ c₁ (z + s • v)) 0
def relation_coefficients (M : ℕ) (τ : WittCoordinateLift g) (c₀ : FiniteRelationWitnesses g M) (p q : FiniteRelationWitnesses g M → ℂ) : Option (Fin 4 × FiniteRelationWitnesses g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![tangent_minor_cross_identity M c₀ τ, fun c => (tangent_minor_cross_identity M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {c₁ : FiniteRelationWitnesses g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem has_deriv_at_theta_ratio {s : ℂ} (h0 : exists_uniform_fixed_space_bounds M τ c₁ (z + s • v) ≠ 0) (e : FiniteRelationWitnesses g M) :
    HasDerivAt (fun s : ℂ => exists_uniform_fixed_space_bounds M τ e (z + s • v) / exists_uniform_fixed_space_bounds M τ c₁ (z + s • v)) (theta_relation_value M τ c₁ (z + s • v) v e) s := by
  refine ((differentiable_automorphic_norm_along_line h _ z v s).fun_div (differentiable_automorphic_norm_along_line h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [theta_relation_value, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => exists_uniform_fixed_space_bounds M τ e (z + s • v) / exists_uniform_fixed_space_bounds M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem has_deriv_at_theta_ratio_zero (h0 : exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0) (e : FiniteRelationWitnesses g M) :
    HasDerivAt (fun s : ℂ => exists_uniform_fixed_space_bounds M τ e (z + s • v) / exists_uniform_fixed_space_bounds M τ c₁ (z + s • v)) (theta_relation_value M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using has_deriv_at_theta_ratio h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem eventually_ne_of_injective_fderiv (h0 : exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), exists_uniform_fixed_space_bounds M τ c₁ (z + s • v) ≠ 0 :=
  (differentiable_automorphic_norm_along_line h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem uniform_bounds_of_local_estimates (h2 : 2 ∣ M) (h : 0 < M) (a b c d : FiniteRelationWitnesses g M) (e : ∀ i, 2 ∣ (relation_idempotent_presentation a + relation_idempotent_presentation b + relation_idempotent_presentation d) i + relation_idempotent_presentation c i) :
    ∃ (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : (power_series_order_ideal g → Fin 2) → Fin 4 → FiniteRelationWitnesses g M), ∀ τ ∈ exi_130 g, ∀ z w,
      2 ^ g * (exists_uniform_fixed_space_bounds M τ a (z + w) * exists_uniform_fixed_space_bounds M τ b (z - w) * number_field_evaluation_estimate M τ c * number_field_evaluation_estimate M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (exists_uniform_fixed_space_bounds M τ (p η 0) z * exists_uniform_fixed_space_bounds M τ (p η 1) z * exists_uniform_fixed_space_bounds M τ (p η 2) w * exists_uniform_fixed_space_bounds M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := exists_uniform_relation_witnesses h2 h (a := relation_idempotent_presentation a) (b := relation_idempotent_presentation b) (c := relation_idempotent_presentation c) (d := relation_idempotent_presentation d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [evaluation_at_zero, evaluation_at_zero, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem exists_quartic_theta_relation (h4 : 4 ∣ M) (h : 0 < M) (a b c d : FiniteRelationWitnesses g M) (e : ∀ i, 2 ∣ (relation_idempotent_presentation a + relation_idempotent_presentation b + relation_idempotent_presentation d) i + relation_idempotent_presentation c i) :
    ∃ (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : (power_series_order_ideal g → Fin 2) → Fin 4 → FiniteRelationWitnesses g M), ∀ τ ∈ exi_130 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (exists_uniform_fixed_space_bounds M τ (p η 0) z / A * (exists_uniform_fixed_space_bounds M τ (p η 1) z / A)) *
        (exists_uniform_fixed_space_bounds M τ (p η 2) w / B * (exists_uniform_fixed_space_bounds M τ (p η 3) w / B)) =
      2 ^ g * (exists_uniform_fixed_space_bounds M τ a (z + w) * exists_uniform_fixed_space_bounds M τ b (z - w) * number_field_evaluation_estimate M τ c * number_field_evaluation_estimate M τ d) / (A ^ 2 * B ^ 2) :=
  (uniform_bounds_of_local_estimates (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem exists_bounded_integral_realization (a b : FiniteRelationWitnesses g M) (i : power_series_order_ideal g) : 2 ∣ (relation_idempotent_presentation a + relation_idempotent_presentation a + relation_idempotent_presentation b) i + relation_idempotent_presentation b i := by simp only [Pi.add_apply]; omega

theorem exists_theta_relation_polynomials (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (FiniteRelationWitnesses g M)) (c₀ c₁ : FiniteRelationWitnesses g M) :
    ∃ 𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ, ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0 → ∀ c, theta_relation_value M τ c₁ z v c =
        ∑ b, aeval (relation_coefficients M τ c₀ y fun e => exists_uniform_fixed_space_bounds M τ e z / exists_uniform_fixed_space_bounds M τ c₁ z) (𝒟 c b) * theta_relation_value M τ c₀ 0 v b := by
  by_cases! int_109 : ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (int_109 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := int_109
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using fun c => exists_multiple_of_eigenvalue_mem h4 h h₀ (relation_idempotent_presentation c + relation_idempotent_presentation c₁ + relation_idempotent_presentation c₀)
  choose n p H using fun c => exists_quartic_theta_relation h4 h c c₁ (q c) c₀ (definable_formula_exists_arrays c)
  obtain ⟨n', p', H'⟩ := exists_quartic_theta_relation h4 h c₁ c₁ c₀ c₀ (exists_bounded_integral_realization _ _)
  let L : _ → _ → FiniteRelationWitnesses g M → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : _ → Fin 4 → FiniteRelationWitnesses g M) =>
    polynomial_expression_bound_map_of_monomials (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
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

theorem exists_alg_closed_constants_and_chain_rule (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (FiniteRelationWitnesses g M)) (c₀ c₁ : FiniteRelationWitnesses g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ, ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, exists_uniform_fixed_space_bounds M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => exists_uniform_fixed_space_bounds M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => exists_uniform_fixed_space_bounds M τ c₀ (0 + s • v)) 0 =
        aeval (relation_coefficients M τ c₀ (theta_relation_value M τ c₀ 0 v) fun e => exists_uniform_fixed_space_bounds M τ e z / exists_uniform_fixed_space_bounds M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := exists_theta_relation_polynomials h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := exists_quartic_theta_relation h4 h c₁ c₁ c₀ c₀ (exists_bounded_integral_realization _ _)
  let D : Option (Fin 4 × FiniteRelationWitnesses g M) → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × FiniteRelationWitnesses g M) → Option (Fin 4 × FiniteRelationWitnesses g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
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
