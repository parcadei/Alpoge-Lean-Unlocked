import P.ValuationSubringNeTop_M25093
import P.AdditionFormulaDerivatives_M18963
import P.IsUnitOfSpecializedBlockMatrix_M88099
import P.MatrixPowProdAddSingle_M73863
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}

theorem exists_representative_mod_four (hM : 0 < M) (h4 : 4 ∣ M) (b : IntegralLieBracketBasis g) : ∃ (c : FiniteRelationWitnesses g M) (b₀ k : IntegralLieBracketBasis g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem theta_shift_by_four {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis g → F} (S : DerivationEmbeddingInvariance (2 * l) ζ u) (b k : IntegralLieBracketBasis g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.eve_101 (l • b) k]; congr 1; module⟩
theorem theta_coefficient_scaled_lift (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : FiniteRelationWitnesses g M} {b : IntegralLieBracketBasis g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : WittCoordinateLift g) : theta_coefficient_1 (2 * l) τ ((l : ℤ) • b) = number_field_evaluation_estimate M τ c := by
  rw [theta_coefficient_1, number_field_evaluation_estimate]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem doubled_coordinates_eq_tangent_minor (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : FiniteRelationWitnesses g M} {b : IntegralLieBracketBasis g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) : bounded_doubled_coordinates l c₀ τ ((l : ℤ) • b) = tangent_minor_cross_identity M c₀ τ c := by rw [bounded_doubled_coordinates, theta_coefficient_scaled_lift hM hl h, tangent_minor_cross_identity]
theorem theta_coefficient_vanishes_on_lifts (H : valuative_matrix_condition_2) {l : ℕ} (hl : 0 < l) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    DerivationEmbeddingInvariance (2 * (l : ℤ)) (not_mem_of_residue_relations (2 * l)) (theta_coefficient_1 (2 * l) τ) ∧ vanishes_on_lifts (2 * (l : ℤ)) (theta_coefficient_1 (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem doubled_coordinates_vanish (H : valuative_matrix_condition_2) {l : ℕ} (hl : 0 < l) (c₀ : FiniteRelationWitnesses g M) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    DerivationEmbeddingInvariance (2 * (l : ℤ)) (not_mem_of_residue_relations (2 * l)) (bounded_doubled_coordinates l c₀ τ) := by
  have : bounded_doubled_coordinates l c₀ τ = fun a => (number_field_evaluation_estimate M τ c₀)⁻¹ * theta_coefficient_1 (2 * l) τ a := by ext a; rw [bounded_doubled_coordinates, div_eq_inv_mul]
  rw [this]; exact ArithmeticMatrixTheory.rational_witness_smul (theta_coefficient_vanishes_on_lifts H hl hτ).1 _
theorem quarter_characteristic_relation {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : IntegralLieBracketBasis g → F}
    (S : DerivationEmbeddingInvariance (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : IntegralLieBracketBasis g) (c : FiniteRelationWitnesses g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => scalar_extension_condition_1.mem_ic_iff_valuation_subrings.2 fun O _ => (O.valuation_le_one_iff _).1 (ArithmeticMatrixTheory.valuation_theta_factor_eq_one _ S h0 k).le,
    fun a => scalar_extension_condition_1.mem_ic_iff_valuation_subrings.2 fun O hO => (O.valuation_le_one_iff _).1 (ArithmeticMatrixTheory.gaussian_pairing_error_estimate _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := exists_representative_mod_four hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := theta_shift_by_four S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, ArithmeticMatrixTheory.valuation_theta_factor_eq_one _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (scalar_extension_condition_1.mem_ic_iff_valuation_subrings.1 (h b c hc) O hO)

theorem integral_iff_mem_divisor_section_space {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ divisor_section_space_1 T := by
  rw [scalar_extension_condition_1.is_integral_adjoin_iff_monic_eval_eq_zero, scalar_extension_condition_1.mem_iff_forall_valuation_subrings]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem map_mem_divisor_section {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : divisor_section_space_1 T →+* ℂ) {a : L} (h : a ∈ divisor_section_space_1 T) :
    val φ a ∈ divisor_section_space_1 fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := integral_iff_mem_divisor_section_space.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (divisor_section_space_1 T) fun x =>
    integral_iff_mem_divisor_section_space.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (divisor_section_space_1 T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((scalar_extension_condition_1.val_of_cross_mul φ (scalar_extension_condition_1.coordinate_mem_generated T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine integral_iff_mem_divisor_section_space.1 ⟨P, hP, ?_⟩
  rw [h2, scalar_extension_condition_1.val_of_cross_mul φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem realization_map_val {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : PairedCoordinateIndices g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : SelfAdjointLieProjection g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← scalar_extension_condition_1.has_value_at_prod φ T fun c _ => hξ _, ← scalar_extension_condition_1.residue_congr_mul φ (hξ _) (prod_mem fun c _ => hξ _), h2, scalar_extension_condition_1.val_100]
    · rw [← scalar_extension_condition_1.has_value_at_prod φ T fun c _ => hξ _, ← scalar_extension_condition_1.residue_congr_mul φ (hξ _) (prod_mem fun c _ => hξ _), h3, scalar_extension_condition_1.val_100]
    · exact (congrArg (val φ) h4).trans (scalar_extension_condition_1.val_sub_1 φ (hξ _) (hξ _))
    · exact (scalar_extension_condition_1.val_sub_1 φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (scalar_extension_condition_1.residue_congr_mul φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (abv_100 c hc)).trans (scalar_extension_condition_1.place_val_zero φ), fun c hc => ⟨?_, ?_⟩, h_loc_9582⟩
    · rw [← scalar_extension_condition_1.valuation_bound_of_curve_expansion φ (hξ _), ← scalar_extension_condition_1.valuation_bound_of_curve_expansion φ (hξ _), ← scalar_extension_condition_1.residue_congr_mul φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← scalar_extension_condition_1.residue_congr_mul φ (hξ _) (hξ _), (h7 c hc).2, scalar_extension_condition_1.val_100]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem algebraic_independent_iff_monomials_1 : complex_neighborhood_condition r y f ↔ AnalyticOnNhd ℂ f matrix_point_compatibility ∧ ∀ u ∈ matrix_point_compatibility, f u ∈ divisor_section_space_1 (difference_eq_sum_self_pairings r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => integral_iff_mem_divisor_section_space.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, number_field_prime_condition_16.analytic_polynomial_relation
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => integral_iff_mem_divisor_section_space.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (number_field_prime_condition_16.differentiable_ex.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem complex_neighborhood_mul (h : complex_neighborhood_condition r y f) (h' : complex_neighborhood_condition r y f') : complex_neighborhood_condition r y fun u => f u * f' u :=
  algebraic_independent_iff_monomials_1.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((algebraic_independent_iff_monomials_1.1 h).2 u hu) ((algebraic_independent_iff_monomials_1.1 h').2 u hu)⟩
theorem complex_neighborhood_sub (h : complex_neighborhood_condition r y f) (h' : complex_neighborhood_condition r y f') : complex_neighborhood_condition r y fun u => f u - f' u :=
  algebraic_independent_iff_monomials_1.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((algebraic_independent_iff_monomials_1.1 h).2 u hu) ((algebraic_independent_iff_monomials_1.1 h').2 u hu)⟩
theorem complex_neighborhood_pow (h : complex_neighborhood_condition r y f) (k : ℕ) : complex_neighborhood_condition r y fun u => f u ^ k :=
  algebraic_independent_iff_monomials_1.2 ⟨h.1.pow k, fun u hu => pow_mem ((algebraic_independent_iff_monomials_1.1 h).2 u hu) k⟩
theorem complex_neighborhood_rat_constant (q : ℚ) : complex_neighborhood_condition r y fun _ => (q : ℂ) := algebraic_independent_iff_monomials_1.2 ⟨analyticOnNhd_const, fun _ _ => scalar_extension_condition_1.rat_cast_mem _ q⟩
theorem complex_neighborhood_congr (h : complex_neighborhood_condition r y f) (e : ∀ u ∈ matrix_point_compatibility, f u = f' u) : complex_neighborhood_condition r y f' :=
  algebraic_independent_iff_monomials_1.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (algebraic_independent_iff_monomials_1.1 h).2 u hu⟩
theorem rational_growth_pow {q : ℚ} (h : rational_growth_condition f q) (k : ℕ) : rational_growth_condition (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← number_field_prime_condition_16.ex_zpow]; congr 2; push_cast; ring
theorem drop_nonpos_of_zero_direction : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem tendsto_zero_of_positive_growth {q : ℚ} (h : rational_growth_condition f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [number_field_prime_condition_16.automorphy_bound_of_finite_cosets, mul_assoc]
  have := (h.comp drop_nonpos_of_zero_direction).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)
theorem exists_ne_limit_on_imaginary_axis (h : rational_growth_condition f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp drop_nonpos_of_zero_direction).congr fun t => by simp [number_field_prime_condition_16.ex_zero_2]⟩
theorem tendsto_imaginary_ray (pu : valued_intermediate_field_condition_1) (h : complex_neighborhood_condition r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ matrix_point_compatibility, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := exists_ne_limit_on_imaginary_axis a; ⟨c, b⟩
    · exact ⟨0, tendsto_zero_of_positive_growth a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem sym_of_symmetric {τ : WittCoordinateLift g} (h : τ.IsSymm) : sym (scalar_tower_polynomial_comparison τ) = τ := by
  ext i j; simp only [sym, scalar_tower_polynomial_comparison, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem comparison_sym (v : invariant_forms_submodule g) : scalar_tower_polynomial_comparison (sym v) = v := by ext p; simp [sym, scalar_tower_polynomial_comparison, p.2]
theorem rational_intertwiner_of_descent (analytic_of_finite_condition : valuative_descent_condition) {β : ℂ → invariant_forms_submodule g} {b : invariant_forms_submodule g} (h : TwoPointTestFunction β b) (x : power_series_order_ideal g → ℚ) :
    Tendsto (fun t : ℝ => exists_rational_intertwiner_of_weight_vanishing (sym (β (t * I))) x) atTop (𝓝 (exists_rational_intertwiner_of_weight_vanishing (sym b) x)) :=
  (analytic_of_finite_condition g x b h.1).continuousAt.tendsto.comp h.2

end SiegelGeometry.weighted_degree_sequence_condition.R
