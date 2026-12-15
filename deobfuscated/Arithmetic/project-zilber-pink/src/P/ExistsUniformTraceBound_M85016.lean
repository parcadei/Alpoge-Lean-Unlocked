import P.ExistsIntegralAdjointSeparator_M06700

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
open Matrix Finset int_102 finite_scale_index.L finite_scale_index.Top.U Polynomial
open NormedSpace (exp)
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition bounded_presentation_embedding Pair)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends ad_rat_cast map_ad_intertwiner substitution_single_one)
variable {F : Type} [Field F] [NumberField F] {D₀ D : IsHypersurfacePresentation} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ω : F →+* transform_compatible D.n ℚ} {ε : transform_compatible D₀.n F}
  {G : Matrix (Fin D₀.n) (Fin D.n) F} {y₀ : complex_coordinate_condition D₀.n ℝ} {y v : complex_coordinate_condition D.n ℝ}
variable (ε G y₀) in
def field_range_le_of_ratios_generate (τ : F →+* ℝ) (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D₀.n ℝ := G.map τ *ᵥ y + (1 - ε.map τ) *ᵥ y₀
section
variable (g : ConvexEquivariantParametrization D₀ D ι ω ε G) (τ : F →+* ℝ)
include g
theorem ConvexEquivariantParametrization.conjugate_commutation_criterion : 1 - ε.map τ ∈ eval_two_relation_of_algebraic_coefficients D₀.L ℝ := sub_mem (one_mem _) (chain_matrix_conditions_iff_descends.2 fun x =>
  (analytic_matrix_data.MatrixNorms.ind_102.map (D := D₀) (fun x => (chain_matrix_conditions_iff_descends.1 g.c x).symm) τ x).symm)
theorem ConvexEquivariantParametrization.exists_local_analytic_test : (1 - ε.map τ) * G.map τ = 0 := by rw [Matrix.sub_mul, ← Matrix.map_mul, g.g.fix, Matrix.one_mul, sub_self]
theorem ConvexEquivariantParametrization.exists_algebraic_specialization_unit : field_range_le_of_ratios_generate ε G y₀ τ (aeval_eq_zero_iff_of_prime_relation ι y₀) = y₀ := by
  rw [field_range_le_of_ratios_generate, aeval_eq_zero_iff_of_prime_relation, mulVec_mulVec, show ι.map _ = _ from (map_rational_matrix_eq τ ι).symm, ← Matrix.map_mul, g.i, ← add_mulVec, add_sub_cancel, one_mulVec]
theorem ConvexEquivariantParametrization.ad : G.map τ * ad D.L ℝ y = ad D₀.L ℝ (field_range_le_of_ratios_generate ε G y₀ τ y) * G.map τ := by
  rw [field_range_le_of_ratios_generate, ad_add_3, ad_rat_cast (g.conjugate_commutation_criterion τ), chain_matrix_conditions_iff_descends.1 (g.conjugate_commutation_criterion τ), Matrix.add_mul, Matrix.mul_assoc, g.exists_local_analytic_test, Matrix.mul_zero, add_zero, map_ad_intertwiner τ g.l]
theorem ConvexEquivariantParametrization.pp (h : v ∈ D.pp y) : G.map τ *ᵥ v ∈ D₀.pp (field_range_le_of_ratios_generate ε G y₀ τ y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨G.map τ *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, g.ad (y₀ := y₀)]⟩
theorem ConvexEquivariantParametrization.pow_mul_mem_of_span_mul_le (h₀ : y₀ ∈ D₀.X) (h₁ : aeval_eq_zero_iff_of_prime_relation ι y₀ ∈ D.X) (h : y ∈ D.X) : field_range_le_of_ratios_generate ε G y₀ τ y ∈ D₀.X := by
  obtain ⟨v, -, rfl, -⟩ := polynomial_differentiation_condition_1.A.exists_polynomial_inverse_family h₁ h
  have a := canonical_height_estimate_of_hypotheses.1 (exp_pair_mem_1 (canonical_height_estimate_of_hypotheses.2 (map_ad_intertwiner τ g.l v) :) :)
  have b := canonical_height_estimate_of_hypotheses.1 (exp_pair_mem_1 (canonical_height_estimate_of_hypotheses.2 (show (1 - ε.map τ) * 0 = finite_scale_index.ad D₀.L ℝ (G.map τ *ᵥ v) * (1 - ε.map τ) by
    rw [mul_zero, ← chain_matrix_conditions_iff_descends.1 (g.conjugate_commutation_criterion τ), ← ad_rat_cast (g.conjugate_commutation_criterion τ), mulVec_mulVec, g.exists_local_analytic_test, zero_mulVec, ad_zero_2]) :) :)
  rw [NormedSpace.exp_zero, mul_one] at b
  rw [field_range_le_of_ratios_generate, b, mulVec_mulVec, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact exp_ad_mem _ ((g.exists_algebraic_specialization_unit τ).symm ▸ h₀ : field_range_le_of_ratios_generate ε G y₀ τ _ ∈ _)
omit g in
theorem coordinate_ratio_fixed {t₀ t} (h : (minpoly_eq_of_monic_irreducible F t₀, t) ∈ CanonicalAnticommutationRelations G ∧ Commute (minpoly_eq_of_monic_irreducible F t₀) ε) (f₀ : aeval_eq_zero_iff_of_prime_relation t₀ y₀ = y₀) (f : aeval_eq_zero_iff_of_prime_relation t y = y) :
    aeval_eq_zero_iff_of_prime_relation t₀ (G.map τ *ᵥ y) = G.map τ *ᵥ y ∧ aeval_eq_zero_iff_of_prime_relation t₀ (field_range_le_of_ratios_generate ε G y₀ τ y) = field_range_le_of_ratios_generate ε G y₀ τ y := by
  have a : bifiltration_and_deriv_compatibility_of_over t₀ *ᵥ G.map τ *ᵥ y = G.map τ *ᵥ y := by
    rw [mulVec_mulVec, show bifiltration_and_deriv_compatibility_of_over t₀ = _ from (map_rational_matrix_eq τ t₀).symm, ← map_intertwining_relation τ h.1, ← mulVec_mulVec]; exact congrArg _ f
  have b : Commute (bifiltration_and_deriv_compatibility_of_over t₀) (1 - ε.map τ) := (Commute.one_right _).sub_right (map_rational_matrix_eq τ t₀ ▸ h.2.map τ.mapMatrix : Commute (minpoly_eq_of_monic_irreducible ℝ t₀) _)
  exact ⟨a, (mulVec_add _ _ _).trans (congrArg₂ _ a ((mulVec_mulVec _ _ _).trans
    ((congrArg (· *ᵥ y₀) b).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f₀)))))⟩
end
variable {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (hτ : ∀ x, (rational_trace F x : ℝ) = ∑ i, τ i x)
section
variable {n m : ℕ} {P : Matrix (Fin n) (Fin m) F} {ψ : transform_compatible n ℚ} {X : transform_compatible m ℝ} {Y : κ → transform_compatible n ℝ}
include hτ
theorem trace_form_intertwining_sum (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) : bifiltration_and_deriv_compatibility_of_over (exists_valuation_comparison_family P ψ) * X = ∑ i, (P.map (τ i))ᵀ * (bifiltration_and_deriv_compatibility_of_over ψ * Y i) * P.map (τ i) := by
  simp only [comparison_eq_sum_congruences hτ, sum_mul, Matrix.mul_assoc, h]
theorem trace_pairing_eq_sum_embeddings (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) (u v) :
    u ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over (exists_valuation_comparison_family P ψ) * X) *ᵥ v = ∑ i, (P.map (τ i) *ᵥ u) ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over ψ * Y i) *ᵥ P.map (τ i) *ᵥ v := by
  simp only [trace_form_intertwining_sum hτ h, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose]
variable (d : (exists_valuation_comparison_family P ψ).det ≠ 0)
include d
theorem cancel_mapped_family {X' : transform_compatible m ℝ} (h : ∀ i, P.map (τ i) * X = P.map (τ i) * X') : X = X' :=
  (((isUnit_iff_isUnit_det _).2 d.isUnit).map rational_matrix_to_real_1).mul_left_cancel (by simp only [← rational_transform_eq, comparison_eq_sum_congruences hτ, sum_mul, Matrix.mul_assoc, h])
theorem dot_product_pos_of_intertwining (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) {v : complex_coordinate_condition m ℝ} (n : v ≠ 0)
    (k : ∀ i, P.map (τ i) *ᵥ v ≠ 0 → 0 < (P.map (τ i) *ᵥ v) ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over ψ * Y i) *ᵥ P.map (τ i) *ᵥ v) : 0 < v ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over (exists_valuation_comparison_family P ψ) * X) *ᵥ v := by
  rw [trace_pairing_eq_sum_embeddings hτ h]
  refine sum_pos' (fun i _ => (em _).elim (fun e => by rw [e, zero_dotProduct]) fun e => (k i e).le) (by_contra fun z => n
    (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det _).2 d.isUnit).map rational_matrix_to_real_1) ?_))
  simp only [← rational_transform_eq, comparison_eq_sum_congruences hτ, sum_mulVec, ← mulVec_mulVec, fun i => by_contra fun e => z ⟨i, mem_univ i, k i e⟩, mulVec_zero,
    sum_const_zero]
end
include hτ in
theorem ConvexEquivariantParametrization.quadratic_forms_eq_sum_embeddings (g : ConvexEquivariantParametrization D₀ D ι ω ε G) : v ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration D.L ℝ *ᵥ v = ∑ i, (G.map (τ i) *ᵥ v) ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration D₀.L ℝ *ᵥ G.map (τ i) *ᵥ v ∧
    quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y₀) v = ∑ i, quadratic_forms_eq_sum_embeddings D₀ y₀ (G.map (τ i) *ᵥ v) := by
  have k : ∀ D : IsHypersurfacePresentation, finite_scale_index.scaled_mul_mem_filtration D.L ℝ = bifiltration_and_deriv_compatibility_of_over (finite_scale_index.scaled_mul_mem_filtration D.L ℚ) := fun D => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨by simpa only [mul_one, k, g.scaled_mul_mem_filtration] using trace_pairing_eq_sum_embeddings hτ (X := 1) (Y := fun _ => 1) (by simp) v v, ?_⟩
  simp only [polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, IsHypersurfacePresentation.exists_exponential_summability, ← mul_neg, k, g.scaled_mul_mem_filtration]
  refine trace_pairing_eq_sum_embeddings hτ (fun i => ?_) v v
  have := canonical_height_estimate_of_hypotheses.2 (g.ad (y := aeval_eq_zero_iff_of_prime_relation ι y₀) (y₀ := y₀) (τ i))
  rw [g.exists_algebraic_specialization_unit] at this
  exact canonical_height_estimate_of_hypotheses.1 (neg_pair_mem (zero_free_polydisc_add one_pair_mem (coefficient_power_mem_range (pow_le_pow_mul_1 this 2) 2)) :)
variable {m₀ m : ℕ} {ρ₀ : Fin D₀.n → transform_compatible m₀ ℚ} {h_loc_16503 a₀ : transform_compatible m₀ ℚ} {z₀ : transform_compatible m₀ ℝ} {t₀ : Fin 2 → transform_compatible D₀.n ℚ} {e₀ : Fin 2 → transform_compatible m₀ ℚ}
  {η : transform_compatible m₀ F} {P : Matrix (Fin m₀) (Fin m) F} {s j : F} {ρ : Fin D.n → transform_compatible m ℚ} {a : transform_compatible m ℚ}
variable (ε G ρ₀ a₀ η P s j ρ a) in
structure ScaledAdjointWitness : Prop where
  v : ScaledAdjointPair_1 η P
  a2 : η ∈ Algebra.adjoin F {minpoly_eq_of_monic_irreducible F a₀ * minpoly_eq_of_monic_irreducible F a₀}
  h : (ε, η) ∈ power_series_lift_of_generators F ρ₀
  deriv_eq_sub_base_value : minpoly_eq_of_monic_irreducible F a₀ * minpoly_eq_of_monic_irreducible F a₀ * η = j • η
  r : ∀ k, (eval_extra_variable_mul F ρ₀ (Gᵀ k), ρ k) ∈ CanonicalAnticommutationRelations P
  a : (s • minpoly_eq_of_monic_irreducible F a₀, a) ∈ CanonicalAnticommutationRelations P
  s : s ≠ 0 ∧ η ≠ 0 ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤
namespace ScaledAdjointWitness
variable (V : ScaledAdjointWitness ε G ρ₀ a₀ η P s j ρ a) {A : transform_compatible m₀ F} {c : transform_compatible m ℚ}
include V
theorem commute_of_commute_minpoly (h : Commute A (minpoly_eq_of_monic_irreducible F a₀)) : Commute A η := commute_of_mem_adjoin h (mem_adjoin_of_mem_adjoin_square V.a2)
theorem cartier_operator_of_perfect_field {b : transform_compatible m₀ ℚ} (h : a₀ * b = b * a₀) : Commute (minpoly_eq_of_monic_irreducible F b) η := V.commute_of_commute_minpoly (Commute.map h.symm (exists_ring_realization_of_stabilizer F))
theorem r' (x : complex_coordinate_condition D.n ℚ) : (eval_extra_variable_mul F ρ₀ (G *ᵥ exists_homogeneous_polynomial_over_algebra F x), ∑ k, x k • ρ k) ∈ CanonicalAnticommutationRelations P := partial_derivative_relations.2 (by rw [eval_linear_combination_1]; exact polynomial_expression_bound_map_of_monomials (fun k => partial_derivative_relations.1 (V.r k)) _)
theorem optional_sum_weight_transform (τ : F →+* ℝ) (x) : P.map τ * optional_sum_weight ρ x = optional_sum_weight ρ₀ (G.map τ *ᵥ x) * P.map τ :=
  polynomial_expression_bound_map_of_monomials (R := ℝ) (fun k => (map_intertwining_relation τ (V.r k)).trans (by rw [map_eval_linear_combination]; rfl)) x
theorem relation_witness_weight : minpoly_eq_of_monic_irreducible F a₀ * minpoly_eq_of_monic_irreducible F a₀ * P = j • P := by rw [← V.v.fix, ← Matrix.mul_assoc, V.deriv_eq_sub_base_value, Matrix.smul_mul]
theorem directional_valuation_bounds : ((s ^ 2 * j) • 1, a * a) ∈ CanonicalAnticommutationRelations P := partial_derivative_relations.2 <| (partial_derivative_relations.1 (zero_free_polydisc_mul V.a V.a :)).trans (by
  rw [smul_mul_smul_comm, Matrix.smul_mul, V.relation_witness_weight, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two])
theorem exists_integral_adjoint_separator (f : F) : ∃ Ω ∈ Algebra.adjoin ℚ {a}, (f • 1, Ω) ∈ CanonicalAnticommutationRelations P := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
  have := aeval_pair_mem_1 V.directional_valuation_bounds Q
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, mem_adjoin_of_mem_adjoin_square (aeval_mem_adjoin_singleton _ _), this⟩
theorem up (h : A ∈ Algebra.adjoin F {minpoly_eq_of_monic_irreducible F a₀}) : ∃ B ∈ Algebra.adjoin ℚ {a}, (A, B) ∈ CanonicalAnticommutationRelations P := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨Ω, u, w⟩ := V.exists_integral_adjoint_separator s⁻¹
    exact ⟨_, mul_mem u (Algebra.self_mem_adjoin_singleton _ _), partial_derivative_relations.2 <| (partial_derivative_relations.1 (zero_free_polydisc_mul w V.a :)).trans (by
      rw [smul_mul_assoc, one_mul, inv_smul_smul₀ V.s.1, h])⟩
  | algebraMap r => exact Algebra.algebraMap_eq_smul_one (A := transform_compatible m₀ F) r ▸ V.exists_integral_adjoint_separator r
  | add x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, add_mem a c, zero_free_polydisc_add b d⟩
  | mul x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, mul_mem a c, zero_free_polydisc_mul b d⟩
theorem exists_prime_le_of_derivative_det_not_mem (h : c * a = a * c) : ∃ C, (C, c) ∈ CanonicalAnticommutationRelations P ∧ C * minpoly_eq_of_monic_irreducible F a₀ = minpoly_eq_of_monic_irreducible F a₀ * C ∧
    ∀ b B, (minpoly_eq_of_monic_irreducible F b, B) ∈ CanonicalAnticommutationRelations P → a₀ * b = b * a₀ → c * B = B * c → ∀ φ : F →ₗ[ℚ] ℚ, C.map φ * b = b * C.map φ := by
  obtain ⟨C, u, w⟩ := V.v.exists_prime_le_of_derivative_det_not_mem fun f => (V.exists_integral_adjoint_separator f).imp fun _ k => ⟨k.2, commute_of_mem_adjoin h k.1⟩
  obtain ⟨a', k, l⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  exact ⟨C, u, V.v.commute_of_projected_commutation u l w (V.cartier_operator_of_perfect_field rfl) (commute_of_mem_adjoin h k), fun b B p q r φ => map_decomposition_coeff φ (V.v.commute_of_projected_commutation u p w (V.cartier_operator_of_perfect_field q) r)⟩
theorem local_matrix_subgroup : P ≠ 0 := fun e => V.s.2.1 (by simpa using V.v.compressed_linear_combination (A := 1) (B := 0) (by simp [e]))
variable (p : Pair D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ t₀ e₀)
include p
theorem uniform_bound_self_adjoint_integral_matrix : ηᵀ * minpoly_eq_of_monic_irreducible F h_loc_16503 = minpoly_eq_of_monic_irreducible F h_loc_16503 * η := self_adjoint_of_mem_adjoin_square (matrix_product_eq_neg_reverse p.cm.2.2.1) V.a2
theorem det : (exists_valuation_comparison_family P h_loc_16503).det ≠ 0 := V.v.det (V.uniform_bound_self_adjoint_integral_matrix p) p.cm.2.1
theorem exists_adjoin_coeffs_of_valuation_cover {σ : F →+* ℝ} (n : σ j < 0) : a ≠ 0 ∧ ∀ c ∈ Algebra.adjoin ℚ {a}, c ≠ 0 → IsUnit c := by
  refine ⟨fun e => smul_ne_zero (mul_ne_zero (pow_ne_zero 2 V.s.1) fun e : j = 0 => n.ne (by rw [e, map_zero])) V.local_matrix_subgroup (by
    simpa [e, matrix_lift_zero] using (partial_derivative_relations.1 V.directional_valuation_bounds).symm), fun c h c0 => ?_⟩
  have k : ∀ x y x' y' : F, (x • 1 + y • minpoly_eq_of_monic_irreducible F a₀) * (x' • 1 + y' • minpoly_eq_of_monic_irreducible F a₀) * P = ((x * x' + y * y' * j) • 1 + (x * y' + y * x') • minpoly_eq_of_monic_irreducible F a₀) * P :=
    fun x y x' y' => by
      simp only [mul_add, add_mul, smul_mul_smul_comm, Matrix.add_mul, Matrix.smul_mul, V.relation_witness_weight, mul_one, one_mul, Matrix.one_mul]; module
  obtain ⟨x, y, h⟩ : ∃ x y : F, (x • 1 + y • minpoly_eq_of_monic_irreducible F a₀, c) ∈ CanonicalAnticommutationRelations P := by
    clear c0
    induction h using Algebra.adjoin_induction with
    | mem x h => exact ⟨0, s, by rw [h, zero_smul, zero_add]; exact V.a⟩
    | algebraMap r => exact ⟨algebraMap ℚ F r, 0, by
        rw [zero_smul, add_zero, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem (CanonicalAnticommutationRelations P) r⟩
    | add _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨x + x', y + y', by
        rw [add_smul, add_smul, add_add_add_comm]; exact zero_free_polydisc_add b d⟩
    | mul _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨_, _, partial_derivative_relations.2 ((partial_derivative_relations.1 (zero_free_polydisc_mul b d :)).trans (k _ _ _ _))⟩
  have d : x ^ 2 - y ^ 2 * j ≠ 0 := fun e => c0 (V.v.paired_splitting_comparison h quotient_eq_zero_iff_eventually_zero (by
    have := congrArg σ e
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at this
    obtain rfl : y = 0 := by_contra fun k => by nlinarith [sq_nonneg (σ x), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero σ).2 k)) n]
    obtain rfl : x = 0 := by simpa using e
    simp))
  obtain ⟨c', -, h'⟩ := V.up (add_mem (Subalgebra.smul_mem _ (one_mem _) (x / (x ^ 2 - y ^ 2 * j))) (Subalgebra.smul_mem _
    (Algebra.self_mem_adjoin_singleton _ _) (-y / (x ^ 2 - y ^ 2 * j))))
  refine .of_mul_eq_one c' (V.v.paired_splitting_comparison (partial_derivative_relations.2 ((partial_derivative_relations.1 (zero_free_polydisc_mul h h' :)).trans (k _ _ _ _))) one_pair_mem ?_)
  rw [show x * _ + _ = 1 by field_simp; ring, show x * _ + _ = 0 by ring, one_smul, zero_smul, add_zero]
variable (g : ConvexEquivariantParametrization D₀ D ι ω ε G)
include g
theorem eval_mul_projector_eq_self (x) : eval_extra_variable_mul F ρ₀ (G *ᵥ x) * η = eval_extra_variable_mul F ρ₀ (G *ᵥ x) := by rw [(V.commute_of_commute_minpoly (commute_eval_extra_variable_base_change p _)).eq, ← V.h, g.exists_base_coordinates_of_galois_stable_line]
theorem real_imag_entry_realizations (u : complex_coordinate_condition D₀.n ℚ) : (minpoly_eq_of_monic_irreducible F (∑ k, u k • ρ₀ k), ∑ k, (ι *ᵥ u) k • ρ k) ∈ CanonicalAnticommutationRelations P := partial_derivative_relations.2 <| (partial_derivative_relations.1 (V.r' _)).trans (by
  rw [← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, g.i, V.h, ← (V.commute_of_commute_minpoly (commute_eval_extra_variable_base_change p _)).eq, Matrix.mul_assoc, V.v.fix, eval_linear_combination_1])
theorem generator_pair_mem_relations (k) : (minpoly_eq_of_monic_irreducible F (ρ₀ k), ∑ i, ι i k • ρ i) ∈ CanonicalAnticommutationRelations P := by simpa [Pi.single_apply] using V.real_imag_entry_realizations p g (Pi.single k 1)
omit g in
theorem J (τ : F →+* ℝ) {z} (h : P.map τ * z = z₀ * P.map τ) : P.map τ * real_coordinate_matrix_1 ρ z y = real_coordinate_matrix_1 ρ₀ z₀ (field_range_le_of_ratios_generate ε G y₀ τ y) * P.map τ := by
  have a : eval_extra_variable_mul ℝ ρ₀ ((1 - ε.map τ) *ᵥ y₀) = (1 - η.map τ) * _ := sub_pair_mem one_pair_mem (map_pair_mem τ V.h) y₀
  have b : eval_extra_variable_mul ℝ ρ₀ y₀ * η.map τ = η.map τ * eval_extra_variable_mul ℝ ρ₀ y₀ := eval_eq_sum_smul ρ₀ y₀ ▸ Commute.sum_left univ _ _ fun k _ => Commute.smul_left
    (map_rational_matrix_eq τ (ρ₀ k) ▸ (V.cartier_operator_of_perfect_field (p.lie k k).2.2).map τ.mapMatrix : Commute (minpoly_eq_of_monic_irreducible ℝ (ρ₀ k)) (η.map τ)) _
  rw [real_coordinate_matrix_1, real_coordinate_matrix_1, Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul, V.optional_sum_weight_transform, field_range_le_of_ratios_generate, show optional_sum_weight ρ₀ (_ + _) = _ from map_add (eval_extra_variable_mul ℝ ρ₀) _ _,
    a, sub_mul, ← b, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ (η.map τ), ← Matrix.map_mul, V.v.fix, one_mul, sub_self, add_zero]
  rfl
include hτ in
theorem trdeg_quotient_ker_of_independent_vars {b B} (h : (minpoly_eq_of_monic_irreducible F b, B) ∈ CanonicalAnticommutationRelations P) (c : a₀ * b = b * a₀) (v) :
    (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over B).trace = ∑ i, (optional_sum_weight ρ₀ (G.map (τ i) *ᵥ v) ^ 2 * bifiltration_and_deriv_compatibility_of_over b).trace := by
  have k : ∀ k l, (bifiltration_and_deriv_compatibility_of_over (ρ k) * bifiltration_and_deriv_compatibility_of_over (ρ l) * bifiltration_and_deriv_compatibility_of_over B).trace = ∑ i, (eval_extra_variable_mul ℝ ρ₀ ((G.map (τ i))ᵀ k) * eval_extra_variable_mul ℝ ρ₀ ((G.map (τ i))ᵀ l) * bifiltration_and_deriv_compatibility_of_over b).trace := fun k l => by
    have := V.eval_mul_projector_eq_self p g (Pi.single l 1)
    rw [mulVec_single_one] at this
    rw [rational_transform_eq, rational_transform_eq, rational_transform_eq, ← map_mul, ← map_mul, show (rational_matrix_to_real_1 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm,
      V.v.trdeg_of_independent_coordinate_polynomials (zero_free_polydisc_mul (zero_free_polydisc_mul (V.r k) (V.r l)) h), mul_assoc, (V.cartier_operator_of_perfect_field c).eq, ← mul_assoc, mul_assoc _ _ η, show eval_extra_variable_mul F ρ₀ (Gᵀ l) * η = _ from this]
    refine (hτ _).trans (sum_congr rfl fun i _ => ?_)
    rw [AddMonoidHom.map_trace (τ i), Matrix.map_mul, Matrix.map_mul, map_eval_linear_combination, map_eval_linear_combination, map_rational_matrix_eq]; rfl
  simp only [show ∀ x, optional_sum_weight ρ₀ x = eval_extra_variable_mul ℝ ρ₀ x from fun _ => rfl, eval_mul_vec_eq_sum_columns]
  simp only [optional_sum_weight, pow_two, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, k, smul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
variable {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ} (he : ∀ i, (minpoly_eq_of_monic_irreducible F (e₀ i), e i) ∈ CanonicalAnticommutationRelations P)
  (ht : ∀ i, (minpoly_eq_of_monic_irreducible F (t₀ i), t i) ∈ CanonicalAnticommutationRelations G ∧ Commute (minpoly_eq_of_monic_irreducible F (t₀ i)) ε) (f₀ : ∀ i, aeval_eq_zero_iff_of_prime_relation (t₀ i) y₀ = y₀)
include hτ he ht f₀
theorem homogeneous_dehomogenization_bound {q : ℝ} {i} (h : ∀ k, ∀ u ∈ D₀.pp (field_range_le_of_ratios_generate ε G y₀ (τ k) y), aeval_eq_zero_iff_of_prime_relation (t₀ i) u = u →
    (optional_sum_weight ρ₀ u ^ 2 * bifiltration_and_deriv_compatibility_of_over (e₀ i)).trace = q * (u ⬝ᵥ scaled_mul_mem_filtration D₀.L ℝ *ᵥ u)) (m : v ∈ D.pp y) (f : aeval_eq_zero_iff_of_prime_relation (t i) v = v) :
    (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := by
  rw [V.trdeg_quotient_ker_of_independent_vars hτ p g (he i) (p.inv i).2.2.2.2.2.1, (g.quadratic_forms_eq_sum_embeddings hτ (y₀ := y₀)).1, mul_sum]
  exact sum_congr rfl fun k _ => h k _ (g.pp _ m) (coordinate_ratio_fixed _ (ht i) (f₀ i) f).1
theorem exi_114 {σ : F →+* ℝ} (n : σ j < 0) {z} (hz : ∀ i, P.map (τ i) * z = z₀ * P.map (τ i)) (norm_sub_real_le_one_add_im : z ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a})
    (h₀ : y₀ ∈ D₀.X) (h₁ : aeval_eq_zero_iff_of_prime_relation ι y₀ ∈ D.X) (exists_uniform_adjoint_residual_bound : ∀ i, D.OrderedFamilyIso D (t i) ∧ t i * t i = 1 ∧ (∀ w ∈ matrix_sequence_congruence D, w * t i = t i * w) ∧ aeval_eq_zero_iff_of_prime_relation (t i) (aeval_eq_zero_iff_of_prime_relation ι y₀) = aeval_eq_zero_iff_of_prime_relation ι y₀)
    (valuation_bound_weighted_family : ∀ v ∈ D.pp (aeval_eq_zero_iff_of_prime_relation ι y₀), (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0) (rk : (e 0).trace = (e 1).trace) : Pair D m ρ (exists_valuation_comparison_family P h_loc_16503) a z t e := by
  have sk : ∀ A B, (A, B) ∈ CanonicalAnticommutationRelations P → Aᵀ * minpoly_eq_of_monic_irreducible F h_loc_16503 = -(minpoly_eq_of_monic_irreducible F h_loc_16503 * A) → Bᵀ * exists_valuation_comparison_family P h_loc_16503 + exists_valuation_comparison_family P h_loc_16503 * B = 0 := fun A B h k => by
    rw [exists_spanning_families_of_power_bound h (neg_pair_mem h) (k.trans (mul_neg _ _).symm), mul_neg, neg_add_cancel]
  have eval_product_coeff_relation : ∀ i, e i * e i = e i := fun i => V.v.paired_splitting_comparison (zero_free_polydisc_mul (he i) (he i)) (he i) ((map_rational_matrix_mul_1 _ _).symm.trans (congrArg _ (p.inv i).2.2.2.1))
  have complex_linear_part_basis := fun i => (p.inv i).2.2.2.2.2.1
  have h_loc_8968 : ∀ i k, P.map (τ k) * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over (e₀ i) * P.map (τ k) := fun i k => (map_intertwining_relation _ (he i)).trans (by rw [map_rational_matrix_eq]; rfl)
  have d := V.det p
  refine ⟨fun i k => ⟨V.v.paired_splitting_comparison (sub_pair_mem (zero_free_polydisc_mul (V.r i) (V.r k)) (zero_free_polydisc_mul (V.r k) (V.r i))) (V.r' fun l => D.L.c i l k) ?_,
    sk _ _ (V.r i) (eval_skew_adjoint p _), V.v.adjoint_commutator_estimate V.a (V.r i) ((commute_eval_extra_variable_base_change p _).symm.smul_left s)⟩, ⟨?_, d, sk _ _ V.a (by
      rw [transpose_smul, smul_mul_assoc, matrix_product_eq_neg_reverse p.cm.2.2.1, mul_smul_comm, smul_neg]), minimal_relation_of_independent_eval (V.exists_adjoin_coeffs_of_valuation_cover p n).1 (V.exists_adjoin_coeffs_of_valuation_cover p n).2, ?_, norm_sub_real_le_one_add_im, ω (s ^ 2 * j),
      (g.exists_common_valuation_denominator _).2 ⟨_, rfl⟩, fun i => V.v.paired_splitting_comparison (V.r' _) (zero_free_polydisc_mul V.directional_valuation_bounds (V.r i)) ?_, fun w m => ?_⟩, fun i => ⟨(exists_uniform_adjoint_residual_bound i).1, (exists_uniform_adjoint_residual_bound i).2.1, (exists_uniform_adjoint_residual_bound i).2.2.1,
      eval_product_coeff_relation i, exists_spanning_families_of_power_bound (he i) (he i) ((map_rational_matrix_mul_1 _ᵀ _).symm.trans ((congrArg _ (p.inv i).2.2.2.2.1).trans (map_rational_matrix_mul_1 _ _))),
      V.v.adjoint_commutator_estimate V.a (he i) ((Commute.map (complex_linear_part_basis i) (exists_ring_realization_of_stabilizer F)).smul_left s), fun x => ?_⟩, fun i y hy f => ?_,
    p.prop.imp fun q h => ⟨h.1, fun i y hy f v => V.homogeneous_dehomogenization_bound hτ p g he ht f₀ fun k => h.2 i _ (g.pow_mul_mem_of_span_mul_le _ h₀ h₁ hy) (coordinate_ratio_fixed _ (ht i) (f₀ i) f).2⟩,
    Nat.cast_injective ((trace_eq_rank_of_idempotent_1 (eval_product_coeff_relation 0)).symm.trans (rk.trans (trace_eq_rank_of_idempotent_1 (eval_product_coeff_relation 1)))), ?_, _, h₁, fun i => (exists_uniform_adjoint_residual_bound i).2.2.2, valuation_bound_weighted_family⟩
  · rw [show exists_homogeneous_polynomial_over_algebra F _ = ad D.L F (Pi.single i 1) *ᵥ Pi.single k 1 by ext; simp [ad, exists_homogeneous_polynomial_over_algebra, Pi.single_apply], mulVec_mulVec, g.l, ← mulVec_mulVec,
      eval_lie_bracket p, mulVec_single_one, mulVec_single_one]; rfl
  · rw [exists_valuation_comparison_family, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose, show (minpoly_eq_of_monic_irreducible F h_loc_16503)ᵀ = -minpoly_eq_of_monic_irreducible F h_loc_16503 from
      (congrArg (minpoly_eq_of_monic_irreducible F) p.cm.1).trans (map_neg (exists_ring_realization_of_stabilizer F) _), Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [trace_form_intertwining_sum hτ hz, comparison_eq_sum_congruences hτ, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hz, transpose_mul, Matrix.mul_assoc _ z₀ᵀ, ← Matrix.add_mul, ← Matrix.mul_add,
        p.cm.2.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [smul_mul_assoc, one_mul, ← map_smul]
    exact congrArg _ (funext fun k => congrFun₂ (g.o _) k i)
  · obtain ⟨f, rfl⟩ := (g.exists_common_valuation_denominator w).1 m
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
    exact (aeval_algHom_apply ω.toRatAlgHom _ Q ▸ aeval_mem_adjoin_singleton ℚ _ : ω.toRatAlgHom _ ∈ Algebra.adjoin ℚ _)
  · have k : minpoly_eq_of_monic_irreducible F (t₀ i) *ᵥ G *ᵥ exists_homogeneous_polynomial_over_algebra F x = G *ᵥ exists_homogeneous_polynomial_over_algebra F (t i *ᵥ x) := by rw [mulVec_mulVec, ← partial_derivative_relations.1 (ht i).1, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec]
    exact ⟨fun h => V.v.adjoint_commutator_estimate (V.r' x) (he i) ((fixed_vector_iff_commute p i _).1 (by rw [k,        h])), fun h => g.g.eq_of_projected_substitution_eq (k.symm.trans ((fixed_vector_iff_commute p i _).2
      (V.v.commute_of_projected_commutation (V.r' x) (he i) (V.eval_mul_projector_eq_self p g _) (V.cartier_operator_of_perfect_field (complex_linear_part_basis i)) h)))⟩
  · have k := fun k => p.two i _ (g.pow_mul_mem_of_span_mul_le (τ k) h₀ h₁ hy) (coordinate_ratio_fixed _ (ht i) (f₀ i) f).2
    have J := fun k => V.J (y := y) (y₀ := y₀) p (τ k) (hz k)
    exact ⟨cancel_mapped_family hτ d fun l => (canonical_height_estimate_of_hypotheses.1 (zero_free_polydisc_mul (pow_le_pow_mul_1 (canonical_height_estimate_of_hypotheses.2 (J l) :) 2) (canonical_height_estimate_of_hypotheses.2 (h_loc_8968 i l) :) :)).trans
      ((congrArg (· * _) (k l).1).trans (by rw [Matrix.mul_neg, Matrix.neg_mul, h_loc_8968])), fun v u n => dot_product_pos_of_intertwining hτ d J n fun l =>
      (k l).2 _ (by rw [mulVec_mulVec, ← h_loc_8968, ← mulVec_mulVec, u])⟩
  have e0 := (p.inv 0).2.2.2.1
  obtain ⟨w, -, hw⟩ := exists_cyclic_generator_of_finrank (fun _ => exists_bounded_conjugate_fields p.cm.2.2.2.1) (W := exists_bounded_integer_kernel_generators (e₀ 1) (e₀ 0)) (fun c m v h => by
    rw [mem_fixed_kernel_iff e0] at h ⊢
    simp only [mulVec_mulVec, fun i => commute_of_mem_adjoin (complex_linear_part_basis i).symm m]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, h.2]; exact ⟨rfl, mulVec_zero _⟩) (by have := rank_eq_rank_mul_add_kernel_finrank (e₀ 1) (e₀ 0); have := p.cross.2.1; omega)
  obtain ⟨x₀, hx⟩ := V.v.exists_theta_mem_mul_with_smul_identity (exists_homogeneous_polynomial_over_algebra F w)
  refine (rank_eq_rank_mul_add_kernel_finrank (e 1) _).trans_le (Nat.add_le_add_left (gluing_degree_le_low (w := x₀) fun x h => ?_) _)
  rw [mem_fixed_kernel_iff (eval_product_coeff_relation 0)] at h
  have k : ∀ A B x, (A, B) ∈ CanonicalAnticommutationRelations P → A *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x = P *ᵥ exists_homogeneous_polynomial_over_algebra F (B *ᵥ x) := fun A B x h => by
    rw [mulVec_mulVec, ← partial_derivative_relations.1 h, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec]
  obtain ⟨A, m, u⟩ := van_200 (W := homogeneous_gluing_base_change (minpoly_eq_of_monic_irreducible F a₀) (exists_homogeneous_polynomial_over_algebra F w)) (x := P *ᵥ exists_homogeneous_polynomial_over_algebra F x) fun φ => by
    obtain ⟨c, m, u⟩ := hw ((mem_fixed_kernel_iff e0).2 ⟨(map_rational_matrix_mul_vec φ _ _).symm.trans (by rw [k _ _ x (he 0), h.1]), (map_rational_matrix_mul_vec φ _ _).symm.trans (by
      rw [k _ _ x (he 1), h.2]; ext; simp [exists_homogeneous_polynomial_over_algebra, mulVec, dotProduct])⟩)
    exact ⟨_, base_change_mem_adjoin m, (rat_matrix_mul_vec_scalar_extension _ _).trans (congrArg (exists_homogeneous_polynomial_over_algebra F) u)⟩
  obtain ⟨B, m', h'⟩ := V.up m
  refine ⟨B, m', V.v.eq_of_projected_substitution_eq ((k _ _ _ h').symm.trans ?_)⟩
  rw [hx, mulVec_mulVec, (V.commute_of_commute_minpoly (commute_of_mem_adjoin rfl m).symm).eq, ← mulVec_mulVec, show A *ᵥ _ = _ from u, mulVec_mulVec, V.v.fix]
end ScaledAdjointWitness

end finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
