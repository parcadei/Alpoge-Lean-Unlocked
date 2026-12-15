import P.IntertwineAndConjugateHom_M04922
import P.InitialFiltrationClosed_M39390
import P.ReindexSigmaOfAdmissible_M07028
import P.FieldHeightConstantLeSum_M42450
import P.UniformArithmeticBounds_M18775
import P.ExistsUniformValuationBoundOfIsAlgebra_M38006
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ArithmeticAlgebra.analytic_on_complex_ball
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds Set has_prescribed_valuation_weights_1
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration derivation_finset_prod bounded_automorphy_condition joint_value_condition HeightGrowthBounds)
open PolynomialMatrix_4 (Le E valuation_comparison_of_relations)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open differentiable_function_integral_estimate (FiniteMatrixPresentation EquivariantFiltrationFamily)

theorem special_linear_family_bound (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : ContainsSpecialLinear_1 R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : bounded_automorphy_condition R C₁) (d₂ : bounded_automorphy_condition R C₂) (g : ∀ i, bounded_automorphy_condition R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    bounded_automorphy_condition (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := automorphic_norm_condition.coordinate_row_pairing finite_closure_of_mul_sub_mul b
  have : ScaleDominates (coordinate_row_pairing b) j 0 := ⟨l⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) d₁).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) d₂).comp
  have := fun i => (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) (g i)).comp
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 45
def trace_ratio_polynomial_relation_condition : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : IsHypersurfacePresentation) j (e : Fin j × Fin D.n ≃ Fin E.n), PolynomialMethods.U.TupleClosureAxioms e → ∀ p q,
  PolynomialMethods.U.block_diagonal_adjoint e q ∈ finite_scale_index.mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) {PolynomialMethods.U.block_diagonal_adjoint e p} → ∀ i, q i ∈ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p i}
theorem admissible_of_bounded_matrix_tests {g r M R : ℕ} (b : ContainsSpecialLinear_1 R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ E 1 R := valuation_comparison_of_relations b (by
  have r' : ∀ {j}, Le j R r := Le.measure_singleton_eq_zero (by omega)
  have g' : ∀ {j}, Le j R g := Le.measure_singleton_eq_zero (by omega)
  refine Le.hei_100 (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.exists_exponential_counting_parameters).mul ((Le.measure_singleton_eq_zero m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {g r M R m n k : ℕ}
theorem definable_vector_combination (γ : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (m : ℕ) : ContainsSpecialLinear_1 (F^[m] R) := b.trans (iterate_le_iterate_of_le_1 (m := 0) γ (Nat.zero_le m) R)
theorem optional_place_transition {x : ℕ} (γ : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (valuation_comparison_of_relations (definable_vector_combination γ b m) h).trans (special_linear_of_iterate γ (definable_vector_combination γ b m) le_rfl)
theorem uniform_bound_self_adjoint_integral_matrix {x : ℕ} (γ : GradedFractionGenerators F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (generated_subring_le γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem exists_period_growth_index {D : IsHypersurfacePresentation} (d : m ∣ n) : D.norm_kronecker_eq_mul n ≤ D.norm_kronecker_eq_mul m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem arithmetic_family_of_higher_order (h : differentiable_function_integral_estimate.Ari_100 9 g M) : differentiable_function_integral_estimate.Ari_100 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by omega) _)).trans h.2⟩
theorem arithmetic_family_of_base (h : differentiable_function_integral_estimate.Ari_100 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion 9 _))).trans h.2
theorem quasiperiodic_lift_of_embedding_data (a : EmbeddingWeightHypotheses) (lm : transformation_condition_1) (fa : valuation_frame_condition_3 F S) (h : differentiable_function_integral_estimate.Ari_100 9 g M) (r : ℕ) (B : PeriodDomainRepresentation g) : SeparatingLevelCoordinates B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M ⊥) (ε : Fin 𝒟.n ≃ is_admissible_matrix.is_admissible_complex_matrix g r M) (f : IsQuasiperiodicLift S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = is_admissible_matrix.co M T (ε i)) ∧
      ∀ Q R, ContainsSpecialLinear_1 Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → valuative_approximation B R → rep_top_eq_smul ⟨r, ⊥, 𝒟, B⟩ R ∧ PeriodGrowthBounds f.map_aeval_eq_zero_of_ker_le (F R) := by
  have l := lm g M (arithmetic_family_of_higher_order h) r B _ _ _ ((S.C B.D).base M h.1 (arithmetic_family_of_base h)).1
  obtain ⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩ := l.norm_kronecker_eq_mul.2.2.1
  obtain ⟨⟨h_arg_1630, dyadic_quadratic_valuation_bound⟩, -⟩ := a.b.finite_index_condition_24 _ r _ c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨𝒟, ε, d, q⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting a.l.module_condition_1 (a.b.adm_100 _ _ _ c h_arg_1246 g_of_lefschetz_and_symmetric_operators) dyadic_quadratic_valuation_bound
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(PolynomialMatrix_4.bound_mono_right 95 v).trans w, u.trans ((PolynomialMatrix_4.le_expansion 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((PolynomialMatrix_4.up (admissible_of_bounded_matrix_tests b u v)).trans w), fun i => (d i).trans_le (PolynomialMethods.K.P.exists_rescaled_parameter_bounds s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable (a : EmbeddingWeightHypotheses) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) (exists_bounded_conjugate_fields : power_series_valuation_hypothesis) (exists_uniform_valuation_bound_of_is_algebraic : PolynomialMethods.U.auxiliary_coefficient_polynomial) (sl : trace_ratio_polynomial_relation_condition) (bL : is_admissible_matrix.period_block_projection.local_basis_condition)
  (lm : transformation_condition_1) (base_bound_of_witness : descent_polynomial_specialization_condition_1) (exists_ring_maps_with_nilpotent_images : level_change_dimension_condition) (x : LocalScaleSystem F S) (fa : valuation_frame_condition_3 F S) (zp : square_corner_polynomial_hypothesis_1 F S)
include a fx p1 finite_closure_of_mul_sub_mul eval_eq_zero_of_mapped_theta_vanishing arithmetic_valuation_condition_holds exists_bounded_conjugate_fields exists_uniform_valuation_bound_of_is_algebraic sl bL lm base_bound_of_witness exists_ring_maps_with_nilpotent_images x fa zp
theorem pow {B : PeriodDomainRepresentation g} (lv : differentiable_function_integral_estimate.Ari_100 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : valuative_approximation B Q) (l : j ≤ Q) : ∃ h_arg_2979 h_exists_141,
    TupleClosureAxioms (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) (is_subalgebra_orbit_image M ⊥) (period_function_space_2 M ⊥) j ((g + r) ^ 2 + B.E.n) h_arg_2979 h_exists_141 ∧ ∀ R ≤ Q, ∀ 𝒢, FiniteMatrixPresentation R 𝒢 →
      coordinate_lift_condition (integral_matrix_relation_1.elimination_ideal j (B.X r)) (integral_matrix_relation_1.exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) h_arg_2979 (F^[30] Q)
        (EquivariantFiltrationFamily (integral_matrix_relation_1.elimination_ideal j (B.X r)) (integral_matrix_relation_1.exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => iterate_le_iterate_of_le_1 γ h Q
  have bracket_quadratic_form_le : Q * Q + 65536 ≤ F^[1] Q := optional_place_transition γ b 0 (((Le.measure_singleton_eq_zero le_rfl).mul (Le.measure_singleton_eq_zero le_rfl)).add Le.exists_exponential_counting_parameters)
  have definable_formula_exists_arrays : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, affine_product_remainder_le⟩ := exists_uniform_valuation_bound_of_is_algebraic B.D j
  obtain ⟨B', rfl, s'⟩ := x.embedding_comparison_of_general_type (g * j) D' (Q * Q) (by omega) (affine_product_remainder_le Q s.1 l)
  obtain ⟨M', d, polynomial_model_element, v'⟩ : ∃ M', M ∣ M' ∧ differentiable_function_integral_estimate.Ari_100 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, optional_place_transition γ b 2 ((Le.measure_singleton_eq_zero (v.trans (up (m := 0) (by omega)))).mul (Le.measure_singleton_eq_zero (special_linear_of_iterate (m := 1) γ le_add_self (by omega))).norm_group_error_le)⟩
  obtain ⟨h, -⟩ := quasiperiodic_lift_of_embedding_data a lm fa lv r B
  obtain ⟨-, analytic_matrix_bounds, ε₁, f₁, e₁, k₁⟩ := quasiperiodic_lift_of_embedding_data a lm fa ⟨polynomial_model_element.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := quasiperiodic_lift_of_embedding_data a lm fa polynomial_model_element (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := special_linear_of_iterate γ (definable_vector_combination γ b 3) le_rfl
  replace s' := valuative_approximation_mono s' ((map_le_succ_iterate (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := valuative_approximation_mono s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (definable_vector_combination γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (definable_vector_combination γ b 3) ((definable_formula_exists_arrays.trans (le_self_add.trans bracket_quadratic_form_le)).trans (up (by omega))) v' w s'
  have L : PolynomialMethods.Ari_100 M (F^[4] Q) := ⟨lv.1, arithmetic_family_of_base lv, v.trans (up (m := 0) (by omega))⟩
  have L' : PolynomialMethods.Ari_100 M' (F^[4] Q) := ⟨polynomial_model_element.1, arithmetic_family_of_base polynomial_model_element, v'.trans (up (by omega))⟩
  have iterate_five_apply : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.transfer_invariant_valuation_predicate _ _ (weighted_derivative_sequence e i) 0 M' M _ s'.1 s.1 L' L (fun a k => dependent_of_idempotent s.1.1 (by
    simp only [weighted_derivative_sequence, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => dependent_of_idempotent s.1.1 (mul_zero (0 : ℝ))) (weighted_projection_mul_vec p i).1
  simp only [(weighted_projection_mul_vec p _).2] at G
  have h_loc_1158 := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have add_le_mul_add_div := (x.nm.nm _ M' _ s'.1 L').r
  rw [iterate_five_apply] at c₁ c₂ n₂ G h_loc_1158 r2 add_le_mul_add_div
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' polynomial_model_element.1 d
  have triple_iterate_le_of_ack_bound := ((admissible_of_bounded_matrix_tests b u v).trans (special_linear_of_iterate (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have automorphy_factor_ne_zero_of_iso := l.trans (up (m := 0) (n := 5) (by omega))
  have trace_mul_nilpotent_eq_zero : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have combine_algebra_blocks : ∀ z ∈ integral_matrix_relation_1.elimination_ideal j (B.X r), block_diagonal_adjoint e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : bounded_automorphy_condition (F^[10] Q) (joint_value_condition (integral_matrix_relation_1.elimination_ideal j (B.X r)) (integral_matrix_relation_1.exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) fun z => f.map_aeval_eq_zero_of_ker_le.θ (block_diagonal_adjoint e z)) := by
    refine PolynomialMethods.K.P.expression_bound_condition_mono ((congrArg (bounded_automorphy_condition _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (special_linear_family_bound finite_closure_of_mul_sub_mul (definable_vector_combination γ b 5) automorphy_factor_ne_zero_of_iso triple_iterate_le_of_ack_bound (trace_mul_nilpotent_eq_zero h_loc_1158) (trace_mul_nilpotent_eq_zero (t₁.1.2.1.trans (up (by omega))))
      (trace_mul_nilpotent_eq_zero r2) (trace_mul_nilpotent_eq_zero (t₂.1.2.1.trans (up (by omega)))) (trace_mul_nilpotent_eq_zero add_le_mul_add_div) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (uniform_bound_self_adjoint_integral_matrix γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, combine_algebra_blocks z m, t', t1, rfl⟩, fun i => analytic_matrix_bounds.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (block_diagonal_adjoint e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (combine_algebra_blocks z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (block_diagonal_adjoint_apply_2 (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, h_loc_18639⟩, X, V', V, y, t, t0, o, def_101, ist_100⟩
    rw [funext ist_100] at h_loc_18639
    obtain ⟨τ, h_lt_532, rfl⟩ := (intertwine_and_conjugate_hom (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) h_loc_18639 (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (intertwine_and_conjugate_hom (a := analytic_matrix_bounds.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' h_loc_2974 σ1 q using fun i => (o i).2
    have indexed_univariate_polynomial : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((exists_bounded_orbit z).symm ▸ m)
    choose β h_ne_zero_720 hβ using fun i => show HomogeneousEliminationData ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (h_loc_2974 i)) h_lt_532, by
        rw [mul_smul, eq_inv_smul_iff₀ (h_loc_2974 i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, exists_period_growth_index d g,
        _, (exists_bounded_orbit _).symm, (exists_bounded_orbit _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (indexed_univariate_polynomial _ m₀.2 i) _ (indexed_univariate_polynomial _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, indexed_univariate_polynomial _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (h_ne_zero_720 i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) h_lt_532, Prod.ext (funext fun c => (def_101 c).trans ?_) (funext fun k => (ist_100 k).trans ?_)⟩
    · show _ = _ * ∏ i, is_admissible_matrix.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (PolynomialMethods.U.block_diagonal_adjoint e fun i a => z₀.2 (e (i, a))) k.2)
      rw [exists_bounded_orbit, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have eval_product_coeff_relation : ∀ z k, f.map_aeval_eq_zero_of_ker_le.θ z k = exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have gradient_eq_fderiv_sum : exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') ((S.C B'.D).θ M')) = exists_valuation_comparison_family f.map_aeval_eq_zero_of_ker_le.θ :=
    (is_admissible_matrix.period_block_projection.weighted_eval_image (ε.prodCongr (.refl _)) eval_product_coeff_relation _).symm
  have n₁ : Fintype.card (Fin j → is_admissible_matrix.is_admissible_complex_matrix g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := optional_place_transition γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.measure_singleton_eq_zero triple_iterate_le_of_ack_bound).mul (Le.measure_singleton_eq_zero (trace_mul_nilpotent_eq_zero h_loc_1158))).pow (Le.measure_singleton_eq_zero (trace_mul_nilpotent_eq_zero automorphy_factor_ne_zero_of_iso)))
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  obtain ⟨h_arg_14064, exists_uniform_theta_exponent⟩ := integral_matrix_relation_1.exists_projective_image_witness local_congruence_of_intertwining j
  obtain ⟨x1, deformed_anticommutator⟩ := base_bound_of_witness g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (exists_ring_maps_with_nilpotent_images g r j B B' e p M _ _ _ _ _ d h h').1 _ (initial_filtration_closed i)
  replace deformed_anticommutator := fun W => deformed_anticommutator _ W (initial_filtration_closed i)
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := exists_homogeneous_filtration_family (X := integral_matrix_relation_1.elimination_ideal j (B.X r)) (θ := integral_matrix_relation_1.exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) p1 i
    ((optional_place_transition γ b 0 (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero lR))).trans (up (n := 10) (by omega)))
  rw [gradient_eq_fderiv_sum] at cl deformed_anticommutator
  have cusp_norm_bounds : ∀ {κ} (v : κ → ℂ), HomogeneousEliminationData v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, exists_extension_matrix_data, c', g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩, polynomial_bound_of_joint_filtration⟩ := closed_of_valuation_comparison finite_closure_of_mul_sub_mul (definable_vector_combination γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) eval_eq_zero_of_mapped_theta_vanishing gp arithmetic_valuation_condition_holds exists_bounded_conjugate_fields u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (combine_algebra_blocks z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, mem_subfield_of_algebraic_sequence ▸ n, t, t0, _root_.funext fun k => (eval_product_coeff_relation w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (eval_product_coeff_relation _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (combine_algebra_blocks z n.1) _ (combine_algebra_blocks z n.1)).1 (cusp_norm_bounds _); ⟨γ, a, δ, c, _, ⟨z, mem_subfield_of_algebraic_sequence.ge n, w.symm⟩, o⟩, rfl⟩
  have h_le_2335 : A 20 (F^[10] Q) ≤ F^[13] Q := uniform_bound_self_adjoint_integral_matrix γ 3 le_rfl
  obtain ⟨ω, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := zp _ M' polynomial_model_element _ f _ (representation_bound_mono_1 t₂ ((up (n := 10) (by omega)).trans (PolynomialMethods.AckermannBounds_1.le_expanded_bound_of_level_le 20 _))) 1
    (PolynomialMethods.K.P.exists_rescaled_parameter_bounds ((definable_vector_combination γ b 10).trans (PolynomialMethods.AckermannBounds_1.le_expanded_bound_of_level_le 20 _))) 𝒢' g1 c _ _ ⟨K, exists_extension_matrix_data, c', g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩
  have h_le_6604 : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.measure_singleton_eq_zero (uniform_bound_self_adjoint_integral_matrix γ 4 le_rfl)
  replace tez_100 : ω ≤ F^[15] Q := le_trans (by exact_mod_cast tez_100) (optional_place_transition γ b 14 (((h_le_6604.add h_le_6604).add (Le.exists_exponential_counting_parameters (a := 2))).pow (Le.measure_singleton_eq_zero (map_le_succ_iterate γ h_le_2335))))
  rw [polynomial_bound_of_joint_filtration] at deformed_anticommutator
  have exists_subst_hom_preserving_constant : {W | _} ⊆ exi_145 e M '' {W | _} := fun W o => (deformed_anticommutator W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(twm_100.image _).subset exists_subst_hom_preserving_constant, (((ncard_le_ncard exists_subst_hom_preserving_constant (twm_100.image _)).trans (ncard_image_le twm_100)).trans analytic_tensor_entry).trans (tez_100.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := deformed_anticommutator W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.map_aeval_eq_zero_of_ker_le.κ) := Le.measure_singleton_eq_zero (n₂.trans (up (by omega)))
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := differentiable_function_integral_estimate.A.global_bound_of_projective_image fx f.model o'.1 ((optional_place_transition γ b 5 ((Le.measure_singleton_eq_zero n₂).add Le.exists_exponential_counting_parameters)).trans (up (n := 15) (by omega))) (differentiable_function_integral_estimate.A.theta_family_bound.mono (invariant_period_coefficient W' o').1 tez_100)
  obtain ⟨ω', dg⟩ := theta_family_bound_dim fx exists_uniform_theta_exponent o.1
  refine differentiable_function_integral_estimate.A.theta_family_bound.mono (is_algebraic_of_trdeg_eq (V := {z ∈ integral_matrix_relation_1.elimination_ideal j (B.X r) | block_diagonal_adjoint e z ∈ W'}) (W := exi_145 e M W') finite_closure_of_mul_sub_mul (definable_vector_combination γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) eval_eq_zero_of_mapped_theta_vanishing
    (PolynomialMethods.K.P.expression_bound_condition_mono (bounded_joint_values_symm (definable_vector_combination γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (uniform_bound_self_adjoint_integral_matrix γ 6 le_rfl))
    ⟨Z, fun P m => singular_etale_chart_mono_1 (map_zeta_ratio_inv_action P m) (optional_place_transition γ b 15 ((Le.measure_singleton_eq_zero le_rfl).pow ((Le.pow Le.exists_exponential_counting_parameters ((N.add Le.exists_exponential_counting_parameters).mul (N.add Le.exists_exponential_counting_parameters))).mul
      ((N.add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 determinant_product_equations_of_fintype _).trans (and_iff_right (combine_algebra_blocks z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (cusp_norm_bounds _)⟩, m.2⟩) (fun q m => ?_) dg) (uniform_bound_self_adjoint_integral_matrix γ 13 (uniform_bound_self_adjoint_integral_matrix γ 1 le_rfl))
  obtain ⟨z, m1, dot_product_singleton_words⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, dot_product_singleton_words⟩, PolynomialMethods.U.ProjectivePolynomial.exists_bounded_integral_realization fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem derivation_matrix_estimate (y : LieHeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (eventually_residue_span_bound : arithmetic_family_specialization_condition) : even_theta_growth_condition (derivation_finset_prod (mem_succ_of_bounded_iteration F)) S := fun g r M R B lv exists_common_period_mod_ideal s δ V is_adic_complete_span_singleton => by
  have γ := x.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_le_iterate_of_le_1 γ h R
  have v := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := quasiperiodic_lift_of_embedding_data a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b exists_common_period_mod_ideal.2 v (special_linear_of_iterate (m := 0) γ b le_rfl) (valuative_approximation_mono s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  obtain ⟨ω, d⟩ := theta_family_bound_dim fx local_congruence_of_intertwining (top a t l1 h)
  replace d := differentiable_function_integral_estimate.A.theta_family_bound.mono (is_algebraic_of_trdeg_eq finite_closure_of_mul_sub_mul (definable_vector_combination γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) eval_eq_zero_of_mapped_theta_vanishing (PolynomialMethods.K.P.expression_bound_condition_mono (self finite_closure_of_mul_sub_mul (definable_vector_combination γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (uniform_bound_self_adjoint_integral_matrix γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (uniform_bound_self_adjoint_integral_matrix γ 3 (uniform_bound_self_adjoint_integral_matrix γ 1 le_rfl))
  have par_102 := (optional_place_transition γ b 0 (((Le.measure_singleton_eq_zero exists_common_period_mod_ideal.2).pow (Le.exists_exponential_counting_parameters (a := 2))).add (Le.measure_singleton_eq_zero s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have blm_100 := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have evr_100 := definable_vector_combination γ b (3 + (1 + 3))
  have exi_122 := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have auxiliary_height_bound : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have pair_eq_code_of_equality : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (stage_bound_mono_1 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine polynomial_condition_mono (trace_sum_mul_of_commute fx _ _ _ _ 𝒯 _ β _ local_congruence_of_intertwining (top a t l1 h) evr_100 blm_100 d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) pair_eq_code_of_equality (eventually_residue_span_bound _ _ _ _ 𝒯 _ _ β _ local_congruence_of_intertwining (orbit_image_height_bound a t l1 h) (period_space_height_bound a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) evr_100 blm_100 c1 fun R' j l => ?_) δ V is_adic_complete_span_singleton) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 finite_closure_of_mul_sub_mul eval_eq_zero_of_mapped_theta_vanishing arithmetic_valuation_condition_holds exists_bounded_conjugate_fields exists_uniform_valuation_bound_of_is_algebraic sl bL lm base_bound_of_witness exists_ring_maps_with_nilpotent_images x fa zp (Q := R' + R) lv (exists_common_period_mod_ideal.2.trans le_add_self) (v.trans le_add_self)
      (valuative_approximation_mono s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.lie_102, fun Y Z p ist_101 ite_101 T ite_102 fou_104 => (k.up Y Z p ist_101 ite_101 T ite_102 fou_104).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 par_102) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have uniform_arithmetic_bounds := evr_100.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.measure_singleton_eq_zero (h.trans (iterate_le_iterate_of_le_1 (m := 0) γ (Nat.zero_le m) x))
    exact uniform_bound_self_adjoint_integral_matrix γ 1 (optional_place_transition γ uniform_arithmetic_bounds (30 + 3) (((Le.measure_singleton_eq_zero ((γ.mono.iterate 30 (optional_place_transition γ uniform_arithmetic_bounds 2 ((Le.measure_singleton_eq_zero (uniform_bound_self_adjoint_integral_matrix γ 1 (optional_place_transition γ uniform_arithmetic_bounds 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (exi_122.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((PolynomialMethods.AckermannBounds_1.le_expanded_bound_of_level_le 1 x).trans (pair_eq_code_of_equality x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (δ + R) := b.trans le_add_self
  have map_zeta_ratio_inv_action := optional_place_transition γ uniform_arithmetic_bounds 7 ((Le.measure_singleton_eq_zero (le_self_add.trans (iterate_le_iterate_of_le_1 (m := 0) γ (Nat.zero_le 7) _))).add (Le.measure_singleton_eq_zero auxiliary_height_bound))
  have determinant_product_equations_of_fintype := (optional_place_transition γ uniform_arithmetic_bounds 7 ((Le.measure_singleton_eq_zero auxiliary_height_bound).add (Le.measure_singleton_eq_zero auxiliary_height_bound))).trans (iterate_le_iterate_of_le_1 (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ map_zeta_ratio_inv_action).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((iterate_le_iterate_of_le_1 γ
    (n := 99 * F^[99] (δ + R)) (by unfold ContainsSpecialLinear_1 at evr_100; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 finite_closure_of_mul_sub_mul eval_eq_zero_of_mapped_theta_vanishing arithmetic_valuation_condition_holds exists_bounded_conjugate_fields exists_uniform_valuation_bound_of_is_algebraic sl bL lm base_bound_of_witness exists_ring_maps_with_nilpotent_images x fa zp
theorem real_bound_of_theta_relations (ch : N.analytic_matrix_condition_17) (cn : finite_scale_index.analytic_on_complex_ball.smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (S : DerivationEmbeddingInvariance) : trace_ratio_polynomial_relation_condition := fun _ m0 ad_cube_apply_eq_ad_apply D _ _ _ h p q =>
  ((PolynomialMethods.U.ProjectivePolynomial.theta_image_and_ideal_locus ch cn lv ad_cube_apply_eq_ad_apply base homogeneous_pullback_vanishing dq m0 (S.C D) h).2.2.2 p q).1
end ArithmeticAlgebra.analytic_on_complex_ball
