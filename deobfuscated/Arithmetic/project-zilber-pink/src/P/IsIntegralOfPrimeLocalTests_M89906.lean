import P.ValueDirectSumGeLogCard_M02817
import P.ExistsRingMapsWithNilpotentImages_M78705
import P.RelationClosureSubset_M75322
import P.ExistsComplexLatticeRealization_M51579
import P.HypersurfacePolynomialBound_M28192

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MultivariatePolynomialRelations
open Matrix Complex SiegelGeometry Filter Topology Metric MvPolynomial is_admissible_matrix.N
open differentiable_function_integral_estimate (witt_coordinate_lift_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev transform_bivariate (n : ℕ) := (power_series_order_ideal n × power_series_order_ideal n) × power_series_order_ideal n × power_series_order_ideal n
def box (n Y : ℕ) : Finset (transform_bivariate n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def prime_quotient_substitution_relations (H : transform_bivariate (g + r) → ℤ) : Set (WittCoordinateLift (g + r)) := {T ∈ theta_coordinate_value_pow_four_transform g r | transfer_invariant_valuation_predicate T ∈ exists_limit_polynomial_system fun x => (H x : ℂ)}
def matrix_growth_condition (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, witt_coordinate_lift_condition T → SmallRangeSequence 𝔥 T → PolynomialExpressionBound 𝔥 N →
  ∃ h : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → upper_half_plane_relation (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    exists_uniform_bound_of_small_sq_integral 𝔥 = Submodule.span ℂ (Set.range fun k => toC (exists_derivation_over_algebraic_extension (h k)))
def polynomial_degree_condition_137 (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (WittCoordinateLift (g + r))) (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ double_block_equiv (g + r)) ℂ), (∀ k, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, witt_coordinate_lift_condition p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (zpow_mul_mem_padic_int_iff p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → WittCoordinateLift (g + r), witt_curve_condition_1 T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (zpow_mul_mem_padic_int_iff (T t))) (Q l) = 0
theorem exists_block_matrix_of_scale_conditions (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) : is_admissible_matrix.B.BlockMatrixModel :=
  ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, G.f.siegel_integral_data, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20, b.integral_polynomial_condition_33, b.hB1, b.admissible_rational_data⟩

section
variable (D : dist_le_of_observable_family_close g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : FilteredRationalSection g r M 𝔲)
def projection_inverse_identities : Set (WittCoordinateLift (g + r)) := {T ∈ Z.Pol_101 ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem matrix_reindex_sum_comm : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ) (u : β' → MvPolynomial (is_admissible_complex_matrix g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ projection_inverse_identities D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, is_admissible_matrix.C.eval_monomial_eq_coeff_mul, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨⟨⟨hT, fun i => ⟨le_one_sub_inv_mul i, iterate_two_pow_le_ack i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, le_one_sub_inv_mul⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun le_one_sub_inv_mul i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem exists_polynomial_family_of_degree_bound (X : is_admissible_matrix.B.BlockMatrixModel) (hM : 0 < M) (h2 : 2 ∣ M) {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ) (u : β' → MvPolynomial (is_admissible_complex_matrix g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ arithmeticAction_1 γ.1 T ∈ projection_inverse_identities D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := matrix_reindex_sum_comm D c₀ j s Z d1 d2
  choose n n1 power_growth_estimate_of_le_pow using a1
  choose m dot_product_singleton_words using a2
  choose f' evr_100 blm_100 using fun k => X.exists_homogeneous_polynomial_representative hM h2 h (power_growth_estimate_of_le_pow k)
  choose u' _ def_100 using fun k => X.exists_homogeneous_polynomial_representative hM h2 h (dot_product_singleton_words k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, evr_100 k⟩, fun T hT => (and_congr (forall_congr' fun k => blm_100 k T hT)
    (forall_congr' fun k => (def_100 k T hT).not)).trans (a3 _ (X.matrix_action_mem_of_maps_le h hT))⟩
variable {D c₀ j s Z}
theorem mem_projection_of_elimination {T T' : WittCoordinateLift (g + r)} (h : T ∈ projection_inverse_identities D c₀ j s Z) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) (p : HomogeneousEliminationData (co M T) (co M T')) :
    T' ∈ projection_inverse_identities D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := matrix_reindex_sum_comm D c₀ j s Z d1 d2
  obtain ⟨evr_100, blm_100⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (vanishes_iff_of_homogeneous_elimination (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (evr_100 k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (vanishes_iff_of_homogeneous_elimination (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (blm_100 k)
theorem countable_projection_fiber (b : ComplexMatrixHypotheses) {c : ℝ} {𝒯} (hg : Num_100 g M c 𝒯) {S : Set (WittCoordinateLift (g + r))}
    (hc : (F.exists_intermediate_field_with_indep_generators D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ projection_inverse_identities D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ projection_inverse_identities D c₀ j s Z | F.exists_intermediate_field_with_indep_generators D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.exists_intermediate_field_with_indep_generators D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ projection_inverse_identities D c₀ j s Z | F.exists_intermediate_field_with_indep_generators D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := GermExpressionBound (g + r))).image2 ((b.matrix_admissibility g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => arithmeticAction_1 γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, evr_100, T', blm_100, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul, dist_le_of_observable_family_close.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨blm_100, (mem_projection_of_elimination d1 d2 a2 blm_100.1
    (polarization_symm ((((b.adm_100 g r M c 𝒯 hg).mem _).1 evr_100).2 T' blm_100.1))).1.2⟩, rfl⟩
end

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯)
  {e N : ℕ} (ms : matrix_growth_condition g r e) {Γ : Finset (GermExpressionBound (g + r))} (hΓ : ∀ γ, laurent_series_compatible γ → ∃ γ' ∈ Γ, laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ iterated_ratio_analytic_criterion g r M)
  (D : dist_le_of_observable_family_close g r M 𝔲)
include G l b weighted_product_pos_and_bound hg ms hΓ
theorem isi_100 {S : Set (WittCoordinateLift (g + r))} (h : D.BoundedCoefficientFamily S N) {q : WittCoordinateLift (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    laurent_series_compatible δ ∧ witt_coordinate_lift_condition y ∧ y ∈ prime_quotient_substitution_relations H ∧ BlockNormalFormConditions Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (exists_limit_polynomial_system fun x => (H x : ℂ)) ∧
      HomogeneousEliminationData (co M q) (co M (arithmeticAction_1 δ⁻¹.1 y)) ∧ S = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (arithmeticAction_1 δ⁻¹.1 '' prime_quotient_substitution_relations H) := by
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.mem_auxiliary_sequence_of_small_range.1 hx
  rw [← a₀.chart_fiber_eq a]
  obtain ⟨γ, hγ, red⟩ := is_admissible_matrix.period_coordinate_list.hypersurface_polynomial_bound G.f.matrix_nondegenerate l.scalar_field_condition l.group_field_condition l.continuous_group_condition weighted_product_pos_and_bound a.1
  obtain ⟨h_arg_9587, exists_alg_equiv_of_fixed_values⟩ := exists_rational_local_matrix_data G γ 𝔥
  obtain ⟨t1, -, t⟩ := transfer_lie_bounds G l hγ exists_alg_equiv_of_fixed_values
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : exists_limit_polynomial_system (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = exists_uniform_bound_of_small_sq_integral h_arg_9587 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have mollify_support_and_fderiv : prime_quotient_substitution_relations (fun x => h x.1 x.2.1 x.2.2) = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔥 x := by
    rw [(t x a.1).2.2.1, prime_quotient_substitution_relations, dt]
    exact Set.ext fun y => ⟨fun b => a'.mem_auxiliary_sequence_of_small_range.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.mem_auxiliary_sequence_of_small_range.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), arithmeticAction_1 γ.1 x, i, red, mollify_support_and_fderiv.ge ⟨x, mem_analytic_sequence_of_transform _ a.1, rfl⟩, dt ▸ block_normal_form_of_small_range l _ a', ?_, ?_⟩
  · rw [← matrix_mul_action_eq_comp_apply G l hγ (admissible_inv l i) a.1]
    exact is_admissible_matrix.C.div_eq_of_homogeneous_elimination_1 (polarization_symm (((combine_algebra_blocks.mem _).1 e1).2 x a.1)) (((combine_algebra_blocks.mem _).1 m).2 x a.1)
  · rw [mollify_support_and_fderiv, Set.image_image, Set.image_congr fun y (h : y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 x) => (matrix_mul_action_eq_comp_apply G l hγ (admissible_inv l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (is_admissible_matrix.C.relation_closure_subset G l (fun _ h => h.1) ?_) (is_admissible_matrix.C.relation_closure_subset G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (inverse_action_action G l (germ_computable_of_mem l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, matrix_action_mem_of_maps_le G l (germ_computable_of_mem l m) hy.1]

theorem bounded_family_card_le (N : ℕ) : {S | D.is_subalgebra_orbit_image S ∧ D.BoundedCoefficientFamily S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (arithmeticAction_1 x.1⁻¹.1 '' prime_quotient_substitution_relations x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := isi_100 G l b weighted_product_pos_and_bound hg ms hΓ D h.2 (e.ge (mem_orbit_closure_of_mem _ (mem_analytic_sequence_of_transform _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem bounded_family_coordinate_estimate {δ K w : ℕ} (lie_102 : polynomial_degree_condition_137 g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (WittCoordinateLift (g + r))} (cl : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family S) (h : D.BoundedCoefficientFamily S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.exists_intermediate_field_with_indep_generators D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (WittCoordinateLift (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, HomogeneousEliminationData (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using is_admissible_matrix.C.mem_polynomial_atlas_of_nonzero (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (map_zeta_ratio_inv_action o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := is_admissible_matrix.C.exists_common_degree D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, laurent_series_compatible γ ∧ witt_coordinate_lift_condition y ∧ y ∈ prime_quotient_substitution_relations H ∧
      BlockNormalFormConditions Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (exists_limit_polynomial_system fun x => (H x : ℂ)) ∧ S = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (arithmeticAction_1 γ⁻¹.1 '' prime_quotient_substitution_relations H) ∧
      arithmeticAction_1 γ⁻¹.1 y ∈ projection_inverse_identities D c₀ j s (Z o) ∧ HomogeneousEliminationData (D.θ p) (D.θ (arithmeticAction_1 γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := closed_subset cl a1
    choose o ho using (combine_algebra_blocks.off p m).2
    obtain ⟨def_100, -, -, _, -, par_102⟩ := (b.matrix_admissibility g r M c 𝒯 hg 𝔲 D).2 _ p (determinant_product_equations_of_fintype o p m ho)
    obtain ⟨-, -, -, power_growth_estimate_of_le_pow⟩ := ((l.module_condition_1 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, power_growth_estimate_of_le_pow.ge ⟨_, (par_102.self_of_nhdsWithin m).1, rfl⟩, (par_102.self_of_nhdsWithin m).2⟩
    have matrix_bound_of_auxiliary_estimates : HomogeneousEliminationData (D.θ p) (D.θ q) := (D.sep p m q bracket_quadratic_form_le.1).2 (mem_orbit_closure_of_mem _ bracket_quadratic_form_le)
    obtain ⟨γ, hγ, H, hH, y, i, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := isi_100 G l b weighted_product_pos_and_bound hg ms hΓ D h (mem_of_closed_of_elimination cl a1 bracket_quadratic_form_le.1 matrix_bound_of_auxiliary_estimates)
    refine ⟨o, γ, hγ, H, hH, y, i, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, h_loc_9460, mem_projection_of_elimination d1 (d2 o) ⟨⟨def_100 bracket_quadratic_form_le, definable_formula_exists_arrays⟩, ?_⟩ (matrix_action_mem_of_maps_le G l (admissible_inv l i) mixed_anticommutator_eq_scaled_delta.1) distinguished_value_2,
      is_admissible_matrix.C.div_eq_of_homogeneous_elimination_1 matrix_bound_of_auxiliary_estimates (is_admissible_matrix.C.compatible_images_preserve_relation hn distinguished_value_2)⟩
    obtain ⟨t, t0, e⟩ := matrix_bound_of_auxiliary_estimates
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.exists_intermediate_field_with_indep_generators, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ shifted_commutator_sandwich_eq_zero H mul_106 y ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le differential_generating_system_seven differential_generating_system_2 differential_generating_system using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := analytic_index_space r → FiniteRelationWitnesses g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨shifted_commutator_sandwich_eq_zero p, mul_106 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := card_orthogonal_set_le p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := exists_polynomial_family_of_degree_bound D c₀ j s (Z (o p₁)) d1 (d2 _) (exists_block_matrix_of_scale_conditions G l b) hg.field_tower_polynomial_criterion.1
    (dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1) (admissible_inv l (ad_mul_vec_eq_inclusion_mul_ad_mul_projection p₁))
  have map_ring_bifiltration_exp_mul_exp := fun p hp => (f2 _ (scaled_product_le_scaled_sq p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact differential_generating_system_2 p)
  obtain ⟨_, a, T, t1, t2, ⟨t, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, valuation_of_lie_reduction_1⟩ := lie_102 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (bracket_quadratic_form_le P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨scaled_product_le_scaled_sq p, (map_ring_bifiltration_exp_mul_exp p hp).1,
      fun d P => (definable_formula_exists_arrays d _ (scaled_product_le_scaled_sq p).1).2 (by rw [← (hU p hp).2.2]; exact (connected_invariant_open_comparison p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (is_admissible_matrix.C.div_eq_of_homogeneous_elimination_1 (differential_generating_system p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact polarization_symm (differential_generating_system p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine integral_base_of_positive_level ((constant_on_ball_of_countable_germ t1.1 ((countable_projection_fiber d1 (d2 (o p₁)) b hg hc).image (arithmeticAction_1 (γ p₁).1)) ?_ t matrix_submodule_bound_combined).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (differentiable_germ_eval (differentiable_coordinate_germ b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (map_ring_bifiltration_exp_mul_exp p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, le_one_sub_inv_mul⟩ := valuation_of_lie_reduction_1 t a1
  have := inverse_action_action G l (admissible_inv l (ad_mul_vec_eq_inclusion_mul_ad_mul_projection p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(differential_generating_system_seven p₁).ge (mem_orbit_closure_of_mem _ ⟨_, ⟨m, (definable_formula_exists_arrays d _ m).1 fun P h => le_one_sub_inv_mul ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end is_admissible_matrix.MultivariatePolynomialRelations
