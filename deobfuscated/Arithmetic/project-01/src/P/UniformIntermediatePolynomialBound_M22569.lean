import P.EvenThetaRootOfUnityWitnesses_M56085
import P.CompatibleLevelOperators_M37679
import P.HomogeneousDescentOfRatioGeneration_M73307

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.SubmoduleFiltration
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
theorem uniform_intermediate_polynomial_bound : UniformBounds_1.intermediate_field_polynomial_condition_34 := by
  intro exists_homogeneous_of_bounded_polynomial finite_bound_of_analytic_condition fin intermediate_valuation_condition_holds_4 uniform_submodule_bounds submodule_bound_of_uniform_bounds polynomial_estimate_of_nonneg cont_diff_at_transformed_operator submodule_bound_of_valuation_extension Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset sys W hW
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  obtain ⟨m₀, m0, n, s, s0, hs, integral_and_residue_independent⟩ := homogeneous_descent_of_ratio_generation intermediate_valuation_condition_holds_4 exists_map_of_commuting_action sys.exi_138
  obtain ⟨M, a, c, x, θ, yx, top, exists_theta_ne_zero, a0, c0, hx, ld⟩ := submodule_bound_of_uniform_bounds Ω R τ κ t y D μ h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset sys W hW m₀ m0 n s s0 (fun i => (hs i).2) integral_and_residue_independent
  obtain ⟨h_mem_747, wK⟩ := differential_bound_of_chart_power intermediate_valuation_condition_holds_4 exists_map_of_commuting_action finite_bound_of_analytic_condition m0 hs hx yx
  replace h_mem_747 := h_mem_747 a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld h_mem_747 m1
  obtain ⟨mem_succ_of_bounded_iteration, x', hx'⟩ := sys.fin
  obtain ⟨V, definable_iterate_growth_bounds, hV⟩ := exists_fg_parametrization_submodule intermediate_valuation_condition_holds_4 exists_map_of_commuting_action fin hx' m
  have definable_relation_of_terms := h_loc_11233.trans exists_map_of_commuting_action.fg
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_loc_11233 τ t tb).1
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial base_field R definable_relation_of_terms _ _ (is_transcendence_basis_tower tb exists_map_of_commuting_action.tb)).1
  obtain ⟨c', d, d0, hc⟩ := uniform_submodule_bounds Ω R M x θ exists_theta_ne_zero (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.exists_valuation_adapted_coordinates f' c).1 a).symm⟩) definable_iterate_growth_bounds
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, transform_generated_degree⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) transform_generated_degree
  have wei_121 : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have h_le_1844 : ∀ i ≤ ρ, ∀ g ∈ K i, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ derivation_order_condition D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (wei_121 i) g (hK i h p)
  generalize m₀ * c * q = N at ld wei_121 h_le_1844
  have complex_function_space : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((coordinate_chart_fg x).pow _)).of_le (hK i h)
  have vanishing_of_monomial_relations := polynomial_estimate_of_nonneg Ω R τ κ t y D μ h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset sys W hW m m1 N ρ V K definable_iterate_growth_bounds hV fun i h => ⟨complex_function_space i h, fun g p => (h_le_1844 i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer w (fun _ => 1) g ∧ derivation_order_condition D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), map_aeval_eq_zero_of_ker_le Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, embedding_family_condition base_field Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, embedding_representation_bound base_field μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.leading_exponent w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (coordinate_chart_fg s)).mul ((coordinate_chart_fg x).pow _)) h_mem_747
  choose h_loc_24946 augmented_witt_coordinate h_loc_12618 preserves_sum_symplectic_forms extend_matrix_subspace hK' using fun i : Fin (ρ + 1) => init _ (wei_121 i) _ (complex_function_space i i.is_le) (h_le_1844 i i.is_le)
  have h_loc_6950 : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s * map_aeval_eq_zero_of_ker_le Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ map_aeval_eq_zero_of_ker_le Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ map_aeval_eq_zero_of_ker_le Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s * map_aeval_eq_zero_of_ker_le Ω x ^ a = E at ld s₀ h_mem_747 h_loc_6950
  have restricted_exponent_type : E ≤ V := fun g p => (hV g).2 (h_mem_747 g p).1
  have inverse_matrix_relations : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (h_loc_6950 _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a exists_theta_ne_zero))
  have decode_assignment : ideal_set_condition Ω (E : Set R) := top_unique (integral_and_residue_independent.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, h_loc_6950 g p, _, h_loc_6950 g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a exists_theta_ne_zero)).symm⟩))
  have ev := cont_diff_at_transformed_operator Ω R τ κ t y D μ h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset sys W hW m m1 N ρ E V K D' f' definable_iterate_growth_bounds ρV restricted_exponent_type ch vanishing_of_monomial_relations ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (augmented_witt_coordinate i))).fin_param
  have := h_loc_11233.weierstrass_invariants_and_torsion_mem
  have := definable_relation_of_terms.weierstrass_invariants_and_torsion_mem
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, CompatibleLevelOperators W t y m N ρ E V K p G) → CompatibleLevelOperators W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, CompatibleLevelOperators W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨restricted_exponent_type a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨restricted_exponent_type a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG exists_ring_maps_with_nilpotent_images using key
  have ex : ∀ᶠ p in InseparableResidueComparison, p % m = 1 → CompatibleLevelOperators W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W hW Ω R).1, (ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W hW base_field R).1, (ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 W hW R R).2 _ _ D' f'.exists_fraction_of_adjoin_eq, ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.eventually_prime,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp eta_100 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W base_field p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (eta_100.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact exists_ring_maps_with_nilpotent_images p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, definable_iterate_growth_bounds, inverse_matrix_relations, restricted_exponent_type, decode_assignment, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  have determinant_product_equations_of_pos := submodule_bound_of_valuation_extension Ω R τ κ t y D μ h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset sys W hW I L ι exists_uniform_valuation_bound_of_is_algebraic V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, embedding_representation_bound base_field μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule base_field L, U.FG ∧ span Ω U = ∏ i, (map_aeval_eq_zero_of_ker_le Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, embedding_representation_bound base_field μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (span_products_eq_product_spans ι g), fun f q => embedding_representation_bound_span intermediate_valuation_condition_holds_4 (forall_mem_range.2 fun J => growth_subalgebra_mono (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι exists_uniform_valuation_bound_of_is_algebraic)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule base_field L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, embedding_representation_bound base_field μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (augmented_witt_coordinate i)) _).trans subset_union_right) (q L ι exists_uniform_valuation_bound_of_is_algebraic)
      exact ⟨U, fun _ => ⟨complex_function_space i h, u1, by rw [mem_subfield_of_algebraic_sequence, extend_matrix_subspace], c, triple_sub_one_mul_eq_zero⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 h_loc_5357 using this
  have it : ∀ a, ∃ M : Submodule base_field L, M.FG ∧ (∀ g ∈ M, embedding_representation_bound base_field μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      IntegralMatrixHypotheses W t y m N fun p _ C J => ∀ F n, IteratedIdealBounds W y ρ E V K p C J F n → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨growth_subalgebra_mono (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono restricted_exponent_type) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(determinant_product_equations_of_pos M₀ definable_iterate_growth_bounds a1).1 E restricted_exponent_type a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (determinant_product_equations_of_pos M definable_iterate_growth_bounds u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) vanishing_of_monomial_relations h_loc_5357 mem_subfield_of_algebraic_sequence
      refine ⟨M', v1, fun g q => ⟨growth_subalgebra_mono (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [triple_sub_one_mul_eq_zero, v3] with p h h' _ C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses F n q
      exact h' C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses F n q)
  obtain ⟨M, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨growth_subalgebra_mono (mem_subfield_of_algebraic_sequence g q).1 (by omega) subset_rfl, (mem_subfield_of_algebraic_sequence g q).2⟩, ?_⟩
  filter_upwards [triple_sub_one_mul_eq_zero, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, curve_point_vanishing_of_fiber_hypotheses, q, h_loc_16674⟩ := h' pm
  rw [h_loc_16674, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses F n q
end UniformBounds_1.SubmoduleFiltration
