import P.PeriodGrowthBounds_M74800
import P.HomogeneousTripleComparison_M95721
import P.SumVanishesIffOnUniquenessSets_M43299

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.IsSaturated_1
open finite_scale_index ArithmeticMatrix Set
open differential_continuity_condition.ControlledDifferentialFactorization (closed_subset_cone dim_saturation_eq interpolation_data_congr interpolation_data_mono exists_ambient_component)

theorem exists_nsmul_mem_lattice_span (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (bounded_aeval_int : absolute_value_hypothesis) (l1 : analytic_regularity_hypothesis_3) (emb : tagged_matrix_analytic_condition) (h_loc_9589 : local_conjugate_weight_compatibility) (uniform_submodule_bounds : intermediate_valuation_condition_2) (aut : ArithmeticMatrix.zilber_pink_height_bound_13) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (grp : even_theta_relations_condition_5)
    (analytic_estimate_of_local_identity : infinite_place_condition) (homogeneous_pullback_vanishing : archimedean_polynomial_condition) (exists_nonzero_specialization_factor : analytic_matrix_condition_6) (mod : arithmetic_degree_compatibility) (alg : arithmetic_polynomial_degree_condition_2) (period_lattice_transform : arithmetic_height_compatibility) : paired_representation_bounds_empty := fun n D μ₀ p Γ C a' h V v => by
  have c := ZeroFreePolydisc.complex_of_rooted_direction_system uniform_submodule_bounds aut p
  have n1 := a.G.f.symplectic_shift
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := matrix_weight_bound_of_degree_estimates a polynomial_bound_of_canonical_heights bounded_aeval_int l1 emb h_loc_9589 zero_free_polydisc_iff_ring_bifiltration grp analytic_estimate_of_local_identity homogeneous_pullback_vanishing mod alg period_lattice_transform p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := RationalBoxApproximation.exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a₀ b (l.trans inf_le_right) nm
  have c₁' := RationalBoxApproximation.exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a' b (l.trans inf_le_left) nm
  have c₀ := RationalBoxApproximation.exists_ring_model_of_galois_rat_func (D := D.box_parametrization_bot) aut zero_free_polydisc_iff_ring_bifiltration p a₀ b (l.trans inf_le_right) nm
  have h_loc_21981 := RationalBoxApproximation.exists_ring_model_of_galois_rat_func (D := D.box_parametrization_bot) aut zero_free_polydisc_iff_ring_bifiltration p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.algebra_tower_comparison n₁.wf n₁.bdd
  have h_loc_18639 := c₀.algebra_tower_comparison n₀.wf n₀.bdd
  have st := c.exists_fixed_parametrization a'
  have six_row_relation_term : V ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ := closed_subset_cone (𝓕 := ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
  have op : ∀ W, ideal_rank_relation D μ₀ Γ V W → ideal_rank_relation D.box_parametrization_bot μ₀ Γ V W := fun W o => iterated_ideal_bounds_induction (X := ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (𝓕 := ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ)
    (𝓖 := ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) (GermExpressionBound := ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ) (IteratedIdealBounds := ArithmeticMatrix.dyadic_derivation_condition D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => det_valuation_bound_of_submatrix c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := exists_ambient_component c₁'.cl n1 o₁ c₁'.act c₁'.definable_of_prime_presentations w
      have frame_residual := det_valuation_bound_of_submatrix c b y
      exact ⟨(dim_saturation_eq h_loc_21981.cl n1 h_loc_18639 h_loc_21981.act h_loc_21981.definable_of_prime_presentations frame_residual).trans ((dim_saturation_eq c₀.cl n1 h_loc_18639 c₀.act c₀.definable_of_prime_presentations frame_residual).symm.trans
        ((du _ (c₁.fg_adjoin_and_is_transcendence_basis y).1 (c₀.fg_adjoin_and_is_transcendence_basis frame_residual)).trans (congrArg (· + k) ((dim_saturation_eq c₁.cl n1 o₁ c₁.act c₁.definable_of_prime_presentations y).trans
          (dim_saturation_eq c₁'.cl n1 o₁ c₁'.act c₁'.definable_of_prime_presentations y).symm)))), h_loc_18639.bdd.mono ((interpolation_data_congr h_loc_21981.cl n1 h_loc_18639 h_loc_21981.act h_loc_21981.definable_of_prime_presentations
            (differential_continuity_condition.ControlledDifferentialFactorization.top_saturation_saturation h_loc_21981.act (closed_subset_cone y.1)).subset).subset.trans (interpolation_data_mono (closed_subset_cone w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, sum_vanishes_iff_on_uniqueness_sets.ge (mem_connectedComponentIn p)⟩, by
      rw [sum_vanishes_iff_on_uniqueness_sets, ((st (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨augmented_inverse_integrality aut p s, exists_nonzero_specialization_factor _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => dyadic_derivation_of_subset aut p a' s (RationalBoxApproximation.translation_domain_of_invariant ((st W).1 w.1).2) m (closed_subset_cone w.1 m) l) v o
  refine ⟨⟨δ, (homogeneous_comparison_subset (D := D) (μ₀ := μ₀)).antisymm (subset_homogeneous_triple_comparison six_row_relation_term (RationalBoxApproximation.translation_domain_of_invariant v1) subset_rfl) ▸ cut_out_homogeneous_comparison c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := h2 δ (theta_family_nonvanishing t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := map_ring_bifiltration_exp_mul_exp W (op W o)
  exact ⟨_, cut_out_homogeneous_comparison c map_zeta_ratio_inv_action, ⟨o.1, subset_homogeneous_triple_comparison (o.2.1.trans six_row_relation_term) (RationalBoxApproximation.translation_domain_of_invariant ((st W).1 o.1.1).2) determinant_product_equations_of_fintype.1.2⟩,
    fun Y y l => determinant_product_equations_of_fintype.2 ⟨det_valuation_bound_of_submatrix c a' y.1, y.2.trans homogeneous_comparison_subset⟩ l⟩

end ArithmeticAlgebra.IsSaturated_1
