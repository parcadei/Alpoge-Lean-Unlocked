import P.ConvexCoordinateChart_M24587
import P.ExistsNsmulMemLatticeSpan_M01299
import P.WeightedIrreducibilityBounds_M19813

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q.FiniteGroupSets
open Set Pointwise PolynomialMethods.B.FiniteRelationWitnesses
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem gram_bound_iff_conjugate_norm_bound (q : NoetherianSetSystem Λ T j C C' S S' K K') (v : C' V) (a : RootCorootAxioms C y) : NumberFieldGenerationBounds C' S' V (permuted_coordinate_valuation_gap Λ y) ↔ NumberFieldGenerationBounds C S V y :=
  ⟨fun o => ⟨a, subset_valuation_closure.trans o.2.1, fun _ b c d => q.defect_eq_dim_sub_of_is_least a ▸ q.defect_eq_dim_sub_of_is_least b ▸ o.2.2 _ (q.sbo b) (q.weight_lt_of_boundary_bound b a.1 c) ((valuation_set_mono d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (valuation_set_mono o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.power_series_map_of_derivations c
      obtain ⟨t, m, l⟩ := q.complexity_select_option a u1.1 (subset_valuation_closure.trans d.1)
      have s := q.root_coroot_axioms_smul (q.t t m) u1
      rw [← smul_mem_valuation_gap (W := u) (q.t t m)] at d e ⊢
      rw [q.defect_eq_dim_sub_of_is_least a, q.defect_eq_dim_sub_of_is_least s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (valuation_set_mono z)⟩ (subset_valuation_closure.trans e)⟩⟩
theorem exists_rescaled_parameter_bounds (q : NoetherianSetSystem Γ T j C C' S S' K K') (q' : NoetherianSetSystem Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, NumberFieldGenerationBounds C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, NumberFieldGenerationBounds C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, permuted_coordinate_valuation_gap Λ Y ⊆ permuted_coordinate_valuation_gap Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm subset_valuation_closure ▸ q'.co (q.block_mem_lie_algebra_iff v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.power_series_map_of_derivations o.1
  refine ⟨(fun γ => permuted_coordinate_valuation_gap Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (gram_bound_iff_conjugate_norm_bound q' v' (q.root_coroot_axioms_smul g a)).2 ((gram_bound_iff_conjugate_norm_bound q v (q.root_coroot_axioms_smul g a)).1 ((smul_mem_valuation_gap (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, subset_valuation_closure (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (smul_mem_valuation_gap g)
end
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PolynomialCoefficientBounds ArithmeticAlgebra.IsSaturated_1
open differential_continuity_condition.ControlledDifferentialFactorization (closed_subset_cone dim_saturation_eq interpolation_data_congr interpolation_data_mono exists_ambient_component)

theorem arithmetic_subgroup_closure (aut : ArithmeticMatrix.zilber_pink_height_bound_13) (sp : analytic_matrix_condition_6) (bounded_polynomial_projection : arithmetic_subgroup_polynomial_family) {n : ℕ} {D : ApproximateRootTranslations n} {μ₀} (p : μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Λ) (b : ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ) (v : is_admissible_matrix.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) V) :
    is_admissible_matrix.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Λ) V ∧ ∀ W, ideal_rank_relation D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, ideal_rank_relation D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : ZeroFreePolydisc.BoundedCoefficientFamily D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => PolynomialSubstitution_15.exists_profile_system aut p, fun _ _ _ => PolynomialSubstitution_15.exists_invertible_basis_change aut p⟩
  have i : ∀ {Γ}, ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ → ∃ i, sta_100 D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i power_growth_estimate_of_le_pow
  obtain ⟨_, ist_101⟩ := i b
  obtain ⟨_, ite_101⟩ := i a
  obtain ⟨P, -, u⟩ := definable_chart_fiber_condition c polynomial_bound_by_sixth_power aut sp bounded_polynomial_projection p i0 ist_101 (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := definable_chart_fiber_condition c polynomial_bound_by_sixth_power aut sp bounded_polynomial_projection p i0 ite_101 (n1.trans inf_le_right)
  let := map_tensor_action_1 n
  exact exists_rescaled_parameter_bounds u q l v

theorem opt (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (bounded_aeval_int : absolute_value_hypothesis) (l1 : analytic_regularity_hypothesis_3) (emb : tagged_matrix_analytic_condition) (h_loc_9589 : local_conjugate_weight_compatibility) (uniform_submodule_bounds : intermediate_valuation_condition_2) (aut : ArithmeticMatrix.zilber_pink_height_bound_13) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (grp : even_theta_relations_condition_5)
    (analytic_estimate_of_local_identity : infinite_place_condition) (homogeneous_pullback_vanishing : archimedean_polynomial_condition) (exists_nonzero_specialization_factor : analytic_matrix_condition_6) (mod : arithmetic_degree_compatibility) (alg : arithmetic_polynomial_degree_condition_2) (period_lattice_transform : arithmetic_height_compatibility) : coordinate_field_polynomial_solution_condition := fun n D μ₀ p Λ' Γ V le a'' a' v => by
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
  have h := arithmetic_subgroup_closure aut exists_nonzero_specialization_factor (polynomial_condition_of_exp_action a.b.admissible_submodule_condition_1 bounded_aeval_int emb grp homogeneous_pullback_vanishing aut zero_free_polydisc_iff_ring_bifiltration) (D := D.box_parametrization_bot) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end ArithmeticAlgebra.Q.FiniteGroupSets
