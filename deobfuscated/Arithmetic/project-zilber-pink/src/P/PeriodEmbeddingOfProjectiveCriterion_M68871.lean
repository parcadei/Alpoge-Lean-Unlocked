import P.BlockDiagonalAdjoint_M91164
import P.ExistsRightInverseMinorBound_M71747
import P.SumEqSingleOfEqNeutral_M32620
import P.IsAlgebraicOfSubset_M72093

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.period_block_projection.wit_100
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate is_admissible_matrix.C is_admissible_matrix.period_block_projection.PositiveCartanMatrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem polynomial_over_rename {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := spec_stalk_over_iff.1 h
  spec_stalk_over_iff.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem complex_point_set_mono_1 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.complex_point_set θ K ⊆ F.complex_point_set θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, polynomial_over_rename b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem algebraic_adjoin_embedding_bound {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem mem_fixed_field_iff_fixed_by_ker {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ exists_bounded_conjugate_fields K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem comparison_of_ratio_inclusion {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    coordinate_field_relation_1 K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, mem_fixed_field_iff_fixed_by_ker K x d₀ d⟩ : exists_bounded_conjugate_fields K x)

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses)
include l in
theorem doubled_bot_le (𝔥 : Lie (g + r)) : bounded_doubled_coordinates g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) (0 : is_projective_tensor_power g r ℚ) 0 = 0 by simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]]
  exact 𝔥.zero_mem

include G l k b
theorem period_embedding_of_projective_criterion : theta_matrix_compatibility := by
  intro good alg pr g M lv
  have height_succ_le_pow_two := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M height_succ_le_pow_two).good
  have key : ∀ r, ∃ D : dist_le_of_observable_family_close g r M ⊥, (∀ K : Subfield ℂ, F.complex_point_set (co M) K = F.complex_point_set D.θ K) ∧
      ∀ K, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, exi_111 K (D.θ T) = exi_111 K (co M T) := fun r => by
    obtain ⟨h_arg_14064, md'⟩ := (b.finite_index_condition_24 g r M _ _ hg).1
    have combine_algebra_blocks := b.adm_100 g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting l.module_condition_1 combine_algebra_blocks md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (complex_point_set_mono_1 _ d' K).antisymm (complex_point_set_mono_1 _ d K), fun K T t =>
      (rank_le_of_algebraic_relation k.hRK (coeff_ne_zero_of_det_transform combine_algebra_blocks t) (D.eval_ne_zero_iff_eventually t) (comparison_of_ratio_inclusion fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (rank_le_of_algebraic_relation k.hRK (D.eval_ne_zero_iff_eventually t) (coeff_ne_zero_of_det_transform combine_algebra_blocks t) (comparison_of_ratio_inclusion fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.NaturalScalarFamilyCondition := alg g M height_succ_le_pow_two r ⊥ D
    have s : D.is_subalgebra_orbit_image _ := ⟨𝔥, T, a, doubled_bot_le l 𝔥, rfl⟩
    have e1 : F.exists_valuation_comparison_family (co M) = D.exists_valuation_comparison_family := e ⊤
    rw [valuation_tuple_equivalent, mollify_support_and_fderiv, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (doubled_bot_le l 𝔥), dist_le_of_observable_family_close.orbit_image_closed G al.1 s⟩
  · obtain ⟨D, e, eval_append_rename_right⟩ := key r
    have al : D.NaturalScalarFamilyCondition := alg g M height_succ_le_pow_two r ⊥ D
    have e1 : F.exists_valuation_comparison_family (co M) = D.exists_valuation_comparison_family := e ⊤
    have e2 : exists_equivariant_coordinate_algebra M K p = D.exists_column_choice_for_det_product K p := by rw [exists_equivariant_coordinate_algebra, F.exists_column_choice_for_det_product, e]; rfl
    have spe_100 := dist_le_of_observable_family_close.finrank_eq_lift_bound l al hp
    rw [finrank_bot, add_zero, witt_lie_lift, sup_eq_left.2 (doubled_bot_le l _)] at spe_100
    obtain ⟨d0, q, -⟩ := b.group_admissibility g r M _ _ hg ⊥ D
    simp only [valuation_tuple_equivalent, mollify_support_and_fderiv, transfer_definable_iff_from_distinguished_model, e1, e2, sd, ← spe_100, ← eval_append_rename_right K p hp]
    exact ⟨((G.f.binary_polynomial_1 _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have combine_algebra_blocks := b.adm_100 g r M _ _ hg
    obtain ⟨𝔮, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exi_138 l a
    obtain ⟨h_arg_4013, admissible_subobject, -, sl, -⟩ := l.special_linear g r 𝔮 𝔥 ⊥ T s1 s2 mul_vec_eq_zero_of_det_ne_zero (doubled_bot_le l 𝔥)
    obtain ⟨a', w, determinant_product_equations_of_pos, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 h_arg_4013 admissible_subobject T a' sl s1 w determinant_product_equations_of_pos).2
    have r1 := finrank_add_one_of_cyclic_ker G l k b.hB1 combine_algebra_blocks a b.analytic_polynomial_condition_13 hg sl (doubled_bot_le l 𝔥) s1 w determinant_product_equations_of_pos h1 h2
    have submodule_size_bound := countable_conjugate_fields_1 F.Alg_100 (co M a')
    refine ⟨{h ∈ F.exists_valuation_comparison_family (co M) | ∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨matrix_action_mem_of_maps_le G l (germ_computable_of_mem l hγ) hy.1, fun h m => (vanishes_iff_of_homogeneous_elimination m.1 (((combine_algebra_blocks.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := filtration_polynomial_data G l k b.hB1 combine_algebra_blocks a _ r1 _ (combine_algebra_blocks.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := combine_algebra_blocks.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem polynomial_criterion_of_local_basis (block_diagonal_adjoint : local_basis_condition) : polynomial_sum_rank_comparison := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.field_tower_polynomial_criterion.1
    obtain ⟨ι, hι⟩ := (block_diagonal_adjoint g r 0 M).2 M' M0 d
    have combine_algebra_blocks := b.adm_100 g r M _ _ L.good
    refine (G.f.siegel_algebra_condition_1 _ (countable_conjugate_fields_1 F.Alg_100 (co M T))).2.1 _ ((Set.countable_range fun γ : GermExpressionBound (g + r) =>
      co M' (arithmeticAction_1 γ.1 T) c / co M' (arithmeticAction_1 γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.analytic_polynomial_condition_13 g r M' M0 L'.good.exists_independent_descent σ
      (fx _ (le_sup_left (a := F.Alg_100) (exp_inv_twice_square_mem_algebraic_numbers M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (coeff_ne_zero_of_det_transform combine_algebra_blocks t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := combine_algebra_blocks.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (mem_fixed_field_iff_fixed_by_ker F.Alg_100 (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (homogeneous_coordinate_ratios p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, exists_injective_matrix_extension⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.adm_100 g₁ r₁ M _ _ L₁.good
    have m := b.adm_100 g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 mem_subfield_of_algebraic_sequence using fun x => exists_injective_matrix_extension x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => exists_injective_matrix_extension (none, c₁) x (Or.inl rfl)
    have z : co M (polynomial_sum_bound s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, mem_subfield_of_algebraic_sequence, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (coeff_ne_zero_of_det_transform m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (coeff_ne_zero_of_det_transform m₁ hs)).2.2.1).1 (comparison_of_ratio_inclusion fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, mem_subfield_of_algebraic_sequence, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := rank_le_of_algebraic_relation k.hRK (K := exists_bounded_conjugate_fields K (co M s)) z (coeff_ne_zero_of_det_transform m t) (comparison_of_ratio_inclusion fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem countable_lie (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (upper_half_plane_relation n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (upper_half_plane_relation n ℚ) => Submodule.span ℚ (s : Set (upper_half_plane_relation n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : local_basis_condition) (fb : continuous_derivative_condition_16) (norm_bound_operator_action : polynomial_sum_rank_comparison) : polynomial_identity_condition_5 := by
  intro g r j M M' V K c₀ I n p L exists_bounded_analytic_order L' h_le_3440 d hV submodule_size_bound h_loc_19056 is_adic_complete_span_singleton hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => h_le_3440 i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.field_tower_polynomial_criterion.1 d
    have combine_algebra_blocks := b.adm_100 g r M _ _ L.good
    have mb' := b.adm_100 g r M' _ _ L'.good
    obtain ⟨𝒯, local_congruence_of_intertwining⟩ := (b.finite_index_condition_24 g r M _ _ L.good).1
    obtain ⟨h_arg_14064, exists_projective_image_data⟩ := (b.finite_index_condition_24 g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, power_growth_estimate_of_le_pow⟩ := G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1
    have sV : V ⊆ theta_coordinate_value_pow_four_transform g r := by
      obtain ⟨_, -, rfl⟩ := is_adic_complete_span_singleton
      exact fun _ h => h.1
    have base_bound_of_witness := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, eval_sum_smul_basis⟩ := hπ (Fin.init p) fun i => base_bound_of_witness _
    show _ ≤ sd (polynomial_sum_bound (block_diagonal_adjoint j (Fin.init p)) (p (Fin.last j)))
    generalize block_diagonal_adjoint j (Fin.init p) = s at hs eval_sum_smul_basis i0
    let y : Fin (j + 1) → Fin (mollify_support_and_fderiv M V) → ℂ := fun i a => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (mollify_support_and_fderiv M V) => y x.1.castSucc x.2)).toSubfield
    have cyclotomic_lifting_and_integral_generator : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ PolynomialMatrix_4.differential_coordinate_value.countable_algebraic_closure_1 F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ PolynomialMatrix_4.differential_coordinate_value.is_alg_closed_relative_closure_1 F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, cyclotomic_lifting_and_integral_generator h⟩ : F₀)
    have ist_101 : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine PolynomialMatrix_4.differential_coordinate_value.mem_algebraic_closure_of_dependent (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, cyclotomic_lifting_and_integral_generator h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := coeff_ne_zero_of_det_transform combine_algebra_blocks (base_bound_of_witness i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K h_loc_19056 _ (base_bound_of_witness _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (point_closure_subset_closed is_adic_complete_span_singleton (hp _).1))) (Nat.not_succ_le_self _)
    have dot_product_singleton_words : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [eval_sum_smul_basis, eval_sum_smul_basis, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => mem_of_is_algebraic (algebraic_adjoin_embedding_bound (sup_le (algebraic_closure_le_factor_field K₁) (Subfield.closure_le.2 ?_))
        (norm_bound_operator_action.1 g r M M' L L' d _ (base_bound_of_witness i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := base_bound_of_witness (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : mollify_support_and_fderiv M V ≤ exi_111 K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (coeff_ne_zero_of_det_transform combine_algebra_blocks t) (coeff_ne_zero_of_det_transform combine_algebra_blocks t)).1 c₀ (hp _).2 _).2 ⟨I, ist_101⟩).trans
        (rank_le_of_algebraic_relation k.hRK (coeff_ne_zero_of_det_transform mb' t) (coeff_ne_zero_of_det_transform combine_algebra_blocks t) (comparison_of_ratio_inclusion fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) {T' | SmallRangeSequence 𝔥 (polynomial_sum_bound s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) (Z 𝔥) →
        F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) (Z 𝔥)
      · exact ((G.f.level_subgroup_1 _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := countable_lie (g * j + g + (r * j + r))
    obtain ⟨K', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_countable_algebraic_closure K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.binary_polynomial_1 _ _ _ _ _ exists_projective_image_data).1 _ K' mixed_anticommutator_eq_scaled_delta ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    have matrix_submodule_bound_combined : T' ∈ V := point_closure_subset_closed (closed_mono_coefficients k₁ is_adic_complete_span_singleton) tV ⟨t1.1, fun f h => t1.2 f (complex_point_set_mono_1 ι hι K₁ h)⟩
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := L.gen r K' scaled_product_le_scaled_sq T' t1.1
    have r2 : mollify_support_and_fderiv M V ≤ mollify_support_and_fderiv M (exists_equivariant_coordinate_algebra M K' T') := by
      rw [determinant_product_equations_of_fintype]
      refine r1.trans (y2.ge.trans (((G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ exists_projective_image_data).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' scaled_product_le_scaled_sq T' t1.1).2.1.le.trans (rank_le_of_algebraic_relation k.hRK (coeff_ne_zero_of_det_transform combine_algebra_blocks t1.1) (coeff_ne_zero_of_det_transform mb' t1.1) fun c c' =>
          algebraic_adjoin_embedding_bound (sup_le_sup_right (algebraic_closure_le_factor_field K') _) (norm_bound_operator_action.1 g r M M' L L' d _ t1.1 c c')))))
    have polynomial_eval_at_point : exists_equivariant_coordinate_algebra M K' T' = V := by_contra fun h => absurd ((power_growth_estimate_of_le_pow _ map_zeta_ratio_inv_action).2 V hV
      ((point_closure_subset_closed (closed_mono_coefficients (k₁.trans shifted_commutator_sandwich_eq_zero) is_adic_complete_span_singleton) matrix_submodule_bound_combined).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := fb _ _ g r s hs T' t1.1
    have lie_bracket_matrix_intertwine := hn 𝔨 T' f1 (polynomial_eval_at_point.superset.trans (point_closure_subset_closed (K := K') (by
      rw [f2]
      exact closed_mono_coefficients (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans mul_106))
        (hu _ (by have := exists_bounded_analytic_order r 𝔨 T' f1; rwa [f2] at this))) (mem_orbit_closure_of_mem _ (mem_analytic_sequence_of_transform _ t1.1))))
    have bounded_rename_monomial_mul_var : ∀ {x : WittCoordinateLift (g + r)}, x ∈ theta_coordinate_value_pow_four_transform g r → polynomial_sum_bound s x ∈ theta_coordinate_value_pow_four_transform (g * j + g) (r * j + r) := fun h =>
      ((l.analytic_continuity_1 _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : SeparatingLevelCoordinates (g * j + g) M' := h_le_3440 (j + 1) le_rfl
    have ad := ((l.module_condition_1 _ _).2.2 _ (bounded_rename_monomial_mul_var t)).1
    obtain ⟨-, twm_100, analytic_tensor_entry⟩ := L2.exists_nonzero_specialization_factor _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (coeff_ne_zero_of_det_transform (b.adm_100 _ _ M' _ _ (h_le_3440 j (Nat.le_succ j)).good) hs)
    have invariant_period_coefficient := point_closure_subset_closed analytic_tensor_entry (mem_orbit_closure_of_mem _ (mem_analytic_sequence_of_transform _ (bounded_rename_monomial_mul_var t))) (show polynomial_sum_bound s T' ∈ _ from ⟨bounded_rename_monomial_mul_var t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ theta_coordinate_value_pow_four_transform g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (polynomial_sum_bound s x)) P := fun x h => by
        rw [eval_bind_2, ← homogeneous_ideal_vanishes_smul h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        over_bind (fun a => algebraic_closure_le_factor_field K₁ (h2 a)) _ fun i => (constant_over_subfield (dot_product_singleton_words _ _)).mul (variable_over_subfield _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have h_le_6298 := (L2.gen _ F.Alg_100 inferInstance _ (bounded_rename_monomial_mul_var t1.1)).2.2 {polynomial_sum_bound s T'} rfl
      (Set.singleton_subset_iff.2 (mem_own_fiber _ _ (bounded_rename_monomial_mul_var t1.1)))
    have exponent_table := Nat.sInf_le (s := {m | ∃ S, IndexedLocus M' S ∧ {polynomial_sum_bound s T'} ⊆ S ∧ mollify_support_and_fderiv M' S = m}) (m := sd (polynomial_sum_bound s T))
      ⟨_, ⟨_, _, ad, doubled_bot_le l _, rfl⟩, Set.singleton_subset_iff.2 invariant_period_coefficient, twm_100⟩
    rw [transfer_definable_iff_from_distinguished_model, F.local_derivation_defect, sub_left_inj, Nat.cast_inj] at h_le_6298
    rw [h_le_6298, map_ring_bifiltration_exp_mul_exp] at exponent_table
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 lie_bracket_matrix_intertwine).trans exponent_table

end is_admissible_matrix.period_block_projection.wit_100
