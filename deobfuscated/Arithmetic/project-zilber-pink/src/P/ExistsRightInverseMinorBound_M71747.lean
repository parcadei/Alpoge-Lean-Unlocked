import P.RelationClosureSubset_M75322

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection.PositiveCartanMatrix
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial is_admissible_matrix.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {𝔥 : Lie (g + r)} {T : WittCoordinateLift (g + r)}

theorem exists_countable_algebraic_closure (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (evr_100 : vector_submodule_of_matrix) (b : ThetaMonodromyCriterion g r M 𝒯) (a : lie_subspace_compatible 𝔥 T)
include l a in
theorem exi_138 : ∃ 𝔮, SmallRangeSequence 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.module_condition_1 g r).2.1
  ⟨_, (h T a.1).1.small_range_inf_normalizer l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem smul_relation_of_analytic_sequence : ∀ q ∈ theta_coordinate_value_pow_four_transform g r, q ∈ closure (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) → q ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exi_138 l a
  obtain ⟨m1, dot_product_singleton_words, -, number_field_polynomial_data_2⟩ := l.analytic_continuity_1 g r g r
  obtain ⟨𝔨, h_arg_10774⟩ := number_field_polynomial_data_2 𝔮 𝔥 𝔮 bracket_quadratic_form_le.2.1 definable_formula_exists_arrays eva_104 le_rfl
  have bounded_rename_monomial_mul_var : ∀ {s y : WittCoordinateLift (g + r)}, s ∈ theta_coordinate_value_pow_four_transform g r → y ∈ theta_coordinate_value_pow_four_transform g r → polynomial_sum_bound s y ∈ theta_coordinate_value_pow_four_transform (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (h_arg_10774 _).2 ⟨T, T, rfl, bracket_quadratic_form_le, bracket_quadratic_form_le, mem_analytic_sequence_of_transform _ a.1⟩
  let Γ : Subgroup (GermExpressionBound ((g + g) + (r + r))) :=
    { carrier := {δ | laurent_series_compatible δ ∧ ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∀ s ∈ theta_coordinate_value_pow_four_transform g r, ∀ y ∈ theta_coordinate_value_pow_four_transform g r, arithmeticAction_1 δ.1 (polynomial_sum_bound s y) = polynomial_sum_bound s (arithmeticAction_1 γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨germ_condition_mul l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [matrix_mul_action_eq_comp_apply G l u' u (bounded_rename_monomial_mul_var hs hy), w' s hs y hy, w s hs _ (matrix_action_mem_of_maps_le G l (germ_computable_of_mem l v') hy),
          matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l v') (germ_computable_of_mem l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [one_matrix_action, one_matrix_action]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨admissible_inv l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := germ_computable_of_mem l (inv_mem v)
        have := inverse_action_action G l u (bounded_rename_monomial_mul_var hs (matrix_action_mem_of_maps_le G l i hy))
        rwa [w s hs _ (matrix_action_mem_of_maps_le G l i hy), ← matrix_mul_action_eq_comp_apply G l i (germ_computable_of_mem l v) hy, mul_inv_cancel, one_matrix_action] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.coordinate_polynomial_5 _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (bounded_rename_monomial_mul_var a.1 hq) (map_mem_closure (f := polynomial_sum_bound T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := dot_product_singleton_words 1 γ (fun _ => one_mulVec _) (germ_computable_of_mem l v)
      simp only [one_matrix_action] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.mem_auxiliary_sequence_of_small_range.2 ((h_arg_10774 _).2 ⟨T, y, rfl, bracket_quadratic_form_le, bracket_quadratic_form_le.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono definable_formula_exists_arrays T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (h_arg_10774 X).1 (a₂.mem_auxiliary_sequence_of_small_range.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k evr_100 b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, dyadic_quadratic_valuation_bound 𝔥 T ≤ exi_111 K (co M x) ∧ analytic_sequence_of_auxiliary_hypotheses 𝔥 T ⊆ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.admissible_continuity g r 𝔥 T a
  obtain ⟨op, commuting_span_involution_bound, z, -, im⟩ := h.op
  have ana_103 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analytic_at_mv_polynomial_eval_of_coords (analytic_at_matrix_transform evr_100 (fun i j => h.ana_103 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (is_admissible_complex_matrix g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.admissible_index_condition _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (commuting_span_involution_bound.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact ana_103 _)
  have m₀ : Φ w₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : analytic_sequence_of_auxiliary_hypotheses 𝔥 T ⊆ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := spec_stalk_over_iff.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := coeff_ne_zero_of_det_transform b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (coeff_ne_zero_of_det_transform b a.1)
    obtain ⟨Ψ, ρ, family_projection_1, -, d, inj, mem⟩ := vanishing_of_homogeneous_saturation l evr_100 b a hc rfl
    obtain ⟨j, hj⟩ := G.f.siegel_polynomial_relation_1 _ _ Ψ ρ family_projection_1 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (frame_vanishing_transfer (sub (mem_analytic_sequence_of_transform _ a.1)) hc).1 _).2
      ⟨j, algebraic_independent_iff_eval_matrix.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact theta_polynomial_vanishing_transfer (sub hy.1) hy.2 j o e

theorem filtration_polynomial_data (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, exi_111 K (co M x) ≤ dyadic_quadratic_valuation_bound 𝔥 T) (x : is_admissible_complex_matrix g r M → ℂ) (o : uniform_polynomial_criterion 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, HomogeneousEliminationData (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, joint_or_coordinate_function⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k evr_100 b a K
  have x0 := coeff_ne_zero_of_det_transform b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.admissible_continuity g r 𝔥 T a
  obtain ⟨op, commuting_span_involution_bound, z, -, im⟩ := h.op
  have ana_103 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analytic_at_mv_polynomial_eval_of_coords (analytic_at_matrix_transform evr_100 (fun i j => h.ana_103 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using joint_or_coordinate_function
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.exists_intermediate_field_with_indep_generators (co M) c₀ '' {y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, co M y c₀ ≠ 0 → eval (F.exists_intermediate_field_with_indep_generators (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have homogeneous_frobenius_lift : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_polynomial_chart P c₀
    (definable_formula_exists_arrays x).1 (hx n Q bracket_quadratic_form_le fun y a => (definable_formula_exists_arrays _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using homogeneous_frobenius_lift 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := exists_homogeneous_polynomial_chart P c₀
    obtain ⟨n', Q', -, q'⟩ := exists_homogeneous_polynomial_chart P' c₀
    refine ((G.f.siegel_polynomial_data _ D _ op commuting_span_involution_bound (ana_103 Q).differentiableOn).2 _ (ana_103 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : is_admissible_complex_matrix g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.siegel_differential_condition _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (dyadic_quadratic_valuation_bound 𝔥 T) A pr rfl
    (exists_nonzero_relation_mod_ideal pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((frame_vanishing_transfer (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, algebraic_independent_iff_eval_matrix.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.exists_intermediate_field_with_indep_generators (co M) c₀ y) P).trans (theta_polynomial_vanishing_transfer (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := b.proper K prime_level_subgroup_1 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := mul_vec_eq_zero_of_det_ne_zero p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, eval_sum_smul_basis⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (inverse_action_action G l (germ_computable_of_mem l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.exists_intermediate_field_with_indep_generators, homogeneous_coordinate_ratios ⟨s, s0, eval_sum_smul_basis⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun eval_sum_smul_basis c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have scaled_matrix_product_expansion := fun i => (continuous_on_coordinate_map evr_100 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (scaled_matrix_product_expansion i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (scaled_matrix_product_expansion c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => coeff_ne_zero_of_det_transform b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := smul_relation_of_analytic_sequence G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, eval_sum_smul_basis⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun eval_sum_smul_basis c₀ ▸ q0)⟩, funext fun i => by
        rw [F.exists_intermediate_field_with_indep_generators, ← homogeneous_coordinate_ratios ⟨s, s0, eval_sum_smul_basis⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (l.analytic_continuity_2 g r 𝔥 T a).2.1 y hy.1
      have := vanishing_of_homogeneous_saturation l evr_100 b n1 hy.2 polynomial_bound_by_sixth_power
      rwa [power_growth_estimate_of_le_pow] at this)
    _ homogeneous_frobenius_lift ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem finrank_add_one_of_cyclic_ker (gc : conjugate_lift_and_filtered_expansion) (hg : Num_100 g M c 𝒯) {𝔮 h_arg_4013 : Lie (g + r)} {𝔲 admissible_subobject : Sub r} {a' : WittCoordinateLift (g + r)} (sl : LieSubalgebraReduction 𝔮 𝔥 h_arg_4013 admissible_subobject)
    (u : bounded_doubled_coordinates g 𝔲 ≤ 𝔥) (q : SmallRangeSequence 𝔮 T) (w : a' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T) (q' : SmallRangeSequence h_arg_4013 a') {𝒬 : Finset (MvPolynomial (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.Alg_100) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∃ γ' ∈ iterated_ratio_analytic_criterion g r M, SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 p) ∧ SmallRangeSequence h_arg_4013 (arithmeticAction_1 γ'.1 p') ∧ arithmeticAction_1 γ'.1 p' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 (arithmeticAction_1 γ.1 p)) :
    ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, exi_111 (exists_bounded_conjugate_fields F.Alg_100 (co M a')) (co M x) ≤ dyadic_quadratic_valuation_bound 𝔥 T := by
  intro x hx
  have x0 := coeff_ne_zero_of_det_transform b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have submodule_size_bound := countable_conjugate_fields_1 F.Alg_100 (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (exists_bounded_conjugate_fields F.Alg_100 (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.admissible_analytic_algebra _ _ _ ((fun δ : GermExpressionBound (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 (arithmeticAction_1 δ.1 a') | co M y c₀ ≠ 0}) '' {δ | SmallRangeSequence h_arg_4013 (arithmeticAction_1 δ.1 a')}) submodule_size_bound ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : SmallRangeSequence h_arg_4013 (arithmeticAction_1 δ.1 a')), rfl⟩
    have map_zeta_ratio_inv_action := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.admissible_continuity g r 𝔥 _ ((((l.module_condition_1 g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((map_zeta_ratio_inv_action.transform_subobject_le_lie l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.modular_compatibility_1 g r 𝔮 𝔥 h_arg_4013 𝔲 admissible_subobject _ _ sl u map_zeta_ratio_inv_action (mem_analytic_sequence_of_transform _ z.1) z).2.1
    have e2 := (l.modular_compatibility_1 g r 𝔮 𝔥 h_arg_4013 𝔲 admissible_subobject _ _ sl u q w q').2.1
    have spe_100 := q.twice_valuation_bound_eq_lift_add_finrank l map_zeta_ratio_inv_action
    have finite_prime_condition_of_max_valuation_diff := q'.twice_valuation_bound_eq_lift_add_finrank l z
    refine ⟨dyadic_quadratic_valuation_bound 𝔥 (arithmeticAction_1 δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (analytic_at_matrix_transform evr_100 (fun a b => h.ana_103 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (analytic_at_matrix_transform evr_100 (fun a b => h.ana_103 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.siegel_algebra_condition_1 _ submodule_size_bound).1 _ _ t hj ht
    have projective_realization_bound : ∀ t ∈ F.Alg_100, σ t = t := fun t h => fx t ((le_sup_left : F.Alg_100 ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ (projective_realization_bound _ (exp_inv_twice_square_mem_algebraic_numbers hg.field_tower_polynomial_criterion.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [one_matrix_action]
        exact ⟨q.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono sl.le.1 T hx), q', ((l.analytic_continuity_2 g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := polarization_symm (homogeneous_elimination_of_fixed_field (coeff_ne_zero_of_det_transform b w.1) fx)
      have z : eval (fun i : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, projective_realization_bound _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← homogeneous_ideal_vanishes_smul hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := div_eq_of_homogeneous_elimination_1 par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, arithmeticAction_1 γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact homogeneous_coordinate_ratios pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end is_admissible_matrix.period_block_projection.PositiveCartanMatrix
