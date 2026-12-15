import P.HeightBoundOfValuationBound_M93851
import P.ExistsFiniteFiberOffExceptionalSet_M08422
import P.Eval2SmulOfIsHomogeneous_M66036
import P.ExistsSpanningFamiliesOfPowerBound_M74847

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
open MvPolynomial Set differential_continuity_condition.ControlledDifferentialFactorization SiegelGeometry.CountableSubfields
open SiegelGeometry.F (exists_primitive_element_over_basis ideal_coordinate_condition_1 polynomial_relation_ideal coordinate_field exists_valuation_comparison_family complex_point_set vanishing_of_homogeneous_saturation)
variable {κ : Type} {w c : ℕ}
theorem algebraic_of_affine_coordinates [Fintype κ] (shifted_commutator_sandwich_eq_zero : coordinate_field) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : ideal_coordinate_condition_1 P j)
    (h : ∀ k, ¬ ideal_coordinate_condition_1 P (Fin.cons k j : Fin (w + 1) → κ)) : exists_primitive_element_over_basis P ≤ w := by
  obtain ⟨f, g⟩ := ((shifted_commutator_sandwich_eq_zero _ P p).1 _).1 le_rfl
  have exists_injective_matrix_extension := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [algebraic_independent_iff_eval_matrix] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at exists_injective_matrix_extension i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := exists_injective_matrix_extension x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem exists_homogenization_eval_iff (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (height_ratio_le q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem finrank_adjoin_le_card_of_galois_labels : height_bound_of_valuation_bound := fun v A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (exists_valuation_comparison_family θ) (v.exists_bounded_integer_kernel_generators A κ X θ 𝒯 M).1
  have commuting_span_involution_bound : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.ad_mul_vec_eq_inclusion_mul_ad_mul_projection A κ X θ).1 V commuting_span_involution_bound).1
  obtain ⟨K, dot_product_ad_eq, mem_level_three_of_related, h_arg_3590, translated_coordinate_estimate⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := countable_subfield_closure_finset (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, countable_algebraic_closure_1 _, is_alg_closed_relative_closure_1 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ complex_point_set θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => translated_coordinate_estimate (b m), d⟩
  obtain ⟨-, a3, def_100⟩ := v.projection_eq_of_bracket_eq_zero A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ M S
  have blm_100 := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K mem_level_three_of_related
  have scaled_det_eq_of_mem_span : ∀ p ∈ X, p ∈ SiegelGeometry.F.exists_column_choice_for_det_product X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 dot_product_ad_eq)
  have differential_lie_comparison_sigma : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have base_bound_of_witness := differential_lie_comparison_sigma m
  have lw : SiegelGeometry.F.exists_column_choice_for_det_product X θ K p = W := by_contra fun n => by
    have lt : W ⊂ SiegelGeometry.F.exists_column_choice_for_det_product X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (blm_100 p base_bound_of_witness).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (blm_100 p base_bound_of_witness).1 lt
    rw [(a3 K mem_level_three_of_related p base_bound_of_witness).2 W m l, (a3 K mem_level_three_of_related p base_bound_of_witness).2 _ (scaled_det_eq_of_mem_span p base_bound_of_witness) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p base_bound_of_witness)
  obtain ⟨r1, r2⟩ := (blm_100 p base_bound_of_witness).2 c₀ c0
  rw [lw] at r1 r2
  have off_diagonal_entry_eq_zero : ∀ q ∈ X, SiegelGeometry.F.exists_column_choice_for_det_product X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) W) → κ, AlgebraicIndependent K (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ q ∘ j) →
      ¬ SiegelGeometry.F.theta_locus_at X θ sp {τ ∈ V | ∀ i, θ τ (j i) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.mul_vec_mem A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ M S K dot_product_ad_eq mem_level_three_of_related V ⟨T, hT, e⟩ q u w c₀ j c1
  have valuation_specialization_of_integral_generator := fun W (u : SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) W) (m : p ∈ W) => And.intro (((v.mul_106 A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.exists_bounded_integer_kernel_generators A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := valuation_specialization_of_integral_generator W w.1 m
  obtain ⟨j, hj⟩ := ((v.shifted_commutator_sandwich_eq_zero _ _ p1).1 _).1 p2.le
  have exists_bounded_analytic_order := p2.trans_le (v.shifted_commutator_sandwich_eq_zero _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) W = d at j hj exists_bounded_analytic_order N off_diagonal_entry_eq_zero r2
  have R := primitive_extension_bound (w := d) (c := c) K (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := exists_spanning_families_of_power_bound K (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p k ∈ algebraicClosure E ℂ := fun k => mem_algebraic_closure_of_dependent _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, exists_square_decomposition_of_quartic, exi_119⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p base_bound_of_witness) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, exists_square_decomposition_of_quartic.trans ?_, exi_119 c₀⟩
    choose q exists_alg_equiv_of_fixed_values _ using fun i => S.exists_independent_descent (σ i) (s1 i ζ (e1 h_arg_3590)) p base_bound_of_witness
    have exists_coordinate_slice_degree_lt_three : ∀ i i', SiegelGeometry.HomogeneousEliminationData (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (homogeneous_elimination_transfer (exists_alg_equiv_of_fixed_values i).2.2 u (exists_alg_equiv_of_fixed_values i').2.2)
    have := h _ (ArithmeticPlaces.exi_113 M.ne cut c₀ j fun i => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => exists_coordinate_slice_degree_lt_three i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := projective_ratio_map (exists_alg_equiv_of_fixed_values i').2.2 c0
      have inu_100 : ∀ k, SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (q i') (j k) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((def_100 _ (s1 i' ζ (e1 h_arg_3590))).2 p _ (exists_alg_equiv_of_fixed_values i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := off_diagonal_entry_eq_zero _ (exists_alg_equiv_of_fixed_values i').2.1 lq c1 j (by rwa [show SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (q i') ∘ j = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p ∘ j from funext inu_100])
      simp only [inu_100] at this
      exact ⟨⟨w.2.1 (lq.le (scaled_det_eq_of_mem_span _ (exists_alg_equiv_of_fixed_values i').2.1)), fun k => ((congrArg (· * _) (inu_100 k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [exists_coordinate_slice_degree_lt_three i i' z]
  rw [← r1] at R
  choose F pair_eq_code_of_equality f1 f2 using exists_compatible_ring_extension v.shifted_commutator_sandwich_eq_zero p1 hj R
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun k => exists_homogenization_eval_iff (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ exists_bounded_analytic_order))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 bracket_quadratic_form_le, rfl⟩, ⟨w.1, fun x u => ⟨differential_lie_comparison_sigma u, forall_mem_range.2 fun k => (definable_formula_exists_arrays k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := valuation_specialization_of_integral_generator W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (transpose_mul_form_eq_form_mul.trans_le (algebraic_of_affine_coordinates v.shifted_commutator_sandwich_eq_zero projection_eq_of_bracket_eq_zero (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => pair_eq_code_of_equality k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (definable_formula_exists_arrays k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
