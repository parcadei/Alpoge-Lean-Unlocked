import P.ExistsIntermediateFieldDescent_M80317
import P.IsAlgebraicOfSubset_M12003

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ArithmeticPlaces
open Set SiegelGeometry.F differential_continuity_condition.ControlledDifferentialFactorization SiegelGeometry.CountableSubfields
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem integral_coordinate_specialization (h : subgroup_growth_condition θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, SiegelGeometry.HomogeneousEliminationData (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem exi_113 (ne : ∀ x ∈ Y, θ x ≠ 0) (h : CutOutInWeight_1 Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    CutOutInWeight_1 Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem exists_homogeneous_block_restriction : polynomial_specialization_condition_62 := fun aut real_matrix_one_add_ad n1 exists_bounded_integer_kernel_generators ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 projection_eq_of_bracket_eq_zero mul_vec_mem A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, local_congruence_of_intertwining, N⟩ := n1 A X (exists_valuation_comparison_family θ) (exists_bounded_integer_kernel_generators A κ X θ 𝒯 M).1
  have commuting_span_involution_bound : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection A κ X θ).1 V commuting_span_involution_bound).1
  obtain ⟨K, dot_product_ad_eq, mem_level_three_of_related, h_arg_3590, translated_coordinate_estimate⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := countable_subfield_closure_finset (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, countable_algebraic_closure_1 _, is_alg_closed_relative_closure_1 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ complex_point_set θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => translated_coordinate_estimate (b m), d⟩
  obtain ⟨-, a3, def_100⟩ := projection_eq_of_bracket_eq_zero A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ M S
  have blm_100 := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K mem_level_three_of_related
  have scaled_det_eq_of_mem_span : ∀ p ∈ X, p ∈ SiegelGeometry.F.exists_column_choice_for_det_product X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K dot_product_ad_eq).2
  refine lie_102 (S := fun i => SiegelGeometry.F.exists_column_choice_for_det_product X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ SiegelGeometry.F.theta_locus_at X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => integral_coordinate_specialization (h _ (exi_113 M.ne v _ _ _)) _ fun p a q b r =>
      (((def_100 (.refl ℂ) rfl).2 p q ⟨closed_subset_cone commuting_span_involution_bound a.1.1, closed_subset_cone commuting_span_involution_bound b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 dot_product_ad_eq)
  have base_bound_of_witness := closed_subset_cone w.1.1 m
  have lw : SiegelGeometry.F.exists_column_choice_for_det_product X θ K p = W := by_contra fun n => by
    have lt : W ⊂ SiegelGeometry.F.exists_column_choice_for_det_product X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (blm_100 p base_bound_of_witness).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (blm_100 p base_bound_of_witness).1 lt
    rw [(a3 K mem_level_three_of_related p base_bound_of_witness).2 W m l, (a3 K mem_level_three_of_related p base_bound_of_witness).2 _ (scaled_det_eq_of_mem_span p base_bound_of_witness) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p base_bound_of_witness)
  obtain ⟨j, hj⟩ := (((blm_100 p base_bound_of_witness).2 c₀ c0).2 (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) W)).1 (by rw [lw])
  obtain ⟨σ, h_loc_6927, h_arg_12070⟩ := (real_matrix_one_add_ad K dot_product_ad_eq).1 _ _ _ hj (ht _)
  obtain ⟨q, exists_alg_equiv_of_fixed_values, -⟩ := S.exists_independent_descent σ (h_loc_6927 ζ h_arg_3590) p base_bound_of_witness
  obtain ⟨a, a0, pr⟩ := exists_alg_equiv_of_fixed_values.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have inu_100 : ∀ i, SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, SiegelGeometry.F.exists_intermediate_field_with_indep_generators, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (h_arg_12070 i)
  obtain rfl : SiegelGeometry.F.exists_column_choice_for_det_product X θ K q = W := (((def_100 σ (h_loc_6927 ζ h_arg_3590)).2 p q exists_alg_equiv_of_fixed_values).2 K h_loc_6927).1.trans lw
  have off_diagonal_entry_eq_zero := mul_vec_mem A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ M S K dot_product_ad_eq mem_level_three_of_related V ⟨T, hT, e⟩ q exists_alg_equiv_of_fixed_values.2.1 w c₀ j c1 ((funext inu_100 : SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ q ∘ j = _) ▸ ht _)
  simp only [inu_100] at off_diagonal_entry_eq_zero
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (local_congruence_of_intertwining _ X (closed_subset_cone w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (scaled_det_eq_of_mem_span q exists_alg_equiv_of_fixed_values.2.1), fun i =>
    inu_100 i ▸ (div_mul_cancel₀ _ c1).symm⟩, off_diagonal_entry_eq_zero⟩, rfl⟩

end finite_scale_index.WeightedAutomorphyFactor.ArithmeticPlaces
