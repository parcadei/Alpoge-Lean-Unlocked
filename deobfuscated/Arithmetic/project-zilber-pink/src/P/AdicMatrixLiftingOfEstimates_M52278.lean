import P.IsTranscendenceBasisSumElim_M40568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix X
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)

theorem twisted_iterates_related {p : ℕ} {e : Loc p} {b h h'} (s : e.transform_relation h h') (N : ℕ) : e.transform_relation (e.twisted_mul_iterate b N h) (e.twisted_mul_iterate b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, map_mem_of_maps_to_subring e.σ.toRingHom exists_rescaled_parameter_bounds (fun a h => (e.valuation_ring_endomorphism ⟨a, h⟩).2) m, by rw [Loc.twisted_mul_iterate, Loc.twisted_mul_iterate, q, Matrix.map_mul, mul_assoc]⟩
theorem transform_relation_trans_1 {p : ℕ} {e : Loc p} {h h' h''} (s : e.transform_relation h h') (t : e.transform_relation h' h'') : e.transform_relation h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem adic_matrix_lifting_of_estimates (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (psi : sized_presentation_condition) (mem_adjoin_iff_exists_preimage : siegel_family_prime_ideal_condition) (analytic_at_orbit_coordinates : polynomial_atlas_prime_condition) (integral_prime_property_1 : box_prime_integrality_condition) (integral_prime_of_group_and_rationality : rational_box_prime_integrality) (finrank_adjoin_le_of_correspondence : valuation_polynomial_hypothesis) (tow : valuation_intermediate_condition) (prime_condition_of_matrix_lifting : rational_box_approximation_transfer) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2)
    (prime_ideal_condition_of_integrality : prime_ideal_condition_8) (prime_ideal_of_integral_selector : box_approximation_map_sigma) (prime_ideal_lifting_criterion : exists_matrix_and_inverse_with_valuation_bounds) : valued_extension_condition_3 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := prime_ideal_lifting_criterion D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.eve_100 (IntegralMatrixHypotheses.eve_100 psi ((residue_weighted_subobject mem_adjoin_iff_exists_preimage).eve_100 ((residue_weighted_subobject analytic_at_orbit_coordinates).eve_100 (IntegralMatrixHypotheses.eve_100 integral_prime_property_1 (IntegralMatrixHypotheses.eve_100 integral_prime_of_group_and_rationality (IntegralMatrixHypotheses.eve_100 finrank_adjoin_le_of_correspondence (IntegralMatrixHypotheses.eve_100 tow (IntegralMatrixHypotheses.eve_100 prime_condition_of_matrix_lifting
    (IntegralMatrixHypotheses.eve_100 eventually_analytic_orbit_relation (IntegralMatrixHypotheses.eve_100 prime_ideal_condition_of_integrality prime_ideal_of_integral_selector))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, analytic_at_orbit_coordinates⟩, integral_prime_property_1, integral_prime_of_group_and_rationality, finrank_adjoin_le_of_correspondence, tow, prime_condition_of_matrix_lifting, eventually_analytic_orbit_relation, prime_ideal_condition_of_integrality, prime_ideal_of_integral_selector⟩ := v p e t (by omega)
  have auxiliary_polynomial_substitution_1 : ∀ {P Q : WittCoordinateLift e}, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P := fun n => (integral_prime_property_1.1 _ _ n).1
  have tr : ∀ {P Q T : WittCoordinateLift e}, rational_matrix_point_condition P Q → rational_matrix_point_condition Q T → rational_matrix_point_condition P T := fun n m => (integral_prime_property_1.1 _ _ n).2.1 _ (.inl m)
  have cont_diff_at_smul_fderiv_apply : ∀ {P Q : WittCoordinateLift e} {h b h' b'}, CompatibleLevelCorrespondences P h b → CompatibleLevelCorrespondences Q h' b' → rational_matrix_point_condition P Q → b = b' ∧ e.transform_relation h h' := fun a b n =>
    ((integral_prime_property_1.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have is_semisimple_ad_of_commuting : ∀ {h h'}, e.transform_relation h h' → e.transform_relation h' h := fun ⟨_, m, q⟩ => ⟨_, (J.inv_mem_and_exists_lift m).1, by rw [q, mul_assoc, (J.preserves_sum_symplectic_forms (coordinate_valuation_data m)).1, mul_one]⟩
  refine ⟨witt_lift_comparison r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (analytic_at_orbit_coordinates r ⊤ b).1 h' x
    have f : DifferentialGeneratingSystem P h b := ⟨1, one_mem _, complex_eigenspace_factorization.2 (diagonal_germ_bound (localized_indicator_weight_sub_eq e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.exists_compatible_lie_congruences f
    obtain ⟨k', rfl, -⟩ := (J.inv_mem_and_exists_lift mk).2
    obtain ⟨U, U', V, extend_integer_vector, -⟩ := (analytic_at_orbit_coordinates r ⊤ b).2.2 N h _ G G' ((analytic_at_orbit_coordinates r ⊤ b).2.1 h G w (J.mem_group_of_differential_generators integral_prime_property_1 f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, extend_integer_vector⟩ P f).1
    obtain ⟨_, -, -, minpoly_eq_of_monic_irreducible⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (integral_prime_property_1.2 _ _ _ m).1, (integral_prime_property_1.2 _ _ _ minpoly_eq_of_monic_irreducible).1, ⟨_, minpoly_eq_of_monic_irreducible⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', minpoly_eq_of_monic_irreducible⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (cont_diff_at_smul_fderiv_apply m m₁ n).1
    exact ⟨h'', minpoly_eq_of_monic_irreducible, transform_relation_trans_1 (twisted_iterates_related s N) (transform_relation_trans_1 ⟨k, mk, rfl⟩ (cont_diff_at_smul_fderiv_apply m₂ minpoly_eq_of_monic_irreducible n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have valuation_eq_uniformizer_pow_2 := tr (tr (auxiliary_polynomial_substitution_1 n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have antilinear_part_eq := (cont_diff_at_smul_fderiv_apply m₁ m₂ valuation_eq_uniformizer_pow_2).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← antilinear_part_eq] at w'
    have s₂ := transform_relation_trans_1 (transform_relation_trans_1 (is_semisimple_ad_of_commuting s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (finrank_adjoin_le_of_correspondence Q₁ _ _).2 _ _ m₃ (transform_relation_trans_1 (is_semisimple_ad_of_commuting ⟨k, mk, rfl⟩) (twisted_iterates_related s₂ N)) (((finrank_adjoin_le_of_correspondence _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, spe_100, sc⟩ := eventually_analytic_orbit_relation r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st valuation_eq_uniformizer_pow_2 n₃ (antilinear_part_eq ▸ st'.1) w' s₂ f₃
    exact tr ((integral_prime_property_1.1 _ _ (tr (auxiliary_polynomial_substitution_1 n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (prime_condition_of_matrix_lifting r ok N 𝔠 𝔟 _ _ (e1.trans antilinear_part_eq) e2 spe_100 sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, minpoly_eq_of_monic_irreducible⟩, s, st⟩
    exact ⟨𝔞, _, _, (integral_prime_property_1.1 _ _ n).2.2.1 η m, (integral_prime_property_1.1 _ _ n').2.2.1 η m, ((integral_prime_property_1.2 _ _ _ minpoly_eq_of_monic_irreducible).2.2.1 η m).imp fun _ h => h.1, s,
      (prime_ideal_condition_of_integrality r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, minpoly_eq_of_monic_irreducible⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, exists_subst_hom_preserving_constant⟩ := (prime_ideal_condition_of_integrality r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (integral_prime_property_1.1 _ _ n).2.2.2.1 g, (integral_prime_property_1.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (integral_prime_property_1.2 _ _ _ minpoly_eq_of_monic_irreducible).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, exists_subst_hom_preserving_constant⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, minpoly_eq_of_monic_irreducible⟩, ⟨k, mk, s⟩, st⟩ cp cartier_operator_of_perfect_field
    have exists_alg_equiv_of_fixed_values := integral_prime_of_group_and_rationality 1
    simp only [pow_one] at exists_alg_equiv_of_fixed_values
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (exists_alg_equiv_of_fixed_values P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (exists_alg_equiv_of_fixed_values Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, exists_subst_hom_preserving_constant⟩ := prime_ideal_of_integral_selector r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((exists_alg_equiv_of_fixed_values P).2 _ cp).1 _ _ c₁).2.2 n, (((exists_alg_equiv_of_fixed_values Q₁).2 _ c₂).1 _ _ cartier_operator_of_perfect_field).2.2 n', ⟨_, e1 ▸ ((exists_alg_equiv_of_fixed_values Q).2 _ cartier_operator_of_perfect_field).2.2.2.2 _ _ minpoly_eq_of_monic_irreducible⟩,
      ⟨k.map e.σ, map_mem_of_maps_to_subring e.σ.toRingHom exists_rescaled_parameter_bounds (fun a h => (e.valuation_ring_endomorphism ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, exists_subst_hom_preserving_constant⟩
  obtain ⟨U, U', ev, eval_sum_eq_zero_map, g, ⟨a1, a2, a3, -, le_one_sub_inv_mul⟩, ⟨evr_100, blm_100, def_100, -, par_102⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, eval_sum_eq_zero_map, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, le_one_sub_inv_mul⟩, ⟨evr_100, blm_100, fun i => (def_100 i).trans le, lt, par_102⟩, z⟩

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
