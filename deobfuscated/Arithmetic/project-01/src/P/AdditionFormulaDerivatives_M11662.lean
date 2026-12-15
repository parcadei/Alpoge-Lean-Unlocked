import P.PolynomialSizeBounds_M82975
import P.EvalWeightedHomogeneousScale_M63667

set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces_1
open PolynomialIndependence_6

theorem PolynomialIndependence_6.lie_word_functional_of_index_bounds (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {n : ℕ} {R K : Type} [CommRing R] [Field K] (f : R →+* K) (O : ValuationSubring K)
    (hO : ∀ x, f x ∈ O) (F : MvPolynomial (Fin n) R) (hF : IsSmoothForm_1 F) : iterated_derivative_bound O (map f F) := by
  refine ⟨map (f.codRestrict O hO) F, ?_, ((exists_subst_hom_preserving_constant n R F).2.2.2.2.2.1 O _).2.2.2.2 hF⟩
  rw [map_map]; rfl

theorem PolynomialIndependence_6.addition_formula_derivatives (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (rel_index_eq_map_mul_ker : polynomial_size_local_condition) (ta : dedekind_extension_condition) (integral_field_realization_norm_of_coords : homogeneous_polynomial_valuation_tests) (la : dedekind_ideal_condition_11) {n d : ℕ} (hd : 3 ≤ d)
    {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (H : ℝ) (G : MvPolynomial (Fin n) K) :
    ∃ U : Set (MvPolynomial (Fin n) K), U.Finite ∧ ∀ (F : MvPolynomial (Fin n) (S.integer K)) (g : GL (Fin n) K),
      F.IsHomogeneous d → IsSmoothForm_1 F → subst g.val (map (algebraMap (S.integer K) K) F) = G →
      (∀ α, arithmetic_point_condition H (G.coeff α)) → ∃ u : GL (Fin n) (S.integer K), map (algebraMap (S.integer K) K) (subst (u⁻¹).val F) ∈ U := by
  obtain ⟨c', hc'⟩ := ta n d (Module.finrank ℚ K) (by omega)
  by_cases hG : G.IsHomogeneous d ∧ IsSmoothForm_1 G ∧ ∀ α, arithmetic_point_condition H (G.coeff α)
  swap
  · refine ⟨∅, Set.finite_empty, fun F g h1 h2 h3 h4 => (hG ⟨?_, ?_, h4⟩).elim⟩
    · rw [← h3]; exact (exists_subst_hom_preserving_constant n K _).2.2.1 _ _ (h1.map _)
    · rw [← h3]; exact (exists_subst_hom_preserving_constant n K _).2.2.2.2.1 g (((exists_subst_hom_preserving_constant n (S.integer K) F).2.2.2.2.2.1 K _).2.2.2.2 h2)
  obtain ⟨b, D, hb, hD, -, t1, t2, -⟩ := hc' K G (max H 1) le_rfl (le_max_right _ _) hG.1 hG.2.1 fun α =>
    ⟨⟨1, one_pos, by rw [Nat.cast_one]; exact le_max_right _ _, by rw [Nat.cast_one, one_mul]; exact (hG.2.2 α).1⟩,
      fun ι => ((hG.2.2 α).2 ι).trans (le_max_left _ _)⟩
  obtain ⟨T, hT⟩ := la n (d * D) K S (Nat.mul_pos (by omega) hD)
  refine ⟨(fun g₀ : GL (Fin n) K => subst g₀.val (C ((b : K) ^ d) * G)) '' T, T.finite_toSet.image _,
    fun F g h1 h2 h3 _ => ?_⟩
  obtain ⟨g', hg'⟩ := eval_weighted_homogeneous_scale (b : K) (Nat.cast_ne_zero.2 hb.ne') g
  have h_loc_21736 := h1.map (algebraMap (S.integer K) K)
  have e : subst g'.val (map (algebraMap (S.integer K) K) F) = C ((b : K) ^ d) * G := by
    rw [← h3, hg']; exact (exists_subst_hom_preserving_constant n K _).2.2.2.1 _ _ d h_loc_21736
  have loc : ∀ v ∉ S, ∀ i j, ((d * D : ℕ) : K) * g'.val i j ∈ (v.valuation K).valuationSubring ∧
      ((d * D : ℕ) : K) * (g'⁻¹).val i j ∈ (v.valuation K).valuationSubring := by
    intro v wed_100
    have hO : ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ (v.valuation K).valuationSubring :=
      fun x => S.integer_valuation_le_one K x wed_100
    obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := integral_field_realization_norm_of_coords n d K (v.valuation K).valuationSubring _ h_loc_21736
    refine polynomial_bound_by_sixth_power g' _ hd (natCast_mem _ _) (fun α => ⟨?_, ?_⟩) ?_ ?_
    · rw [coeff_map]; exact hO _
    · rw [e]
      exact (rel_index_eq_map_mul_ker.1 K 1 _ one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact t1 α⟩ _ (by rw [Nat.cast_one, map_one])
    · rw [Nat.cast_mul]; exact power_growth_estimate_of_le_pow _ _ (natCast_mem _ _) (n1 (lie_word_functional_of_index_bounds exists_subst_hom_preserving_constant _ _ hO F h2))
    · rw [Nat.cast_mul, mul_comm]
      refine (integral_field_realization_norm_of_coords n d K _ _ ((exists_subst_hom_preserving_constant n K _).2.2.1 _ _ h_loc_21736)).2.1 _ _ (natCast_mem _ _) ?_
      rw [e]; exact t2 _
  obtain ⟨g₀, hg₀, u, hu⟩ := hT g'⁻¹ fun i j =>
    ⟨fun v wed_100 => (loc v wed_100 i j).2, fun v wed_100 => by rw [inv_inv]; exact (loc v wed_100 i j).1⟩
  refine ⟨u, g₀, hg₀, ?_⟩
  show subst g₀.val (C ((b : K) ^ d) * G) = _
  rw [((exists_subst_hom_preserving_constant n (S.integer K) F).2.2.2.2.2.1 K _).1, ← e, (exists_subst_hom_preserving_constant n K _).2.1, mul_eq_map_inv_of_inv_eq _ g' g₀ u hu]

theorem finite_bound_of_ideal_parameters : substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → dedekind_extension_condition → homogeneous_polynomial_valuation_tests → dedekind_ideal_condition_11 → ideal_parameter_bound → polynomial_degree_condition_1 := by
  intro exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker ta integral_field_realization_norm_of_coords la map_tensor_action_1 n d hd K _ _ S hS
  have hN : 0 < ∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal := Finset.prod_pos fun w _ =>
    Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have sub : ∀ O : ValuationSubring K, O.valuation ((∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 →
      ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ O := by
    intro O hO x
    rcases (rel_index_eq_map_mul_ker.2 K).1 O with rfl | ⟨v, rfl⟩
    · exact ValuationSubring.mem_top _
    · exact S.integer_valuation_le_one K x fun wed_100 => (rel_index_eq_map_mul_ker.2 K).2 hS.toFinset v (hS.mem_toFinset.2 wed_100) hO
  generalize (∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal) = N at hN sub
  obtain ⟨c, hc⟩ := map_tensor_action_1 n d (Module.finrank ℚ K) hd
  have hc := hc K rfl N
  generalize (c * ((N : ℝ) * |(discr K : ℝ)|) ^ c : ℝ) = H at hc
  choose U hU hU' using addition_formula_derivatives exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker ta integral_field_realization_norm_of_coords la (n := n) hd S H
  have hf := finite_homogeneous_of_finite_coeffs (n := n) d _ (NumberField.Embeddings.finite_of_norm_le K ℂ H)
  refine ⟨_, (hf.biUnion fun G _ => hU G).preimage
    (map_injective (algebraMap (S.integer K) K) Subtype.val_injective).injOn, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := hc (map (algebraMap (S.integer K) K) F) hN (h1.map _) fun O hO => lie_word_functional_of_index_bounds exists_subst_hom_preserving_constant _ O (sub O hO) F h2
  obtain ⟨u, hu⟩ := hU' _ F g h1 h2 rfl hg
  refine ⟨subst (u⁻¹).val F, Set.mem_iUnion₂.2 ⟨_, ⟨(exists_subst_hom_preserving_constant n K _).2.2.1 _ _ (h1.map _), hg⟩, hu⟩, u, ?_⟩
  rw [(exists_subst_hom_preserving_constant n (S.integer K) F).2.1, u.inv_mul, (exists_subst_hom_preserving_constant n (S.integer K) F).1]

end SmoothHypersurfaces_1
