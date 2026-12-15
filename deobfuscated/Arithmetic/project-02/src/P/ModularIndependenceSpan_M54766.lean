import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_span : parameter_control_of_graded_coefficients := by
  intro hS hE hX hB hPa hC hL hK hR h_loc_23339 L _ S G e ζ lam D
  obtain ⟨hd, -, -, h_le_8549, h_arg_5286, -, -⟩ := hS L S
  obtain ⟨h_loc_22116, h_arg_2859, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := h_loc_23339 L S D.submodule_valuation_law
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ submodule_spectral_weight e ζ T W :=
    fun T W => by unfold submodule_spectral_weight; positivity
  obtain ⟨x1, -, cubic_parameter_bound⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.level_seven_fiber_relations
    · rw [if_pos h, if_pos ((mul_106 β).2.2 h), polynomial_comparison q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((mul_106 β).2.1 h')]
  rw [f2] at x1
  rw [f2, map_ring_bifiltration_exp_mul_exp] at cubic_parameter_bound
  have hA : G.A e ζ =
      submodule_spectral_weight e ζ G.T (⨆ i, weighted_sum_on_count_fibre S i) + submodule_spectral_weight e ζ (LinearMap.funLeft L L G.π.symm) (encard_bounded_polynomial_pairs_le L S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues) := by
    simp only [ProductFieldAutomorphism.A, submodule_spectral_weight, cubic_parameter_bound, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : eventually_analytic_orbit_relation e ζ G.T (S.FilteredRationalSection 2 0) =
      eventually_analytic_orbit_relation e ζ G.T (⨆ i, weighted_sum_on_count_fibre S i) + eventually_analytic_orbit_relation e ζ (LinearMap.funLeft L L G.π.symm) (encard_bounded_polynomial_pairs_le L S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues) := by
    simp only [eventually_analytic_orbit_relation, cubic_parameter_bound, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues G.π D.pos D.prim h_arg_2859 fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_arg_5286 D.submodule_valuation_law β hn).2 hβ
    ⟨(mul_106 β).2.2 hβ, h.2, (h_le_8549 β hn h.1).2.1, (h_le_8549 β hn h.1).2.2.1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ⟩
  have ind : iSupIndep (weighted_sum_on_count_fibre S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), weighted_sum_on_count_fibre S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, evr_100, blm_100, def_100⟩ := hB L _ _ e ζ G.T (weighted_sum_on_count_fibre S) G.σ x1 h_loc_22116 ind add_le_mul_add_div
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) def_100
  have tr : ∀ i φ, G.EtaleSolution 1 i φ → 0 < S.d i →
      submodule_spectral_weight e ζ G.T (weighted_sum_on_count_fibre S i) = submodule_spectral_weight e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.component_divisor i)) ∧
      eventually_analytic_orbit_relation e ζ G.T (weighted_sum_on_count_fibre S i) = eventually_analytic_orbit_relation e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.component_divisor i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((connected_invariant_open_comparison 1 i φ h).2.2 hi)).1
      fun v _ => (mul_pow_add_sq_le i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, encard_ge_of_short_vector ζ (pull (S.X i) φ) ⊥ j = 0 by simp [encard_ge_of_short_vector],
      zero_add] at this
    simp only [submodule_spectral_weight, eventually_analytic_orbit_relation, this, weighted_sum_on_count_fibre, and_self]
  have diagonal_exponent_le_add_one : ∀ i, G.σ i = i → submodule_spectral_weight e ζ G.T (weighted_sum_on_count_fibre S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (weighted_sum_on_count_fibre S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (encard_bounded_polynomial_pairs_le L S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, submodule_spectral_weight e ζ G.T (weighted_sum_on_count_fibre S i) := sum_nonneg fun i _ => nn _ _
  have power_growth_estimate_of_le_pow := nn (LinearMap.funLeft L L G.π.symm) (encard_bounded_polynomial_pairs_le L S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ diagonal_exponent_le_add_one i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, eventually_analytic_orbit_relation e ζ G.T (weighted_sum_on_count_fibre S i) ≤ 2000 * ∑ i with G.σ i = i, submodule_spectral_weight e ζ G.T (weighted_sum_on_count_fibre S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.submodule_valuation_law.1 i).1.eq_or_lt with h | h
      · rw [lie_bracket_matrix_intertwine i h.symm]
        simp [eventually_analytic_orbit_relation, submodule_spectral_weight, show ∀ j, encard_ge_of_short_vector ζ G.T ⊥ j = 0 by simp [encard_ge_of_short_vector]]
      · obtain ⟨φ, hφ⟩ := scaled_product_le_scaled_sq 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((connected_invariant_open_comparison 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := scaled_product_le_scaled_sq 1 i hσ
      refine le_trans ?_ (diagonal_exponent_le_add_one i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((connected_invariant_open_comparison 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := scaled_product_le_scaled_sq 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((connected_invariant_open_comparison 0 i φ hφ).2.2 h0)).2.1
      have curve_point_vanishing_of_fiber_hypotheses : finrank L (weighted_sum_on_count_fibre S i) = finrank L ((S.X i).R 2 (S.component_divisor i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have integer_ring_criterion_of_saturation : (8 : ℝ) ≤ finrank L (weighted_sum_on_count_fibre S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (weighted_sum_on_count_fibre S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (weighted_sum_on_count_fibre S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.exists_full_root_presentation.card : ℝ) ≤ 8 * submodule_spectral_weight e ζ (LinearMap.funLeft L L G.π.symm) (encard_bounded_polynomial_pairs_le L S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues) := by
      unfold ProductFieldAutomorphism.exists_full_root_presentation
      convert p2
    linarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
