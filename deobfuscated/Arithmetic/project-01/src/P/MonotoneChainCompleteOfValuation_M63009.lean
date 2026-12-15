import P.SharpConductorHypotheses_M17918
import P.PowMulMemOfSpanMulLe_M71501
import P.ProjectiveGeneratorsTrdegBound_M76445

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B
open Filter hiding map

namespace ProjectiveVarieties_1.C

theorem monotone_chain_complete_of_valuation : SharpConductorHypotheses → valuation_unit_test_condition → dedekind_field_bound_4 → primality_iff_polynomial_family_condition → ideal_norm_hypothesis → arithmetic_tuple_iff_exists_preimage → dedekind_extension_bound_2 → arithmetic_divisor_condition →
    E.MonotoneChainCompleteness exists_arithmetic_tuple_for_polynomial_family := by
  rintro o fb integral_and_residue_independent ii cc matrix_reduction_of_auxiliary_bounds bi partial_derivative_relations ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, bounded_polynomial_map_family (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, is_prime_on_bounded_degree_products k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ polynomial_family_degree_condition n d a e G ∧ polynomial_map_bound (exists_uniform_residue_bound y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have cont_diff_at_smul_fderiv_apply := (o.is_smooth_iff N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ cont_diff_at_smul_fderiv_apply).2 h2
  have fa : polynomial_family_bounds n d 0 0 G := ⟨hG, cont_diff_at_smul_fderiv_apply, 0, (o.intermediate_valuation_condition_42 N d ℂ _ G hG n 0 0 0 hN cont_diff_at_smul_fderiv_apply).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces_1.EffectiveForm_1.curve_critical_locus_bound.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → exists_uniform_residue_bound (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O analytic_at_of_local_condition l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, analytic_at_of_local_condition, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := continuous_derivative_condition_5.exists_prime_le_of_derivative_det_not_mem (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := continuous_derivative_condition_5.lift (K := K)
  have f₀ := continuous_derivative_condition_5.pro_100 o.equivariant_descent _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.finite_prime_condition_9 N n d K _ G₀ f₀ (continuous_derivative_condition_5.thi_100 o.field o.gen φ _ (by rwa [continuous_derivative_condition_5.map_polynomial_family_comp, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.finite_field_condition_10 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := continuous_derivative_condition_5.transcendence_under_algebraic_extension (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.exists_homogeneous_of_bounded_polynomial ℂ R₂ (o.finite_field_condition_10 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, ist_101, ite_101, ite_102, fou_104⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (integral_and_residue_independent N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top ist_101 ite_101 fun O hO => by
    have h := fou_104 O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (partial_derivative_relations.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (eval_eq_zero_of_aeval_eq_zero_of_indep _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) ite_102
  rw [continuous_derivative_condition_5.map_polynomial_family_comp, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, _, (matrix_reduction_of_auxiliary_bounds _ K ℂ _ E k p z _).2 ⟨τ, rfl, shifted_commutator_sandwich_eq_zero E⟩, mul_106⟩⟩

end ProjectiveVarieties_1.C
