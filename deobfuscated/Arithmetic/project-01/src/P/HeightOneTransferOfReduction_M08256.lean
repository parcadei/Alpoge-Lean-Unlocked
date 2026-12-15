import P.InseparableResidueComparison_M45289
import P.IsIntegralOfPrimeLocalTests_M99478

set_option autoImplicit false
namespace ProjectiveVarieties_1.E
open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces_1

theorem height_one_transfer_of_reduction : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_uniformity_condition_3 := by
  classical
  intro padic_complex_valuation_partial_deriv option_elim_comp_1
  have analytic_growth_bound_of_local_estimates := padic_complex_valuation_partial_deriv.toRadicalModuleHypotheses
  have rel_index_eq_map_mul_ker := padic_complex_valuation_partial_deriv.height_one_condition_4
  have sh := padic_complex_valuation_partial_deriv.logarithmic_height_condition_8
  have ge := padic_complex_valuation_partial_deriv.finite_field_condition_2
  have transform_polynomial_pair := padic_complex_valuation_partial_deriv.field_valuation_condition
  have matrix_transform_bound_mono_1 := padic_complex_valuation_partial_deriv.integral_valuation_condition_7
  have sz := padic_complex_valuation_partial_deriv.radial_contraction_of_theta_locus
  obtain ⟨c, cc, admissible_polynomial_family_estimate⟩ := option_elim_comp_1.height_one_condition_1
  refine ⟨fun σ₀ => c σ₀ + c σ₀ + 1, Computable.succ.comp ((option_elim_comp_1.primitive_recursive c c).2 cc cc).1,
    fun σ₀ s N n d a b K _ _ F₀ h_ne_zero_819 a0 hF₀ S hM transfer_invariant_valuation_predicate => ?_⟩
  have g1 := admissible_polynomial_family_estimate σ₀ N (by omega) K
  have g2 := admissible_polynomial_family_estimate σ₀ 1 (by omega) K
  obtain ⟨c₃, h3⟩ := padic_complex_valuation_partial_deriv.inertia_action_of_finite_order s N n d a b (Module.finrank ℚ K)
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  obtain ⟨-, D1, -⟩ := ArithmeticPolynomials_9.isi_100 S
  obtain ⟨ist_101, ite_101⟩ := rel_index_eq_map_mul_ker.2 K
  have comb : ∀ (F : matrix_coordinate_polynomial s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * matrix_action_on_polynomial γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * matrix_action_on_polynomial (g⁻¹ * γ).val (C (u : K) * matrix_action_on_polynomial g.val F) := fun F u α g γ => by
    rw [(analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s N K _).2.2.1, (analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, padic_field_derivation, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      valuative_polynomial_bound_2 n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.multiadditive_extension (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, spe_100⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (spe_100 ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, padic_field_derivation, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) le_rfl (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, padic_field_derivation, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM transfer_invariant_valuation_predicate
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * matrix_action_on_polynomial γ.val F₀ = C (α : K) * matrix_action_on_polynomial γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM transfer_invariant_valuation_predicate e1
  have eighth_power_derivation_relation : C ((1 : Kˣ) : K) * matrix_action_on_polynomial (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s N K F).1]
  have exists_congruent_lift_of_small_coordinates := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have exists_iterate_stable_prime_subset := fun u g => (((ge s N n d a b K _).1 (exists_congruent_lift_of_small_coordinates g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := ArithmeticPolynomials_9.exists_common_exceptional_integer ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → valuation_polynomial_bounds n d a b (v.valuation K).valuationSubring (C (u : K) * matrix_action_on_polynomial g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := transfer_invariant_valuation_predicate v m'
    obtain ⟨u, hu⟩ := ((transform_polynomial_pair s N n d a b K (v.valuation K).valuationSubring _ (exists_congruent_lift_of_small_coordinates g).multiadditive_extension).1 (exists_congruent_lift_of_small_coordinates g).ne).1
    rw [← (transform_polynomial_pair s N n d a b K ⊤ F hF.multiadditive_extension).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ (Nat.cast_ne_zero.2 padic_field_derivation.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← eighth_power_derivation_relation] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (matrix_transform_bound_mono_1 s N n d a b K _ _ _ _ a0 hF.pos (exists_iterate_stable_prime_subset u g).multiadditive_extension ⟨hu, h⟩ w).1
  choose u g def_101 ist_100 using ch
  obtain ⟨σ, hσ⟩ := ArithmeticPolynomials_9.scalar_of_preserves_annihilator K
  obtain ⟨γ, t, t0, tendsto_coeff_sum_smul, ht⟩ := g1 S₀ g fun v m => (def_101 v m).2
  obtain ⟨γ', t', h_loc_14697, tl', ht'⟩ := g2 S₀ (fun v => σ (u v)) fun v m => (congrArg σ (def_101 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 h_loc_14697, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul tendsto_coeff_sum_smul tl' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans tendsto_coeff_sum_smul)).trans
      (option_elim_comp_1.log_exp_condition _ _ _ 0 0 _ 0 Module.finrank_pos D1).2.2.2.1
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := ist_101 O
  · exact ((transform_polynomial_pair s N n d a b K ⊤ F hF.multiadditive_extension).2.2 (((transform_polynomial_pair s N n d a b K ⊤ F hF.multiadditive_extension).1 hF.ne).2 hM)).2.1 _ γ
      (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, projection_eq_of_bracket_eq_zero⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ o
  obtain ⟨p1, p2⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((transform_polynomial_pair s N n d a b K _ _ (exists_iterate_stable_prime_subset (u v) (g v)).multiadditive_extension).2.2 (ist_100 v fun m => ite_101 S v m projection_eq_of_bracket_eq_zero)).2.1 _ _
    (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ (Units.ne_zero _) (mm _ w.1) (ArithmeticPolynomials_9.compressed_linear_combination _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact ArithmeticPolynomials_9.compressed_linear_combination _ p1 (mm _ (ht v i j).2)

end ProjectiveVarieties_1.E
