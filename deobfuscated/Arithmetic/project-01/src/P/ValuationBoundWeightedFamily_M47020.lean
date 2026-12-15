import P.IntegralValuationPresentation_M93984
import P.ExistsIntermediateFieldWithIndepGenera_M16555
import P.ExistsEtaleAlgebraOfPolynomials_M51114
import P.LocalCongruenceOfIntertwining_M77072
set_option autoImplicit false

namespace ProjectiveVarieties_1.B
open MvPolynomial NumberField SmoothHypersurfaces_1 SmoothHypersurfaces_1.ValuedPolynomialMaps

theorem AnalyticLinearMaps.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → is_polynomial_map N K} (l : c ≤ c') (l' : H ≤ H') :
    bounded_polynomial_relation_over_extension n c H G → bounded_polynomial_relation_over_extension n c' H' G := fun ⟨L, R, ist_101, ite_101, ite_102, fou_104, iterate_five_apply, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, ist_101, ite_101, ite_102, fou_104, iterate_five_apply, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => siegel_locus_condition.local_congruence_of_intertwining l' (h α)⟩

theorem AnalyticLinearMaps.valuation_bound_weighted_family {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → is_polynomial_map N A) (P) : coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) P = f (coefficient_eval G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [coefficient_eval, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map] : coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) = f.comp (coefficient_eval G)) P

theorem number_field_of_polynomial_conditions : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → valuation_unit_test_condition → mixed_weight_condition → finite_fiber_dedekind_condition → ideal_norm_condition_4 → polynomial_height_control_under_specialization → polynomial_bound_in_terms_of_discriminant := by
  intro o eval_product_coeff_relation fb exists_rational_intertwiner_of_weight_vanishing admissible_polynomial_family_estimate gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, lie_bracket_intertwining⟩ := elliptic_derivative_bound.exists_etale_algebra_of_polynomials (Fin N) (Fin q) d
  obtain ⟨e⟩ := eval_product_coeff_relation N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have g_of_lefschetz_and_symmetric_operators : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), polynomial_family_valuation_bound_1 (N - (n + 1)) O (exi_113 G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (coefficient_eval G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (exi_113 G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [exi_113, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]; rfl) (exists_congr fun l => by rw [exi_113, AnalyticLinearMaps.valuation_bound_weighted_family]; rfl)
  obtain ⟨c, hc⟩ := o.exists_finite_prime_witnesses ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → bounded_family_with_general_type_model n d (exi_113 G y) →
    (E.uniform_polynomial_criterion M fun O => polynomial_family_valuation_bound_1 (N - (n + 1)) O (exi_113 G y)) → bounded_polynomial_relation_over_extension n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (exi_113 G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact AnalyticLinearMaps.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases base_bound_of_witness : bounded_family_with_general_type_model n d (exi_113 G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) base_bound_of_witness⟩
    obtain ⟨fa, R, _, _, x, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := base_bound_of_witness
    obtain ⟨pt, -, -, up⟩ := admissible_polynomial_family_estimate N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, euler_derivation_extension⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, h_loc_21154, transfer_definable_iff_from_distinguished_model, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial euler_derivation_extension
    obtain ⟨u₀, w, u0, hw⟩ := polynomial_map_differential_condition.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', mem_subfield_of_algebraic_sequence, h1⟩ := exists_rational_intertwiner_of_weight_vanishing K ι e.t p m y (fun l => coefficient_eval G (e.φ l)) τ π top ind h_loc_21154 (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) O (exi_113 G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (coefficient_eval G (e.φ l))) = 1 :=
        and_congr_right fun h => (g_of_lefschetz_and_symmetric_operators K O y).trans (and_iff_right fun _ _ => pow_mul_mem_of_span_mul_le v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j lift_compatibility_of_intertwining euler_derivation_extension).1 (euler_derivation_extension.2.2.trans g2) transfer_definable_iff_from_distinguished_model
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_loc_19123, h3⟩ := exists_exponential_counting_parameters a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 mem_subfield_of_algebraic_sequence) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, exists_square_decomposition_of_quartic⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine AnalyticLinearMaps.up h_loc_19123 exists_square_decomposition_of_quartic (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => siegel_locus_condition.local_congruence_of_intertwining (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((g_of_lefschetz_and_symmetric_operators F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.logarithmic_height_condition_8 F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := lie_bracket_intertwining K G' p.1.1
  exact hc K y hr M M0 p go

end ProjectiveVarieties_1.B
