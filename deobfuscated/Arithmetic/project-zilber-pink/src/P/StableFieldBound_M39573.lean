import P.FieldRangeLeOfRatiosGenerate_M63059
import P.TrdegOfIndependentCoordinatePolynomial_M87648
import P.IntegralLieMatrixRealization_M70006

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuation_9
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H.ValuedFieldIntegration finite_scale_index.H.PolynomialValuations finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)

theorem factorial_le_two_pow_sq {a b : ℕ} (h : a ≤ b) : a.factorial ≤ 2 ^ (b * b) := (Nat.factorial_le h).trans
  ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

open Classical in
theorem stable_field_bound : valuation_growth_of_extension_conditions := by
  intro uniform_points_of_local_bounds_2 hm free _ inertia_action_of_finite_order pu valuation_small_coordinate_estimate D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp operator_relations_of_anticommutation is_compatible_lie_extension e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_loc_7115
  intro hb
  have h0 : Ψ ⊆ h_loc_7115 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ mem_valuation_subring_of_over t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := exists_common_annihilating_polynomial (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, h_arg_13275⟩ := IsNoetherian.noetherian (RingHom.ker (eval_int_mv_polynomial (Subtype.val : h_loc_7115 → K)))
  choose sz log_height_le_of_size_bound using exists_zero_free_polydisc_1 (τ := h_loc_7115)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, fr⟩ := free D C ζ hz m₀
  have x1 := (IntegralSpecialization_1.Int_100.const e).mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  have deformed_anticommutator := x1.mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  have mixed_anticommutator_eq_scaled_delta := (deformed_anticommutator.add IntegralSpecialization_1.Int_100.analytic_at_matrix_of).add (IntegralSpecialization_1.Int_100.const (c1 + N * M + 1))
  have map_zeta_ratio_inv_action := ((integral_lie_realization_map (integral_lie_realization_map mixed_anticommutator_eq_scaled_delta)).add (IntegralSpecialization_1.Int_100.const 1)).add (mem_of_pow_mem_3 2 ((mem_of_pow_mem_3 (Fintype.card (Fin (C.r 3)))
    ((IntegralSpecialization_1.Int_100.const (n ^ n)).mul mixed_anticommutator_eq_scaled_delta)).mul mixed_anticommutator_eq_scaled_delta))
  have cubic_parameter_bound := (IntegralSpecialization_1.Int_100.const m₀).mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := (((IntegralSpecialization_1.Int_100.const (N * M)).add (mem_of_pow_mem_3 curve_point_vanishing_of_fiber_hypotheses IntegralSpecialization_1.Int_100.analytic_at_matrix_of)).add (x1.add (deformed_anticommutator.mul deformed_anticommutator))).add
    ((cubic_parameter_bound.mul cubic_parameter_bound).mul (((map_zeta_ratio_inv_action.mul map_zeta_ratio_inv_action).mul (map_zeta_ratio_inv_action.mul map_zeta_ratio_inv_action)).add ((map_zeta_ratio_inv_action.add (IntegralSpecialization_1.Int_100.const 1)).mul map_zeta_ratio_inv_action)))
  refine ⟨integer_ring_criterion_of_saturation + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y U N₀ P v 𝒬 w tow hI ht' loc coordinate_field_const z0 ad pr r1 r2 add_le_mul_add_div hQ =>
    ⟨fun p h => ?_, fun l Y Λ lp Pl DedekindArithmetic_10 => ?_⟩⟩
  · obtain ⟨a, b, c, -, π, i, i0, -, d, -, f⟩ := hQ p h
    exact ⟨a, b, c, f ▸ pow_lt_one₀ zero_le' d i0.ne'⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, 0, one_pos, Nat.one_le_two_pow, fun p h => (ha fun ψ b => ((hQ p h).2.2.2.1 ψ b).1).elim⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, blo_104, mon, tr⟩ := exists_chart_for_parameter_fiber ht j fun r => e * Nat.card Λ.G * a (t r)
  have valuation_intertwining_error_le : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ valuation_intertwining_error_le
  have ju : ∀ o, J (i (b o) / M) = graded_coordinate_value C ζ I.c₀ p o := fun o => by
    rw [map_div₀, blo_104, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := exists_polynomial_valuation_lift Λ hp p0 J fun c => ju (some c)
  have coordinate_variable : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have residue_coordinate_1 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e coordinate_variable) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, mul_pow_add_sq_le, polynomial_comparison⟩ := bounded_integer_family_estimate hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (polynomial_valuation_bound_mono hq' (by omega)) (polynomial_valuation_bound_mono hq (by omega)) (mul_pos is_compatible_lie_extension M0) (padic_conjugate_estimate Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((finite_place_sum.exists_complex_lattice_realization _).pow _).mul (finite_place_sum.exists_complex_lattice_realization _)).mono (by have := residue_coordinate_1 (ha _ (tow.2.1 r)).le; omega) (by simpa using one_le_two_pow_1 _),
        mul_mem (pow_mem (mem_matrix_submodule T _) _) (mem_matrix_submodule T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show eval_int_mv_polynomial (fun r => i (t r)) = i.comp (eval_int_mv_polynomial t) from RingHom.ext fun f => (map_aeval_of_commuting_algebra_maps i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 mul_pow_add_sq_le polynomial_comparison
  generalize int_109 : definable_coordinate_bounds (definable_coordinate_bounds Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at polynomial_comparison
  have S : RationalBoxApproximation Λ I.c₀ p Ψ t N e M ((N * M) ^ definable_coordinate_bounds Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (polynomial_comparison _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_int_mv_polynomial T) (((N * M) ^ definable_coordinate_bounds Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (polynomial_comparison _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_integral_polynomial_relation_1 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos is_compatible_lie_extension M0) _).ne')
      (sub_ne_zero.2 h)) (bounded_algebraic_integer_mono this.1 (by omega)) ((finrank_le_card_of_conjugates hT this.2).trans (by omega))
    exact ⟨N', le_one_sub_inv_mul, iterate_two_pow_le_ack, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 power_growth_estimate_of_le_pow using key
  obtain ⟨NF, pair_eq_code_of_equality, f1, f2⟩ := fr l Y Λ DedekindArithmetic_10
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z, 0,
    mul_pos (mul_pos (mul_pos (mul_pos is_compatible_lie_extension M0) pair_eq_code_of_equality) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    padic_conjugate_estimate (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le Nat.lt_two_pow_self.le (padic_conjugate_estimate f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) curve_point_vanishing_of_fiber_hypotheses)))
      (finite_span_pow_mul_and_finrank_le (padic_conjugate_estimate Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e coordinate_variable)) (factorial_le_two_pow_sq (residue_coordinate_1 le_rfl))))
      (padic_conjugate_estimate (prod_le_two_pow_card_mul n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun p' h nd O hO => ?_⟩
  obtain ⟨pp, tez_100, twm_100, analytic_tensor_entry, π, j', eventually_eq_of_equal_invariants, matrix_difference_condition, invariant_period_coefficient, h_le_6298, exponent_table⟩ := hQ p' h
  rw [← hO] at tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient h_le_6298 exponent_table
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy cont_diff_at_smul_fderiv_apply
  replace cont_diff_at_smul_fderiv_apply : ∀ f, ZeroFreePolydisc f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    cont_diff_at_smul_fderiv_apply f a ((map_aeval_of_commuting_algebra_maps (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_nat_cast_eq_one_of_not_dvd O (map_natCast (algebraMap k ℂ) p' ▸ (SiegelGeometry.ArithmeticMatrixTheory.valuation_comap_lt_one_iff_map_lt_one O _ _).1 tez_100) pp nd
  have transform_germ_index := is_unit_of_common_dvd (dvd_mul_right _ _) u
  have ub := is_unit_of_common_dvd (dvd_mul_right _ _) transform_germ_index
  have unit_of_sub_mem_nonunits := is_unit_of_common_dvd (dvd_mul_left _ _) transform_germ_index
  have dyadic_weighted_fiber_estimate := is_unit_of_common_dvd (dvd_mul_right _ _) ub
  have map_zeta_ratio_inv_action : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow] at h; exact h
  have shifted_commutator_sandwich_eq_zero : ∀ f : MvPolynomial h_loc_7115 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (eval_int_mv_polynomial fun ψ : h_loc_7115 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (cont_diff_at_smul_fderiv_apply (rename (fun ψ : h_loc_7115 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : h_loc_7115 => s ψ) t f ▸ closed_projective_embedding_mono (log_height_le_of_size_bound f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (h_arg_13275.le (Ideal.subset_span hf))))))
      (h_arg_13275.ge hf))
  have mul_106 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using cont_diff_at_smul_fderiv_apply _ (closed_projective_embedding_mono (zero_free_polydisc_sub (closed_projective_embedding_mono (zero_free_polydisc_variable (s (b o))) (Nat.le_add_left 1 M)) (zero_free_polydisc_mul_1
        (zero_free_polydisc_nat_cast (n := M) Nat.lt_two_pow_self.le) (zero_free_polydisc_variable (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using cont_diff_at_smul_fderiv_apply _ ((((ClosedProjectiveEmbedding.X (s (t r))).mono (by omega) le_rfl).fg_adjoin_and_is_transcendence_basis ((((ClosedProjectiveEmbedding.X I.z).pow (a (t r))).mul
        (ClosedProjectiveEmbedding.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using effective_bound_of_prime_power_window (a := 1) (b := P) (by omega))) (by simp [add_le_mul_add_div])
  have scaled_product_le_scaled_sq : ∀ z, V z ∈ mem_valuation_subring_of_over fun o => i (b o) / M := fun z => map_mem_valuation_subring_of_forall_mem (.id L)
    (fun c => generator_mem_1 (fun o => i (b o) / M) (some c)) (mem_iff_is_integral.2 ⟨q', hq'.1, (hV z).2⟩)
  have connected_invariant_open_comparison : ξ I.z ≠ 0 := fun h => map_zeta_ratio_inv_action ((hy _).symm.trans (by rw [h, place_val_zero]))
  obtain ⟨φ, g, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := S.field_range_le_of_ratios_generate tr h0 (fun o => ⟨(hb o).1, hu o⟩) scaled_product_le_scaled_sq G ok connected_invariant_open_comparison shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨q'', V', hq'', hV'⟩ := exists_polynomial_valuation_lift Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.local_number_field_estimate uniform_points_of_local_bounds_2 inertia_action_of_finite_order pu valuation_small_coordinate_estimate operator_relations_of_anticommutation loc ad pr lp map_zeta_ratio_inv_action twm_100 (fun ψ h => ⟨(analytic_tensor_entry ψ h).1.le, exists_uniform_valuation_bound_of_is_algebraic (analytic_tensor_entry ψ h).2⟩) ((SiegelGeometry.ArithmeticMatrixTheory.valuation_comap_lt_one_iff_map_lt_one O _ _).1 invariant_period_coefficient)
    (fun z h c => (SiegelGeometry.ArithmeticMatrixTheory.residue_finrank_bound_of_degree O _ _ _).1 (h_le_6298 ⟨z, h⟩ ((SiegelGeometry.ArithmeticMatrixTheory.valuation_comap_lt_one_iff_map_lt_one O _ _).2 c))) (exists_uniform_valuation_bound_of_is_algebraic exponent_table)
    (Nat.not_dvd_of_pos_of_lt eventually_eq_of_equal_invariants (by omega)) (fun O => f2 p hp _ O p0) ?_ (is_unit_of_common_dvd (dvd_mul_right _ _) unit_of_sub_mem_nonunits) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g symmetric_shear_conjugation g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, dyadic_weighted_fiber_estimate, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, is_unit_of_common_dvd (dvd_mul_right _ _) dyadic_weighted_fiber_estimate, is_unit_of_common_dvd (dvd_mul_left _ _) unit_of_sub_mem_nonunits, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := power_growth_estimate_of_le_pow (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ is_unit_of_common_dvd ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact map_mem_valuation_subring_of_forall_mem (.id F) (fun c => generator_mem_1 ξ _) (mem_iff_is_integral.2 ⟨q'', hq''.1, (hV' z).2⟩)

end finite_scale_index.H.PolynomialValuation_9
