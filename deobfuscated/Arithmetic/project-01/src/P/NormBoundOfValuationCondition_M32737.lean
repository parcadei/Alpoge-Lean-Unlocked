import P.AnalyticAtMatrixOf_M58825
import P.PolynomialBoundCondition_M68205
import P.PrimeFieldCondition_M82823
import P.IntermediateFieldSpecializationPrincip_M63826
import P.VanishingOfBaseFieldVanishing_M92859
import P.AevalPderivPolynomialAeval_M71821
import P.PolynomialExpressionBoundMapOfMonomial_M36237
import P.LinearDependenceOfMinpolyDegreeBound_M67102
import P.FiniteConjugatesOfIntegralTuple_M14735
import P.ExistsPolynomialRelationsOfIntegral_M44267
import P.IsTranscendenceBasisSumElim_M96093
import P.FiniteConjugatesOfIntegralTuple_M37943
import P.FiniteFamilyOfValuationBound_M25201
import P.IsHypersurfacePresentation_M66711
set_option autoImplicit false
noncomputable section
section
namespace SiegelGeometry.ArithmeticMatrixTheory
open MvPolynomial SiegelGeometry.scalar_extension_condition_1
theorem valuation_step_of_product_dimension_bound : SiegelGeometry.weighted_degree_sequence_condition.prime_place_condition_8 := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => SiegelGeometry.ArithmeticMatrixTheory.IntegralPlaces.P.log_discr_le_finrank_sq_mul_sum_log_primes k⟩
theorem polynomial_bound_of_cubic_covariant (H : finite_place_chordal_distance_properties) (h_arg_11892 : binary_cubic_covariant) : conjugate_product_condition := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ log_product_ratio_le_matrix_bound hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := h_arg_11892 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul log_product_ratio_le_matrix_bound log_product_ratio_le_matrix_bound)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ log_product_ratio_le_matrix_bound
  have hP : quadratic_form_smul_sub (bilinear_indexed_matrix p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (ClosedProjectiveEmbedding.pol_100 _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have shifted_commutator_sandwich_eq_zero := Finset.mem_range.1 hk
      have c : quadratic_form_smul_sub (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [coordinate_ratio_monomial]
      exact (c.mul (quadratic_form_smul_sub.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (bilinear_indexed_matrix p) = 0 := by rw [aeval_option_eq_eval_map, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (bilinear_indexed_matrix p)) = abs_val_form_le T u := by
    rw [pderiv_none_eq_derivative, aeval_option_eq_eval_map, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, abs_val_form_le]
  have key : ∃ g, quadratic_form_smul_sub g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      abs_val_form_le T u ^ (2 * Λ.card) * block_diagonal_sum δ Λ (aeval x q) = aeval x g := by
    have is_semisimple_ad_of_commuting : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, quadratic_form_smul_sub.mono hq (by simp; omega) (by simp; omega), by simp [block_diagonal_sum]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (quadratic_form_smul_sub.optional_place_transition H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← con_101 δ x (a := none) (b := some i₀) (y := block_diagonal_sum δ Λ (aeval x q)) (by simp) h1 (fun i n1 power_growth_estimate_of_le_pow => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => power_growth_estimate_of_le_pow (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [block_diagonal_sum, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [block_diagonal_sum]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have polynomial_criterion_of_valuation_reduction : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left log_product_ratio_le_matrix_bound 6)
  have evr_100 : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have blm_100 : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (finite_place_sum.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (finite_place_sum.exists_complex_lattice_realization i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end SiegelGeometry.ArithmeticMatrixTheory
end

section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial
theorem valuation_criterion_of_polynomial_bounds (p1 : scaled_corrections_mem_valuation_subring) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (sg : absolute_value_condition_1) (refl : valuation_compatibility_5) (ext : intermediate_field_matrix_condition_4) (h4 : valuation_absolute_value_bound_2) (abv_100 : binary_polynomial_absolute_value_condition) (prim : absolute_value_compatibility_2)
    (scaled_ball_mean_le_integral : eliminant_differential_continuity_condition) (exists_derivation_of_transcendence_basis : derivation_with_prescribed_basis_values) (derivative_expression_bound : conjugate_product_condition) : polynomial_bound_condition_4 := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, derivative_expression_bound⟩ := derivative_expression_bound R₀ hR
  let variable_mem_family : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (variable_mem_family W + 1) * variable_mem_family W * (2 * variable_mem_family W) + variable_mem_family W ^ c₀
  let f2 : ℕ → ℕ := fun W => variable_mem_family W + (variable_mem_family W + (f1 W + 1) * variable_mem_family W)
  let h_loc_23897 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let map_ring_bifiltration_exp_mul_exp : ℕ → ℕ := fun W => h_loc_23897 W + ((h_loc_23897 W + f2 W) * h_loc_23897 W + variable_mem_family W * variable_mem_family W) + (variable_mem_family W + 1) * variable_mem_family W
  have variable_degree_and_coeff_sum_le : PolynomialMatrix_4.period_lattice _ variable_mem_family := (PolynomialMatrix_4.period_lattice.const _).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow 3)
  have evr_100 : PolynomialMatrix_4.period_lattice _ f1 := (((variable_degree_and_coeff_sum_le.add (PolynomialMatrix_4.period_lattice.const 1)).mul variable_degree_and_coeff_sum_le).mul ((PolynomialMatrix_4.period_lattice.const 2).mul variable_degree_and_coeff_sum_le)).add (variable_degree_and_coeff_sum_le.pow c₀)
  have blm_100 : PolynomialMatrix_4.period_lattice _ f2 := variable_degree_and_coeff_sum_le.add (variable_degree_and_coeff_sum_le.add ((evr_100.add (PolynomialMatrix_4.period_lattice.const 1)).mul variable_degree_and_coeff_sum_le))
  have point_pair_value : PolynomialMatrix_4.period_lattice _ h_loc_23897 := (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow _).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have def_100 : PolynomialMatrix_4.period_lattice _ map_ring_bifiltration_exp_mul_exp := (point_pair_value.add (((point_pair_value.add blm_100).mul point_pair_value).add (variable_degree_and_coeff_sum_le.mul variable_degree_and_coeff_sum_le))).add ((variable_degree_and_coeff_sum_le.add (PolynomialMatrix_4.period_lattice.const 1)).mul variable_degree_and_coeff_sum_le)
  obtain ⟨c, e₁, hc⟩ := def_100.ex
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hn₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 0) b₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  clear e₁ def_100
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O matrices_over_subring B h_le_7632 hN hκ hx blo_104 hC hS hO hB lie_102
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (matrix_submodule T) L κ x
  rw [← h_le_7632] at he hu
  set u := ∑ i, (e i : L) * x i with h_loc_5603
  have hi : IsIntegral (matrix_submodule T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (matrix_submodule T) matrices_over_subring := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : finrank_adjoin_le_card_of_galois_labels T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have submodule_rank_bound : u ∈ matrices_over_subring := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_loc_18727 : ∀ i, T i ∈ matrices_over_subring := fun i => matrices_over_subring.algebraMap_mem ⟨T i, mem_matrix_submodule T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = variable_mem_family W := ⟨_, rfl⟩
  have tez_100 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have analytic_tensor_entry : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have invariant_period_coefficient : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans tez_100
  have h_le_6298 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have ist_100 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have exists_injective_matrix_extension : finite_place_sum T u X₂ (2 ^ X) := (finite_place_sum.pol_100 Finset.univ fun i _ => (((finite_place_sum.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((has_normalized_inverse_data.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((has_normalized_inverse_data.linear_differential_operator_identity le_rfl).pow le_rfl).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X₂))).le (by omega))
  obtain ⟨sd, Δ, h_ne_zero_33, -, ⟨b, exists_subst_hom_preserving_constant, hb⟩, -⟩ := scaled_ball_mean_le_integral _ L T hT u X₂ _ (ist_100 X) exists_injective_matrix_extension
  rw [hN'] at sd exists_subst_hom_preserving_constant
  obtain ⟨a, Δ', rfl, h_loc_21985⟩ := (projection_eq_of_bracket_eq_zero _ Δ 0 0 0).2.2 h_ne_zero_33
  obtain ⟨δ, hδ⟩ := exists_derivation_of_transcendence_basis _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using exists_automorphism_extending_embedding matrices_over_subring
  have coordinate_transform : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (matrix_submodule T) matrices_over_subring L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (finrank_adjoin_le_card_of_galois_labels T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have map_affine_points : ∀ m, mon m ∈ matrices_over_subring := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_loc_18727 i) _) (pow_mem submodule_rank_bound _)
  have sp : ∀ k ≤ N, finite_place_sum T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (exists_injective_matrix_extension.pow k).mono (Nat.mul_le_mul_right _ hk) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow (by omega)).2
  have cont_diff_at_smul_fderiv_apply : ∀ m, finite_place_sum T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (finite_place_sum.witt_filtration_finset_prod Finset.univ fun i _ => ((finite_place_sum.exists_complex_lattice_realization (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => euler_derivation_extension δ ext refl h4 abv_100 hT d0 d1 hN blo_104 hC hS hO hB g hg
    (Δ' ^ (2 * (CompatibleLieEmbedding N t.1).card)) (mul_mem (map_affine_points m) (pow_mem submodule_rank_bound t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (CompatibleLieEmbedding N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (CompatibleLieEmbedding N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (ist_100 _) (ist_100 _)) (ist_100 (f1 W))
    (((cont_diff_at_smul_fderiv_apply m).mul (sp t.2 (t.2.2.le.trans coordinate_transform))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (CompatibleLieEmbedding N t.1).card ≤ X := (compatible_embedding_card_bound N t.1).trans (analytic_tensor_entry _ _ _ (by omega) (by omega) (by omega))
      have hq : ClosedProjectiveEmbedding ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have shifted_commutator_sandwich_eq_zero : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have mul_106 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine normalized_inverse_mono (B := 1) (by positivity) ?_ r1 h_le_6298 (ist_100 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul shifted_commutator_sandwich_eq_zero mul_106 (by positivity) (by positivity)
      have s1 := derivative_expression_bound _ L T hT δ 0 d0 d1 u X _ (CompatibleLieEmbedding N t.1) (by omega) (exists_injective_matrix_extension.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (inl_mem_lie_embedding (e := p.1) (m := p.2)).1 hp
          have := analytic_tensor_entry 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((exists_subst_hom_preserving_constant.pow (2 * (CompatibleLieEmbedding N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((has_normalized_inverse_data.exists_rescaled_parameter_bounds X).pow (m := X) (by have := analytic_tensor_entry 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l continuous_matrix_eq differential_eq dimension_eq dimension_eq_1 using main
  have hκ' := fraction_field_image_of_independent (jet_coordinates_independent hT.1)
  have period_growth : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_le_3116 : Fintype.card μ ≤ h_loc_23897 W := by
    rw [period_growth, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, analytic_action_of_algebraic_data⟩ := polynomial_expression_bound_map_of_monomials sg (jet_coordinates_independent hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.eval_ne_zero_iff_eventually (factor_ne_zero_of_variable_not_dvd blo_104)))
    (fun t => hκ'.eval_ne_zero_iff_eventually (by rw [map_pow]; exact pow_ne_zero _ (factor_ne_zero_of_variable_not_dvd h_loc_21985))) differential_eq dimension_eq_1
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (continuous_matrix_eq m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (dimension_eq m t)).2 s).trans (((has_normalized_inverse_data.linear_differential_operator_identity (Y := X) (by omega)).mul ((has_normalized_inverse_data.linear_differential_operator_identity (Y := X) (by omega)).mul
        ((has_normalized_inverse_data.exists_rescaled_parameter_bounds _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [period_growth]; simpa using lie_102)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_mem_516 : Ψ ∈ matrices_over_subring := sum_mem fun m _ => mul_mem (intCast_mem _ _) (map_affine_points m)
  have transform_generated_degree : abs_val_form_le T u ∈ matrices_over_subring := by
    rw [abs_val_form_le, aeval_eq_sum_support]; exact sum_mem fun i _ => mul_mem (matrices_over_subring.algebraMap_mem _) (pow_mem submodule_rank_bound i)
  have h_ne_zero_388 : Ψ ≠ 0 := fun e => z0 (monomial_relation_eq_zero hT.1 u D₀ z e)
  have h_loc_15993 := finite_place_sum.pol_100 Finset.univ fun m _ => ((finite_place_sum.power_series_condition_map (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast analytic_action_of_algebraic_data m)).mul (cont_diff_at_smul_fderiv_apply m)
  refine ⟨⟨Ψ * abs_val_form_le T u, mul_mem h_mem_516 transform_generated_degree⟩, fun e => mul_ne_zero h_ne_zero_388 (abs_val_form_ne_zero u) (congrArg Subtype.val e),
    (h_loc_15993.mul sd).mono (le_of_eq (by ring)) ((((has_normalized_inverse_data.linear_differential_operator_identity h_le_3116).mul ((((has_normalized_inverse_data.linear_differential_operator_identity h_le_3116).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)).pow h_le_3116).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _))).mul
      ((has_normalized_inverse_data.exists_rescaled_parameter_bounds X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := independent_coordinate_valuation hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.algebraic_dependence_over_tower δ hT.1 d0 d1
  have distinguished_relation_term_1 : ∀ (g : L ≃ₐ[matrix_submodule T] L), ∀ a ∈ mem_valuation_subring_of_over T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.mem_valuation_subring_of_over (map_mem_valuation_subring_of_fixing_family (g : L →+* L) (alg_equiv_fix_generator g) ha))
  have exists_computable_phase_bound := vandermonde_valuation_bound (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => distinguished_relation_term_1 _ _ exists_injective_matrix_extension.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ mem_valuation_subring_of_over T := mul_mem h_loc_15993.1 (pow_mem exists_injective_matrix_extension.1 i)
      obtain ⟨b, hb⟩ := d.exists_intermediate_field_with_indep_generators hB M ⟨_, mul_mem h_mem_516 (pow_mem submodule_rank_bound i)⟩ fun σ => hO.mem_valuation_subring_of_over (map_mem_valuation_subring σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.frobenius_lift_approximation δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => distinguished_relation_term_1 _ _ m1) hb fun k hk => ?_
      have e1 : block_diagonal_sum δ (CompatibleLieEmbedding N k) (Ψ * u ^ i) = ∑ m, (z m : L) * block_diagonal_sum δ (CompatibleLieEmbedding N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, block_diagonal_sum_mul_constant δ (δ.map_intCast _)]
      have e2 : block_diagonal_sum δ (CompatibleLieEmbedding N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (block_diagonal_sum δ (CompatibleLieEmbedding N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [block_diagonal_sum_commutes_with_map δ _ (derivation_commutes_with_aut δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.localized_indicator_weight_sub_eq k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_int_cast_le_one_4 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, eval_sum_smul_basis, hs⟩ := minpoly_derivative_eq_prod_sub_conjugates (K := matrix_submodule T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at eval_sum_smul_basis
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), eval_sum_smul_basis, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans exists_computable_phase_bound
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (distinguished_relation_term_1 _ _ exists_injective_matrix_extension.1)) ((O.valuation_le_one_iff _).1 (distinguished_relation_term_1 (g' * g ι) _ exists_injective_matrix_extension.1))
end SiegelGeometry.scalar_extension_condition_1
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open NumberField
theorem weight_valuation_extension_1 : prime_field_condition_15 := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y ScaleDominates DedekindArithmetic_10 is_compatible_lie_extension hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : ScaleDominates.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd is_compatible_lie_extension (Nat.prod_primeFactors_dvd ScaleDominates)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ ScaleDominates.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) is_compatible_lie_extension.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have curve_point_vanishing_of_fiber_hypotheses : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have integer_ring_criterion_of_saturation : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans curve_point_vanishing_of_fiber_hypotheses)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have curve_point_bound_of_auxiliary_bounds := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at curve_point_bound_of_auxiliary_bounds
  have valuation_extension_of_approximation : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left DedekindArithmetic_10 5)
  nlinarith
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.I
open MvPolynomial
open SiegelGeometry.scalar_extension_condition_1
theorem norm_bound_of_valuation_condition (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (st : scalar_extension_condition_1.binary_polynomial_valuation_condition) : intermediate_field_specialization_principle := fun m R₀ hR _ => ⟨5, PolynomialMatrix_4.exists_alg_hom_of_relations 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX int_109 f hf e => by
  have a1 := coordinate_mem_divisor_section_space h
  have v : ∀ φ : divisor_section_space_1 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [residue_congr_mul φ (pow_mem (natCast_mem _ N) _) (aeval_mem_of_integral_coeffs _ a1 f), valuation_bound_of_curve_expansion φ (natCast_mem _ N),
      place_aeval φ a1]
    simp
  have shifted_commutator_sandwich_eq_zero := Nat.mul_le_mul_right Y hX
  have mul_106 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ int_109)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (finite_conjugates_of_integral_tuple h (mul_mem (pow_mem (natCast_mem _ N) _) (aeval_mem_of_integral_coeffs _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans mul_106) mul_106
    (by rw [v, funext h.eval_eq_quadratic_remainder, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_val_le_pow_mul_pow h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem exists_uniform_weighted_degree_bound (r : intermediate_field_specialization_principle) : specialization_finrank_bound_1 := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) b₁)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h deformed_anticommutator int_109 => ?_⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ int_109⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, ClosedProjectiveEmbedding f D B → ClosedProjectiveEmbedding f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_le_4472 _ (((p.mono d le_rfl).fg_adjoin_and_is_transcendence_basis (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := ClosedProjectiveEmbedding.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (polynomial_bounds_prod T I.u)) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (polynomial_bounds_prod T I.u')) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).fg_adjoin_and_is_transcendence_basis (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).fg_adjoin_and_is_transcendence_basis (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, h1, h2, h3, h4, q⟩
    refine ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (ClosedProjectiveEmbedding.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := eva_104 c
      have := eva_104 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end SiegelGeometry.weighted_degree_sequence_condition.I
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology
theorem polynomial_condition_of_continuity_2 (projection_eq_of_bracket_eq_zero : scalar_extension_condition_1.finite_place_chordal_distance_properties) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (scaled_ball_mean_le_integral : scalar_extension_condition_1.eliminant_differential_continuity_condition) : embedding_conjugacy_condition := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hq₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have valuation_threshold_1 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, eval_int_mv_polynomial t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have extend_matrix_subspace : ∀ k, (N k * T 0 ^ e k : L) ∈ matrix_submodule T := fun k => mul_mem (natCast_mem _ _) (pow_mem (mem_matrix_submodule T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := matrix_submodule T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (matrix_submodule T) {b k}).algebraMap_mem ⟨_, extend_matrix_subspace k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd valuation_bound_polynomial_eval _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ h_ne_zero_33 h_arg_9224 h_arg_6473 h_arg_10858 using fun k => (scaled_ball_mean_le_integral _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_loc_17283, blo_104⟩ := (projection_eq_of_bracket_eq_zero _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => h_ne_zero_33 k)
  have complex_block_matrix : J ≠ 0 := fun h => blo_104 (h ▸ dvd_zero _)
  have h_loc_5827 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_loc_17283 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have complex_linear_part_basis : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, reindex_cast_complex n (s k) ∣ reindex_cast_complex n (X 0) ^ e k := fun k => by
    have : IsUnit (reindex_cast_complex n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have exi_138 : ∀ k i, i ≤ Y + 1 → reindex_cast_complex n (s k) ^ i * reindex_cast_complex n (Δ k) ∣ reindex_cast_complex n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_loc_5827 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := complex_linear_part_basis k
    omega
  have fs : ∀ k, reindex_cast_complex n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (reindex_cast_complex_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let eval_to_adjoin : MvPolynomial (Fin (n + 1)) ℤ →+* divisor_section_space_1 T := (eval_int_mv_polynomial T).codRestrict _ (aeval_mem_of_integral_coeffs _ (coordinate_mem_generated T))
  have ev : ∀ k (x : divisor_section_space_1 T), ((((p k).map eval_to_adjoin).eval x : divisor_section_space_1 T) : L) = Polynomial.aeval (x : L) (minpoly (matrix_submodule T) (u k)) ∧
      (((Polynomial.derivative ((p k).map eval_to_adjoin)).eval x : divisor_section_space_1 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (matrix_submodule T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← valuation_bound_polynomial_eval,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ eval_to_adjoin (divisor_section_space_1 T).subtype x, Polynomial.hom_eval₂ _ eval_to_adjoin (divisor_section_space_1 T).subtype x⟩
  have definable_coordinate_bounds : ∀ k, ((p k).map eval_to_adjoin).eval ⟨u k, (h k).2.1.matrix_relation_of_mem⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X),
    reindex_cast_complex n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (reindex_cast_complex_injective n)).2 (mul_ne_zero (X_ne_zero _) complex_block_matrix)),
    fun k => ?_, fun k => ?_⟩, blo_104, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (exi_138 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := h_arg_10858 k (p k) (valuation_bound_polynomial_eval k)
    obtain ⟨c, hc⟩ := exi_138 k 1 (by omega)
    have := congrArg (fun r => (r.map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (reindex_cast_complex n (s k)) * (A.map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have evr_100 : ∀ k, ClosedProjectiveEmbedding (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_arg_9224 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have blm_100 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (projection_eq_of_bracket_eq_zero _ J _ _ 0).2.1 a₀ (h_loc_17283 ▸ (polynomial_bounds_prod Finset.univ evr_100).mono blm_100 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two blm_100
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp eval_to_adjoin = eval_int_mv_polynomial fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [eval_int_eq_aeval, aeval_X, val_of_cross_mul φ (coordinate_mem_generated T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (definable_coordinate_bounds k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_of_cross_mul φ (h k).2.1.matrix_relation_of_mem, ← hy, map_zero] at e2
    have spe_100 : eval (bounded_weighted_family_estimate fun i => val φ (T i)) (reindex_cast_complex n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_comp_reindex_cast_complex _) _).trans (valuation_threshold_1 _ k)
    simp only [holds_for_admissible_forms.residue_weighted_subobject, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_comp_reindex_cast_complex, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, spe_100]
    rwa [Polynomial.eval_map]
  · have eventually_eq_chart_transition : g (u k) ∈ divisor_section_space_1 T := map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) (h k).2.1.matrix_relation_of_mem
    have is_unit_det_of_mem_group : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, alg_equiv_fix_generator]; ring
    have symmetric_shear_conjugation : g (u k) - u k ≠ 0 := by
      rw [is_unit_det_of_mem_group, ← valuation_threshold_1]; exact mul_ne_zero (sub_ne_zero.2 hg) ((fraction_field_image_of_independent hT.1).eval_ne_zero_iff_eventually (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map eval_to_adjoin).binomExpansion ⟨u k, (h k).2.1.matrix_relation_of_mem⟩ (⟨_, eventually_eq_chart_transition⟩ - ⟨u k, (h k).2.1.matrix_relation_of_mem⟩)
    rw [add_sub_cancel, definable_coordinate_bounds] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have transfer_definable_iff_from_distinguished_model : scalar_extension_condition_1.abs_val_form_le T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ symmetric_shear_conjugation (by unfold scalar_extension_condition_1.abs_val_form_le; linear_combination -hc')
    obtain ⟨b', hb', antilinear_part_eq⟩ := h_arg_6473 k
    obtain ⟨r, hr⟩ := h_loc_5827 k
    have finite_prime_condition_of_max_valuation_diff := congrArg (eval_int_mv_polynomial T) hr
    simp only [map_mul, map_pow, eval_int_eq_aeval, aeval_X] at finite_prime_condition_of_max_valuation_diff
    refine ⟨-(eval_int_mv_polynomial T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_mem_of_integral_coeffs _ (coordinate_mem_generated T) _) c.2) hb'.matrix_relation_of_mem),
      a₀ + 1, ?_⟩
    rw [transfer_definable_iff_from_distinguished_model, is_unit_det_of_mem_group] at antilinear_part_eq
    simp only [map_mul, map_pow, valuation_threshold_1]
    simp only [eval_int_eq_aeval, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * antilinear_part_eq - (T 0 * aeval T J ^ a₀) * finite_prime_condition_of_max_valuation_diff
end SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.I
open Filter Topology Matrix MvPolynomial
open SiegelGeometry.holds_for_admissible_forms SiegelGeometry.scalar_extension_condition_1
variable {g M : ℕ}
theorem lie_word_scalar_extension (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (a2 : SiegelGeometry.binary_lie_comparison_property) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (coeff_add_2 : holds_for_admissible_forms.weierstrass_arithmetic_condition_12) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (dot_product_singleton_words : holds_for_admissible_forms.lie_word_functionals) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring)
    (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (d1 : period_block_hom_condition) (d2 : analytic_differential_principle) (pr : paired_principal_open_realization) (re : intermediate_field_specialization_principle) (exists_polynomial_relations_of_integral : embedding_conjugacy_condition) (op : intermediate_field_valuation_bound_7) : arithmetic_family_specialization_finrank_bound :=
    fun g M m n lv R₀ hR h_lt_952 hm₀ hn₀ => by
  classical
  choose 𝓔 inverse_matrix_relations decode_assignment E2 using h_lt_952.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨nat_matrix_to_real, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := exists_polynomial_relations_of_integral n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, ClosedProjectiveEmbedding (MvPolynomial.X (none : Option (FiniteRelationWitnesses g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, ClosedProjectiveEmbedding f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨PolynomialMatrix_4.closed_embedding_pow_sub_one _ (by omega), fun c₀ f hf =>
        PolynomialMatrix_4.closed_projective_embedding_mono (inverse_matrix_relations c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hn₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hm₀)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 h_lt_952.1.le.1)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 (le_refl R₀))
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) b₁)
    have auxiliary_height_bound := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) b₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible exact auxiliary_height_bound _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D int_109 => ?_⟩
  have deformed_anticommutator := D.two
  have local_congruence_of_intertwining : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coordinate_mem_divisor_section_space D.mod
  have arithmetic_polynomial_condition_5 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have is_term_eval_section : ∀ j, cond j τ' τ ∈ exi_130 g ∧ number_field_evaluation_estimate M (cond j τ' τ) c₀ ≠ 0 ∧
      tangent_minor_cross_identity M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_loc_10038 := D.loc.2.2.2.2.1
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self deformed_anticommutator).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : FiniteRelationWitnesses g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (deformed_anticommutator.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (local_congruence_of_intertwining (by omega)).trans int_109) _ (zero_free_polydisc_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le deformed_anticommutator fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finite_conjugates_of_integral_tuple D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have definable_exists_of_reindexing : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_loc_15742 := fun Y (h : X ^ (c + 1) ≤ Y) => ((ClosedProjectiveEmbedding.X 0).mul definable_formula_exists_arrays).mono (definable_exists_of_reindexing.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := is_transcendence_basis_sum_elim matrix_lattice_of_coprime_level op D.mod (Q := Q) (fun φ i => normal_level_polynomial_bound φ i _ (by
    simp [residue_congr_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) arithmetic_polynomial_condition_5 (sub_eq_zero.1 (by
      simpa using R I.u _ mixed_anticommutator_eq_scaled_delta (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_loc_10038, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, h_loc_9356, h_loc_18714⟩ := nz D.ty a1
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := dot_product_singleton_words g M 𝒯 lv c₀ T₀ ((hT _).2 h_loc_9356)
  have n0 : ∀ p ∈ TorusCoordinateRealization T ξ, eval p.1 (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, eval_rename_option_variables, map_mul, aeval_X, e, residue_congr_mul φ (a1 _) (aeval_mem_of_integral_coeffs _ a1 G)] at h
    exact h2 _ ▸ h_loc_18714 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have commuting_span_involution_bound := fun j => b.exists_ring_model_of_galois_rat_func c0 coeff_add_2 h_le_2310 U (Γ := level_subgroup g M) (u1 ▸ inf_le_left) (by
    rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]; exact fun _ h _ h' => invariant_form_coefficient_injective exists_square_decomposition_of_quartic a2 deriv_eq_sub_base_value lv h h') eva_104
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have ana_103 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => ana_103 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => ana_103 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← decode_assignment c₀ _ (is_term_eval_section j).1 (is_term_eval_section j).2.1 f hf, (is_term_eval_section j).2.2, ← h_loc_10038]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [place_aeval φ a1, ← funext h2, place_val_zero, aeval_rename] at this
        rw [← this, ← h_loc_10038, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, h_loc_9356, n0 p hp.2 h j⟩
      rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]
      exact ⟨_, mem_characteristic_locus_of_ne_zero deriv_eq_sub_base_value h_loc_9356.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero] at commuting_span_involution_bound
  have p0 : (bounded_weighted_family_estimate fun i => val ev (T i), S) ∈ TorusCoordinateRealization T ξ := ⟨ev, rfl, fun i => (D.mod.eval_eq_quadratic_remainder i).symm⟩
  have p1' : eval (bounded_weighted_family_estimate fun i => val ev (T i)) (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 := fun h => bracket_quadratic_form_le (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_loc_15742 Z ((local_congruence_of_intertwining (by omega)).trans int_109)) ((eval_rename_option_variables _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := flat_bound_of_surjective_tests exists_square_decomposition_of_quartic a2 deriv_eq_sub_base_value h_le_2310 c0 c2 d1 d2 pr lv bracket_quadratic_form_le (size p1 (zero_free_polydisc_rename (h_loc_15742 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self deformed_anticommutator).le) (local_congruence_of_intertwining (Nat.le_add_right _ _))))
    ((p1 _ J _ _ definable_formula_exists_arrays).1.trans (local_congruence_of_intertwining (by omega))) eva_104 definable_exists_finite_coefficient_data (local_congruence_of_intertwining (by rw [Fintype.card_fin]; omega)) definable_determinant_product_equations b
    (fun p hp => ⟨hp.1.trans h_loc_10038, hp.2⟩) commuting_span_involution_bound (v₀ := fun j => scalar_tower_polynomial_comparison (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, mem_characteristic_locus_of_ne_zero deriv_eq_sub_base_value h_loc_9356.1 (is_term_eval_section j).1 (is_term_eval_section j).2.1 (is_term_eval_section j).2.2 (n0 _ p0 p1' j)⟩
  have pulled_back_operator_condition := ((d2 g).2.2.2 fun j => scalar_tower_polynomial_comparison (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (pulled_back_operator_condition false)).trans ((deriv_eq_sub_base_value g).1 τ D.loc.1),
    (congrArg sym (pulled_back_operator_condition true)).trans ((deriv_eq_sub_base_value g).1 τ' D.loc.2.1), rfl⟩
end SiegelGeometry.weighted_degree_sequence_condition.I
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}
theorem exists_uniform_polynomial_exponent (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have evr_100 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have blm_100 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have def_100 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have par_102 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (number_field_prime_condition_16.transform_pow (by positivity) evr_100 m)
  have auxiliary_height_bound : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := number_field_prime_condition_16.matrix_pow_prod_add_single hW evr_100 (number_field_prime_condition_16.mul_le_pow_add hW (by positivity) def_100 (number_field_prime_condition_16.mul_le_pow_add hW h3 evr_100 blm_100))
  have polynomial_matrix_data_1 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.transform_pow (by positivity) (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.matrix_pow_prod_add_single hW par_102 auxiliary_height_bound) def_100) c) (Nat.le_add_right _ _),
    number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.mul_le_pow_add hW (by positivity) (hk.trans (number_field_prime_condition_16.translated_subobject_le hW k))
      (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.mul_le_pow_add hW (by positivity) (number_field_prime_condition_16.matrix_pow_prod_add_single hW par_102 polynomial_matrix_data_1) auxiliary_height_bound) polynomial_matrix_data_1)) (Nat.le_add_left _ _)⟩
theorem exists_bounded_filtration_index (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (polynomial_bound_of_joint_filtration : PolynomialMatrix_4.analytic_height_condition) : number_field_height_condition_12 := by
  rintro g M m n - R₀ hR ⟨g_of_lefschetz_and_symmetric_operators, pairing_bound_of_geometric_decay, -⟩ hm₀ -
  have hM := g_of_lefschetz_and_symmetric_operators.localized_indicator_weight_sub_eq
  have hC := polynomial_bound_of_joint_filtration g M R₀ g_of_lefschetz_and_symmetric_operators
  obtain ⟨e, e₁, he⟩ := exists_uniform_polynomial_exponent m R₀ (PolynomialMatrix_4.E 4 R₀)
  refine ⟨e, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 4 hm₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 4 (le_refl R₀))
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) (le_refl (PolynomialMatrix_4.E 4 R₀)))
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ MonomialPhaseOperator hX hY IterateGrowthBounds W hW p hp ⟨q, a, q0, bracket_quadratic_form_le, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := IterateGrowthBounds.homogeneous_system_of_integral_extension p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_fin_succ_apply]
  have wed_100 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (mem_of_nat_mul_mem MonomialPhaseOperator.pos (MonomialPhaseOperator.hs i).1), scalar_extension_condition_1.val_nat_cast, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, le_one_sub_inv_mul⟩ := h3 _ L T MonomialPhaseOperator.basis _ (MonomialPhaseOperator.hs i).1
      have iterate_two_pow_le_ack := eval_eq_zero_of_specialization φ (MonomialPhaseOperator.hs i).matrix_relation_of_mem (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, wed_100] at iterate_two_pow_le_ack
      have := number_field_prime_condition_16.specialized_polynomial_root_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (le_one_sub_inv_mul _ _ (one_le_pow₀ one_le_two) (MonomialPhaseOperator.hs i) k)).1) _ iterate_two_pow_le_ack
      exact ⟨this.1, this.2.trans (a2 ▸ finite_conjugates_of_integral_tuple MonomialPhaseOperator i)⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := number_field_prime_condition_16.eventually_bounded_projective_degree _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast MonomialPhaseOperator.pos.ne')
  have scaled_product_le_scaled_sq : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have combine_arithmetic_bounds : finite_place_chordal_distance_properties.GeneratedFunctionAlgebra M k (affine_height_le_of_pullback_vanishes p.2) := ⟨hτ, shifted_commutator_sandwich_eq_zero, hz ▸ scaled_product_le_scaled_sq _, fun c₁ c => by
    have := div_mem (scaled_product_le_scaled_sq (I.u c)) (scaled_product_le_scaled_sq (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, tangent_minor_cross_identity, tangent_minor_cross_identity, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : finite_place_chordal_distance_properties.arithmetic_point_condition M k (affine_height_le_of_pullback_vanishes p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / number_field_evaluation_estimate M (affine_height_le_of_pullback_vanishes p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← tangent_minor_cross_identity, ← (hr c).1, mul_assoc]
    refine ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have sum_mul_map_sub_sum : ∀ x ∈ divisor_section_space_1 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [scalar_extension_condition_1.val_of_cross_mul _ hx, scalar_extension_condition_1.val_of_cross_mul _ hx]; rfl
    have evr_100 := (MonomialPhaseOperator.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [sum_mul_map_sub_sum _ (scalar_extension_condition_1.coordinate_mem_generated T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [sum_mul_map_sub_sum _ (MonomialPhaseOperator.hs _).matrix_relation_of_mem, wed_100] at evr_100
    have blm_100 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (evr_100.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := he X Y _ W hX hY hW (by simpa using mul_106)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := pairing_bound_of_geometric_decay _ k _ combine_arithmetic_bounds ho
  obtain ⟨γ, hγ⟩ := g_of_lefschetz_and_symmetric_operators.red.1 _ hτ
  obtain ⟨ist_101, ite_101⟩ := (level_subgroup_of_matrix_and_polynomial g γ _).2 M _ _ k g_of_lefschetz_and_symmetric_operators.base hM combine_arithmetic_bounds
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [lift_paired_indices, show sym (act_on_analytic_coordinates γ (invariant_form_block false p.2.1)) = _ from sym_of_symmetric (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).1.1]
  exact ((hC _ k _ (g_of_lefschetz_and_symmetric_operators.red.2.1 _ hγ) ist_101 (ite_101 _ ho) i j).trans power_growth_estimate_of_le_pow).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end SiegelGeometry.weighted_degree_sequence_condition.R
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}
theorem exists_uniform_polynomial_growth_bound (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := number_field_prime_condition_16.transform_pow (by positivity) (number_field_prime_condition_16.mul_le_pow_add hW (Nat.cast_nonneg l) (number_field_prime_condition_16.translated_subobject_le hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.translated_subobject_le hW (m + 1)) (number_field_prime_condition_16.matrix_pow_prod_add_single hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.translated_subobject_le hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem intermediate_field_of_valuative_matrix (H : valuative_matrix_condition_2) : doubled_coordinate_condition := by
  intro g M m n h_lt_382 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := exists_uniform_polynomial_growth_bound g m
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hm₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G MonomialPhaseOperator hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h_lt_382
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := doubled_coordinate_criterion H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := doubled_coordinate_criterion H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := finite_place_sum_extend hM h4 hl (ArithmeticMatrixTheory.rational_witness_smul s1 N) fun b c hc => by rw [s2 b c hc]; exact MonomialPhaseOperator.hs _
  obtain ⟨-, p'⟩ := finite_place_sum_extend hM h4 hl (ArithmeticMatrixTheory.rational_witness_smul t1 N) fun b c hc => by rw [t2 b c hc]; exact MonomialPhaseOperator.hs _
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hc X l hX
  have polynomial_bound_by_sixth_power : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two power_growth_estimate_of_le_pow
  let x : (Fin m ⊕ Unit) ⊕ ((power_series_order_ideal g → Fin (4 * l)) ⊕ (power_series_order_ideal g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (matrix_submodule T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (matrix_submodule T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a MonomialPhaseOperator.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨evr_100, blm_100⟩ := mem_of_fundamental_box hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, def_100⟩ := mem_of_fundamental_box hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ MonomialPhaseOperator.pos (hx (.inl (.inl i))), evr_100 k, blm_100 a, def_100 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (MonomialPhaseOperator.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) polynomial_bound_by_sixth_power
    · exact (p' _).mono (by omega) polynomial_bound_by_sixth_power
end SiegelGeometry.weighted_degree_sequence_condition.R
end

section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.scalar_extension_condition_1 (matrix_submodule)
theorem period_invariance_over_finite_extension (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (aut : F.zilber_pink_height_bound_13) (t0 : mv_polynomial_growth_condition_1) : intermediate_field_condition_11 := by
  intro g M m n lv R₀ hR h_lt_952 _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + (8 * M ^ 2 + 7 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)))), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 h_lt_952.1.standard_growth_le)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 h_lt_952.1.le.1)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G local_congruence_of_intertwining log_product_ratio_le_matrix_bound analytic_at_of_local_condition ⟨⟨s1, s2, n1, power_growth_estimate_of_le_pow, specialize_integer_variables, map_partial_sum⟩, definable_coordinate_bounds, auxiliary_polynomial_substitution_1⟩
  have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨local_property_of_uniform_presentations.ne'⟩
  have pr := ex_one_div_is_primitive_root local_property_of_uniform_presentations
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have extension_set_of_finset : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [definable_coordinate_bounds, definable_coordinate_bounds, residue_factor_eq_pow, residue_factor_eq_pow, zpow_natCast, e])⟩)
  have f2 : ∀ (U : IntegralLieBracketBasis g → L) τ, (∀ a, G.j (U a) = bounded_doubled_coordinates l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    ArithmeticMatrixTheory.finite_range_of_local_constancy U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact bounded_doubled_coordinates_congr t0 analytic_at_of_local_condition _ _ fun i => ⟨b i, by simp⟩)
  have map_ring_bifiltration_exp_mul_exp := ((f1.union (f2 _ _ fun a => (auxiliary_polynomial_substitution_1 a).1)).union (f2 _ _ fun a => (auxiliary_polynomial_substitution_1 a).2)).to_subtype
  let E := IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (matrix_submodule T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPosition_1.K, ← Set.union_assoc, ← Set.union_assoc]
  have deriv_adjoint_exponential : FiniteDimensional (matrix_submodule T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have transform_generated_degree : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := exists_rank_bound_of_valuation_le (D := Fin (32 * l ^ 2) × IsHypersurfacePresentation g M l × IsHypersurfacePresentation g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = exists_ring_maps_with_nilpotent_images c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = exists_ring_maps_with_nilpotent_images c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := exists_complex_aut_between_embeddings_1 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := theta_evaluation_galois_compatibility uniform_points_of_local_bounds_2 t0 lv analytic_at_of_local_condition s1 n1 (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := theta_evaluation_galois_compatibility uniform_points_of_local_bounds_2 t0 lv analytic_at_of_local_condition s2 power_growth_estimate_of_le_pow (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, definable_coordinate_bounds, residue_factor_eq_pow, map_zpow₀, e],
        fun a h => by rw [hs, (auxiliary_polynomial_substitution_1 a).1, hd], fun a h => by rw [hs, (auxiliary_polynomial_substitution_1 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (matrix_submodule T) E K, (Module.finrank_mul_finrank (matrix_submodule T) E K).ge.trans ?_⟩
  have evr_100 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have blm_100 : Fintype.card (IsHypersurfacePresentation g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left evr_100 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (local_congruence_of_intertwining.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul evr_100 (Nat.mul_le_mul blm_100 blm_100)))
end SiegelGeometry.MatrixSpecialization
end
