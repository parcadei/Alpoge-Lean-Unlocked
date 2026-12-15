import P.ExistsAlgEquivOfFixedValues_M59355

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
variable {n r : ℕ} {L : IntegralLieBracket n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : complex_coordinate_condition n ℝ}

theorem of_real_re_apply_eq_of_star_eq (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) {a : ℂ} (m : a ∈ E) (s : star a = a) : ((σ a).re : ℂ) = σ a :=
  conj_eq_iff_re.1 ((cm.2.2 σ a m).2.symm.trans (congrArg σ s))
theorem mem_quotient_relations_trans {y z : complex_coordinate_condition n ℝ} (a : y ∈ prime_quotient_substitution_relations L J) (b : z ∈ prime_quotient_substitution_relations L y) : z ∈ prime_quotient_substitution_relations L J := (connectedComponentIn_eq a).ge b

theorem eventually_exists_algebraic_model {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} (t : IndicatorDecomposition L E A e f c) (cm : complex_matrix_function_condition E) {i : Fin r} (Ne : growth_ideal L (e i))
    (Nf : growth_ideal L (f i)) {x l : ℂ} (x1 : x ∈ E) (deformed_anticommutator : star x = x) (l1 : l ∈ E) (exists_square_decomposition_of_quartic : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ) (c' : Fin r → ℂ), IndicatorDecomposition L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ eventually_zero_of_wronskian_eq_zero L e f, g v ∈ eventually_zero_of_wronskian_eq_zero L e f) ∧ eventually_zero_of_wronskian_eq_zero L e f ≤ eventually_zero_of_wronskian_eq_zero L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : InvariantTensorStabilizer) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.weighted_product_bound, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have chart_repr_eventually_eq_comp : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, action_preserves_bracket (Ne.smul _), action_preserves_bracket (Nf.smul _)]
  have h_loc_384 : ∀ v, GeneratedFunctionAlgebra E v → GeneratedFunctionAlgebra E (g v) := fun v a =>
    by rw [hg]; exact generated_algebra_closed_under_action ((t.matrix_coordinate_polynomial_of_nondegenerate i).smul (mul_mem (t.block_matrix_complexity_bound i cm) x1)) (generated_algebra_closed_under_action ((t.mul_idempotent_both i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, growth_ideal L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := opposite_actions_cancel (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S exists_alg_equiv_of_fixed_values (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (grading_compatibility_of_conjugation rfl hf hl (t.adjoint_intertwining i)).1⟩, exists_root_action_scalar rfl hf hl Nf (t.lie_generators_eq_smul i j d) (t.weighted_product_bound j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), directional_derivative_eq_mul_variable, directional_derivative_eq_mul_variable, map_smul_semilinear, map_smul_semilinear, t.matrix_transform_bound_mono_1, t.matrix_transform_bound_mono_1, t.sf, mem_even_theta, mem_even_theta, star_mul', star_mul', deformed_anticommutator, exists_square_decomposition_of_quartic, t.siegel_lattice_integrality, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.annihilate_creation_prod_of_vanish i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have mul_idempotent_both := fun a : ℂ => (eventually_zero_of_wronskian_eq_zero L e f).smul_mem a (basis_vector_mem i)
  have matrix_coordinate_polynomial_of_nondegenerate := fun a : ℂ => (eventually_zero_of_wronskian_eq_zero L e f).smul_mem a (coordinate_mem_generated_set i)
  refine ⟨g, c', ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => h_loc_384 _ (t.mul_idempotent_both j),
    fun j => h_loc_384 _ (t.matrix_coordinate_polynomial_of_nondegenerate j), hc, fun a b => ?_, fun a b d => ?_⟩, chart_repr_eventually_eq_comp, fun v a => Set.mem_of_eq_of_mem (hg v) (variable_mem_neg_weight mem_span_pow_mono (matrix_coordinate_polynomial_of_nondegenerate _) (variable_mem_neg_weight mem_span_pow_mono (mul_idempotent_both _) a)),
    fun v a => ?_, (hg _).trans (grading_compatibility_of_conjugation rfl hf hl (t.adjoint_intertwining i)).2, fun σ z v a map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le => ?_⟩
  · simp only [Function.comp, ← chart_repr_eventually_eq_comp, t.he, map_smul]
  · simp only [Function.comp, ← chart_repr_eventually_eq_comp, t.lie_generators_eq_smul a b d, map_zero]
  · have : g _ ∈ eventually_zero_of_wronskian_eq_zero L (g ∘ e) (g ∘ f) := valuation_mixed_terms_le (lie_submodule_comap chart_repr_eventually_eq_comp mem_span_pow_mono) (fun j => ⟨basis_vector_mem j, coordinate_mem_generated_set j⟩)
      (variable_mem_neg_weight mem_span_pow_mono (neg_mem (mul_idempotent_both (x * l))) (variable_mem_neg_weight mem_span_pow_mono (neg_mem (matrix_coordinate_polynomial_of_nondegenerate (c i * x))) a))
    rwa [hg, opposite_actions_cancel (Ne.smul _), opposite_actions_cancel (Nf.smul _)] at this
  · rw [hg, directional_derivative_eq_mul_variable, directional_derivative_eq_mul_variable, bracket_action_commute_of_bracket_zero (by rw [map_smul_semilinear, map_smul, determinant_product_equations_of_fintype, smul_zero]), bracket_action_commute_of_bracket_zero (by rw [map_smul_semilinear, map_smul, map_zeta_ratio_inv_action, smul_zero]), unit_equation_ratio_height_le,
      map_smul (X L _), map_smul (X L _)]

section
variable (cm : complex_matrix_function_condition E) (P : ComplexVectorPairData L J E A ⊤) (σ : InvariantTensorStabilizer) (i : Fin r)
theorem bra_100 (j : Fin r) : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.e j)) = (A j i : ℂ) • S σ (P.e j) := by
  rw [← action_map_binary_operation, (exi_200 P).he, map_smul_semilinear, map_intCast]
theorem bracket_cartan_lowering : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.f i)) = -(2 : ℂ) • S σ (P.f i) := by
  rw [← action_map_binary_operation, (exi_200 P).weighted_product_bound, (exi_200 P).two, map_smul_semilinear, map_neg, map_intCast]; simp
include cm
theorem rat_func_derivation_identity {y : complex_coordinate_condition n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension L) (a : ∀ z ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, B L (block_mem_lie_algebra_iff y) (S σ z) = B L (block_mem_lie_algebra_iff J) (S σ z)) (m : P.μ σ i ≠ 0) :
    (P.μ σ i : ℂ) ^ 2 = 1 ∧ 0 < (σ (P.c i)).re ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * (σ (P.c i)).re * q ^ 2 = 1 → ∃ y' ∈ prime_quotient_substitution_relations L y,
      block_mem_lie_algebra_iff y' = block_mem_lie_algebra_iff y + (P.μ σ i * I / 2) • ((p - 1 : ℂ) • S σ (B L (P.e i) (P.f i)) -
        (2 * q : ℂ) • (S σ (P.e i) - ((σ (P.c i)).re : ℂ) • S σ (P.f i))) := by
  have t := exi_200 P
  have rc := of_real_re_apply_eq_of_star_eq cm σ (t.block_matrix_complexity_bound i cm) (t.siegel_lattice_integrality i)
  exact rational_function_derivation_identity hy (action_map_binary_operation σ (P.e i) (P.f i)).symm (by rw [bra_100, t.two]; simp) (bracket_cartan_lowering P σ i) (by rw [(t.mul_idempotent_both i).ope_100 cm, t.matrix_transform_bound_mono_1, map_smul_semilinear, rc])
    (by rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).ope_100 cm, t.valuation_of_directional_difference, map_neg]) (by rw [a _ (basis_vector_mem i), con_105]) (by rw [a _ (coordinate_mem_generated_set i), transformed_vector_eigenvalue P cm]) (stabilizer_map_ne_zero (t.lie_residual_commutes i))
    (fun z => (map_ne_zero σ).2 (t.annihilate_creation_prod_of_vanish i) (by rw [← rc, z, ofReal_zero])) m
theorem growth_ideal_of_square_eq_one (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (m1 : (P.μ σ i : ℂ) ^ 2 = 1) : growth_ideal L (P.e i) ∧ growth_ideal L (P.f i) := by
  have t := exi_200 P
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans m1) with k | k
  · have a := (growth_of_negative_imaginary_weight blo_104 ((transformed_vector_eigenvalue P cm σ i).trans (by rw [k, mul_one]))).exists_alg_equiv_of_fixed_values σ.symm
    rw [symm_action_action] at a
    have b := (a.exists_alg_equiv_of_fixed_values exists_alg_equiv_of_fixed_values).smul (P.c i)
    rw [t.sf, smul_inv_smul₀ (t.annihilate_creation_prod_of_vanish i)] at b
    exact ⟨b, a⟩
  · have a := (growth_of_negative_imaginary_weight blo_104 ((con_105 P σ i).trans (by rw [k, mul_neg_one]))).exists_alg_equiv_of_fixed_values σ.symm
    rw [symm_action_action] at a
    have b := (a.exists_alg_equiv_of_fixed_values exists_alg_equiv_of_fixed_values).smul (P.c i)⁻¹
    rw [t.matrix_transform_bound_mono_1, inv_smul_smul₀ (t.annihilate_creation_prod_of_vanish i)] at b
    exact ⟨a, b⟩
open Classical in
theorem exists_bounded_integral_realization {c : ℂ} (block_matrix_complexity_bound : c ∈ E) (cr : star c = c) (c1 : 0 < (σ c).re) (T : Finset InvariantTensorStabilizer) : ∃ x ∈ E, ∃ l ∈ E, star x = x ∧ star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if PadicComplexValuation E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, -⟩ := height_data_reindex cm
  have rc := fun σ => of_real_re_apply_eq_of_star_eq cm σ block_matrix_complexity_bound cr
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ : ∃ x ∈ E, star x = x ∧ 1 < (σ c).re * (σ x).re ^ 2 ∧
      ∀ ρ ∈ T, ¬ PadicComplexValuation E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
    obtain ⟨s, q, a, b⟩ := level_presentation_criterion T (fun σ => (σ θ).re) (fun σ => (σ c).re) (t₀ := (σ θ).re) c1
    have k : ∀ σ : InvariantTensorStabilizer, (σ (s / (θ - q))).re = s / ((σ θ).re - q) := fun σ => by
      rw [map_div₀, map_sub, map_ratCast, map_ratCast, ← of_real_re_apply_eq_of_star_eq cm σ h_le_4518 h_loc_18791]; norm_cast
    exact ⟨s / (θ - q), div_mem (SubfieldClass.ratCast_mem E s) (sub_mem h_le_4518 (SubfieldClass.ratCast_mem E q)),
      by rw [star_div₀, star_sub, h_loc_18791, star_ratCast, star_ratCast], by rwa [k], fun ρ m p => by
        rw [k]; exact b ρ m fun z => p (h_loc_8123 _ _ (by rw [← of_real_re_apply_eq_of_star_eq cm ρ h_le_4518 h_loc_18791, ← of_real_re_apply_eq_of_star_eq cm σ h_le_4518 h_loc_18791, z]))⟩
  have reindex_sum_matrix := fun σ => of_real_re_apply_eq_of_star_eq cm σ x1 deformed_anticommutator
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem block_matrix_complexity_bound (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, deformed_anticommutator, cr], inv_mul_cancel₀ fun z =>
      cubic_parameter_bound.ne (ofReal_injective (by push_cast; rw [rc, reindex_sum_matrix, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨x, x1, l, l1, deformed_anticommutator, exists_square_decomposition_of_quartic, hl, fun ρ m ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, reindex_sum_matrix, of_real_re_apply_eq_of_star_eq cm ρ l1 exists_square_decomposition_of_quartic]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ block_matrix_complexity_bound cr, ← p _ x1 deformed_anticommutator] at cubic_parameter_bound
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (delta_le_initial_mul_pow_two ρ m p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
end

theorem tendsto_of_flat_valuation_transfer (cm : complex_matrix_function_condition E) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (P : ComplexVectorPairData L J E A ⊤) (F : P.Full_1) (σ₀ : InvariantTensorStabilizer) (i : Fin r) :
    ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ PadicComplexValuation E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn blo_104, P, F, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, T, T1, adjoint_translation_formula⟩ := height_data_reindex cm
  have t := exi_200 P
  replace F : ProjectiveThetaUniformization L E P.e P.f := F
  have rc := fun σ => of_real_re_apply_eq_of_star_eq cm σ (t.block_matrix_complexity_bound i cm) (t.siegel_lattice_integrality i)
  obtain ⟨m1, c1, -⟩ := rat_func_derivation_identity cm P σ₀ i blo_104 (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := growth_ideal_of_square_eq_one cm P σ₀ i blo_104 m1
  obtain ⟨x, x1, l, l1, deformed_anticommutator, exists_square_decomposition_of_quartic, hl, xl⟩ := exists_bounded_integral_realization cm σ₀ (t.block_matrix_complexity_bound i cm) (t.siegel_lattice_integrality i) c1 T
  have reindex_sum_matrix := fun σ => of_real_re_apply_eq_of_star_eq cm σ x1 deformed_anticommutator
  have partial_derivative_relations := fun σ => of_real_re_apply_eq_of_star_eq cm σ l1 exists_square_decomposition_of_quartic
  obtain ⟨g, c', t', chart_repr_eventually_eq_comp, inv_mem_and_exists_lift, polynomial_coordinate_error, weierstrass_polynomial, exists_factorial_unit_threshold_of_std⟩ := eventually_exists_algebraic_model t cm Ne Nf x1 deformed_anticommutator l1 exists_square_decomposition_of_quartic hl
  obtain ⟨ε, hε⟩ : ∃ ε : InvariantTensorStabilizer → ℝ, ∀ σ, ε σ = if PadicComplexValuation E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : InvariantTensorStabilizer → complex_coordinate_condition n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := bracket_mem (L := L) (basis_vector_mem (e := P.e) (f := P.f) i) (coordinate_mem_generated_set i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, B L (block_mem_lie_algebra_iff J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (block_mem_lie_algebra_iff J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ PadicComplexValuation E ρ σ := fun p => d (adjoint_translation_formula ρ (s k) σ m (p θ h_le_4518 h_loc_18791) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.adjoint_commutator_estimate F p hW w, t.adjoint_commutator_estimate F p (inv_mem_and_exists_lift _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ prime_quotient_substitution_relations L J, block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn blo_104, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, mixed_anticommutator_eq_scaled_delta, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (rat_func_derivation_identity cm P σ i (connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', mem_quotient_relations_trans mixed_anticommutator_eq_scaled_delta a, b.trans ?_⟩
      push_cast
      simp only [weierstrass_polynomial, map_sub, map_smul_semilinear, map_mul, map_one, map_ofNat, rc, reindex_sum_matrix, partial_derivative_relations]
      module
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (block_mem_lie_algebra_iff y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if PadicComplexValuation E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := exists_factorial_unit_threshold_of_std σ (block_mem_lie_algebra_iff J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [chart_repr_eventually_eq_comp, action_map_binary_operation, map_smul, map_smul_semilinear, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (inv_mem_and_exists_lift _ (basis_vector_mem j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, bra_100, bracket_cartan_lowering, con_105, transformed_vector_eigenvalue P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ PadicComplexValuation E σ (.refl ℂ) → ∀ u ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, ∀ v ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.adjoint_commutator_estimate F p (inv_mem_and_exists_lift u a) (inv_mem_and_exists_lift v b) :)
  have k := t'.mk' cm P.operator_relations_of_anticommutation (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (basis_vector_mem a) _ (basis_vector_mem b),
    F' σ p _ (basis_vector_mem a) _ (coordinate_mem_generated_set b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if PadicComplexValuation E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (polynomial_coordinate_error (basis_vector_mem j))) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  · obtain ⟨P', a, b⟩ := k
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := h_loc_8123 _ _ p
  have q : PadicComplexValuation E ρ σ₀ ↔ PadicComplexValuation E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.exists_rescaled_parameter_bounds cm with k | k
  · rw [(t'.mul_idempotent_both j).congr k, theta_ratio_product_eq P k]; exact hd σ m j
  · rw [(t'.mul_idempotent_both j).conj k, mu_conjugate_eq_neg P k]
    refine (negative_weight_eigenvalue (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring

theorem exists_eventual_affine_exponent (cm : complex_matrix_function_condition E) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (P : ComplexVectorPairData L J E A ⊤) (F : P.Full_1) (σ₀ : InvariantTensorStabilizer) {μ : Fin r → ℤ} (w : complex_parameter_condition_1 A (P.μ σ₀) μ) :
    ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧ P'.μ σ₀ = μ ∧ ∀ σ, ¬ PadicComplexValuation E σ σ₀ → P'.μ σ = P.μ σ := by
  obtain ⟨m, o, rfl⟩ := w
  induction o with
  | z => exact ⟨J, mem_connectedComponentIn blo_104, P, F, by simp, fun _ _ => rfl⟩
  | s m i _ ih =>
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, b, c⟩ := ih
    obtain ⟨z, map_zeta_ratio_inv_action, P'', a', b', c'⟩ := tendsto_of_flat_valuation_transfer cm (connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta) P' a σ₀ i
    refine ⟨z, mem_quotient_relations_trans mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action, P'', a', funext fun j => ?_, fun σ p => (c' σ p).trans (c σ p)⟩
    rw [b', b, vecMul_transpose, mulVec_add, ← sub_sub]
    exact congrArg _ (dotProduct_single (A j) _ i).symm

theorem move : valuation_subring_extension_condition := fun n L J blo_104 E r A P cm F μ w h => by
  classical
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, T, T1, adjoint_translation_formula⟩ := height_data_reindex cm
  have ind : ∀ T' ⊆ T, ∃ y ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L y E A ⊤, P'.Full_1 ∧ ∀ σ ∈ T, P'.μ σ = if σ ∈ T' then μ σ else P.μ σ :=
    fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn blo_104, P, F, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, b⟩ := ih s
      obtain ⟨z, map_zeta_ratio_inv_action, P'', a', b', c'⟩ := exists_eventual_affine_exponent cm (connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta) P' a σ (μ := μ σ)
        (by rw [b σ m, if_neg d]; exact w σ)
      refine ⟨z, mem_quotient_relations_trans mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action, P'', a', fun ρ k => ?_⟩
      obtain rfl | e := eq_or_ne ρ σ
      · rw [b', if_pos (Finset.mem_insert_self _ _)]
      · simp only [c' ρ fun p => e (adjoint_translation_formula ρ k σ m (p θ h_le_4518 h_loc_18791)), b ρ k, Finset.mem_insert, e, false_or]
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, b⟩ := ind T subset_rfl
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, funext fun ρ => ?_⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  rcases (h_loc_8123 _ _ p).exists_rescaled_parameter_bounds cm with k | k
  · rw [theta_ratio_product_eq P' k, b σ m, if_pos m]
    exact neg_injective ((h σ (σ.trans exists_alg_equiv_of_fixed_values) fun _ _ => rfl).symm.trans (h ρ _ fun u v => congrArg star (k u v).symm))
  · rw [mu_conjugate_eq_neg P' k, b σ m, if_pos m, h σ ρ k]

end finite_scale_index.LT.A
