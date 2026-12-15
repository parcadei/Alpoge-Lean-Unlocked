import P.ExistsNormalizedGenericPoint_M41977
import P.RationalFunctionDerivationIdentity_M40084
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open AlgebraicCoordinates_1 MvPolynomial Module IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal
noncomputable section
variable {ν : ℕ}

theorem app_100 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {A Λ d D B P c w e J X Q : Γ} {m k a r r' p q j s t ν : ℕ}
    (wei_121 : w ≠ 0) (constantZero_1 : B ≠ 0) (h0 : A ≤ w ^ (2 * r') * Λ)
    (h1 : Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) ≤ P)
    (h2 : D ^ (ν + 1) * B ^ (2 * (ν + 1) * a * r) = c * w ^ (k * r)) (hp : 34 * k * r = p + 2 * r' * m)
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r')
    (h3 : 1 ≤ w ^ (j * j) * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))) (h4 : B * X ^ s = Q)
    (ht : (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t) : (d * c ^ 34) ^ (j * j) * A ^ (m * (j * j)) ≤
      J ^ ((j + 2 * ν) * (j + ν) * p) * (P ^ (j * j) * Q ^ (q * (j * j)) * e ^ (2 * ν * j * p) * X ^ t) := by
  have a1 : d * c ^ 34 * A ^ m * w ^ p ≤ P * B ^ q := by
    calc _ ≤ d * c ^ 34 * (w ^ (2 * r') * Λ) ^ m * w ^ p := by gcongr
      _ = Λ ^ m * d * (c * w ^ (k * r)) ^ 34 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show k * r * 34 = p + 2 * r' * m by rw [← hp]; ring, pow_add]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) * B ^ q := by
        rw [← h2, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * (ν + 1) * a * r * 34 = a * r' * (ν + 1 + (ν + 1)) + q by linarith, pow_add,
          show (ν + 1) * 34 = 17 * (ν + 1 + (ν + 1)) by ring]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  generalize (j + 2 * ν) * (j + ν) = n at h3 ht ⊢
  generalize j * j = i at h3 ht ⊢
  calc _ ≤ (d * c ^ 34) ^ i * A ^ (m * i) * (w ^ i * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ n) ^ p :=
        le_mul_of_one_le_right' (one_le_pow_of_one_le' h3 p)
    _ = (d * c ^ 34 * A ^ m * w ^ p) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by
        simp only [mul_pow, ← pow_mul, mul_comm p i]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (P * B ^ q) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by gcongr
    _ = _ := by rw [ht, ← h4]; simp only [mul_pow, ← pow_mul, pow_add, mul_assoc s]; simp only [mul_comm, mul_left_comm, mul_assoc]
theorem scaled_rank_bound {ν a r r' : ℕ} (h : r' ≤ r) : 2 * (ν + 1) * a * r' ≤ 68 * (ν + 1) * a * r :=
  Nat.mul_le_mul (Nat.mul_le_mul_right a (by omega)) h
theorem linear_rank_estimate {n b r r' : ℕ} (h : r' ≤ r) : 2 * r' * (4 * n) ≤ 34 * (8 * n + b) * r := by
  have := Nat.mul_le_mul_left (8 * n) h
  nlinarith [Nat.zero_le (b * r), Nat.zero_le (n * r)]
theorem weighted_parameter_identity {ν p q s n a b r r' : ℕ} (hp : 34 * (8 * n + b) * r = p + 2 * r' * (4 * n))
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') (nonarchimedean_sum_le_one_mul : 4 * n = a * s) : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r := by
  zify at hp hq nonarchimedean_sum_le_one_mul ⊢
  linear_combination -(ν + 1 : ℤ) * hp + s * hq + (68 * (ν + 1) * r - 2 * (ν + 1) * r' : ℤ) * nonarchimedean_sum_le_one_mul
theorem quadratic_product_identity_1 {ν p q s b r j t : ℕ} (h : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r)
    (ht : t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p) :
    (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t := by
  zify at h ht ⊢
  linear_combination (j * j : ℤ) * h - ht
theorem quadratic_growth_dominates_linear_terms {ν j p c' Y a r' : ℕ} (hY : Y = (ν + 1) * (3 * ν + 2 * ν * ν)) (hj : j = p * (2 * ν * c' + Y) + 1) (ha : 0 < a)
    (hr : 0 < r') : 2 * ν * j * p * c' + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p + 1 ≤ a * r' * (j * j) := by
  have eventually_eq_of_equal_invariants : 0 < j := by omega
  have pair_eq_code_of_equality : j * j = j * (p * (2 * ν * c' + Y) + 1) := by rw [← hj]
  have transfer_of_algebraic_independent_images : (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ Y * j := by
    calc (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ (ν + 1) * (3 * ν * j + 2 * ν * ν * j) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ eventually_eq_of_equal_invariants) _)
      _ = Y * j := by rw [hY]; ring
  exact le_trans (by linarith [Nat.mul_le_mul_right p transfer_of_algebraic_independent_images]) (Nat.le_mul_of_pos_left (j * j) (Nat.mul_pos ha hr))
theorem combined_parameter_inequality {ν a b q r r' C : ℕ} (hC : C = 100 * (ν + 1) * 2 ^ ν) (norm_bound_operator_action : 4 * b ≤ a) (hr : r ≤ 2 ^ ν * r')
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') :
    (ν + 1 + (ν + 1)) * (r' * (2 * a + b)) + q + 34 * (ν + 1) * b * r + a * r' ≤ C * (a * r') := by
  have e1 := Nat.mul_le_mul_left ((ν + 1) * a) hr
  have e2 := Nat.mul_le_mul_left ((ν + 1) * b) hr
  have spe_100 := Nat.mul_le_mul_right ((ν + 1) * 2 ^ ν * r') norm_bound_operator_action
  have finite_prime_condition_of_max_valuation_diff := Nat.mul_le_mul_right ((ν + 1) * r') norm_bound_operator_action
  have integral_polynomial_hypothesis_of_aux_conditions := Nat.mul_le_mul_left ((ν + 1) * a * r') (Nat.one_le_two_pow (n := ν))
  have eval_zero_combination_eq_sq : a * r' ≤ (ν + 1) * a * r' := by nlinarith [Nat.zero_le (a * r')]
  rw [hC]
  linarith [Nat.zero_le ((ν + 1) * a * r' * 2 ^ ν), Nat.zero_le ((ν + 1) * a * r'), Nat.zero_le ((ν + 1) * b * r'),
    Nat.zero_le ((ν + 1) * b * 2 ^ ν * r')]
theorem eventually_empty_approximation_data (hV : number_field_extension_condition_16) (hν : 1 ≤ ν) (η : ℝ) (hη : 0 < η) : ∃ s₀, ∀ s ≥ s₀, IsEmpty (Data_1 ν s η) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 100 * (ν + 1) * 2 ^ ν := ⟨_, rfl⟩
  refine ⟨⌈(C : ℝ) / η⌉₊ + 1, fun s hs => ⟨fun d => ?_⟩⟩
  have := charZero_of_injective_algebraMap (algebraMap base_field d.σ.Q).injective
  have h_loc_3215 : (C : ℝ≥0∞) ≤ s * ENNReal.ofReal η := by
    rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_mul s.cast_nonneg]
    exact ofReal_le_ofReal ((div_le_iff₀ hη).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_of_succ_le hs))))
  have s0 : 0 < s := by omega
  obtain ⟨b₀, A, e, c, hA, hc, he, hg⟩ := d.null s0
  obtain ⟨c', hc'⟩ := ENNReal.exists_nat_gt hc
  obtain ⟨b, hb⟩ : ∃ b, b = (ν + 1) * b₀ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (b + 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (b + 2) * s := ⟨_, rfl⟩
  have recursive_bound_iff_norm_le : b + 2 ≤ n := hn ▸ Nat.le_mul_of_pos_right _ s0
  have nonarchimedean_sum_le_one_mul : 4 * n = a * s := by rw [ha, hn]; ring
  obtain ⟨g, g1⟩ := exists_basis_of_power_relations d.Φ d.hom A hA (2 * a) (8 * n + b) (by rw [← hb]; linarith)
  obtain ⟨g', g2⟩ := exists_basis_of_power_relations d.Φ d.hom A hA a (4 * n + b) (by rw [← hb]; linarith)
  rw [← hb] at g1 g2
  obtain ⟨c₁, c0, hc₁⟩ := evaluation_matrix_of_nonzero_determinant g
  let S := Finset.univ.biUnion fun a => (d.Φ a).coeffs
  have hS : ∀ x ∈ S, d.toEqu_100.GeneratedFunctionAlgebra x := fun x hx => by
    obtain ⟨a, -, h⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 h
    exact d.coef a α
  have hκ : ∀ a α, (d.Φ a).coeff α ∈ Subfield.closure (S : Set d.σ.Q) := fun a α => (eq_or_ne ((d.Φ a).coeff α) 0).elim
      (fun e => by rw [e]; exact zero_mem _) fun h =>
    Subfield.subset_closure (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, coeff_mem_coeffs _ h⟩)
  obtain ⟨c₀, hc₀, exists_uniform_valuation_bound_of_is_algebraic⟩ := d.toEqu_100.exists_joint_modular_model (ν := ν) hV S hS _ rfl
  obtain ⟨h_loc_21981, h_loc_17017⟩ := ENNReal.exists_nat_gt hc₀
  obtain ⟨z, E, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := d.auxiliary_polynomial_bounds_pow _ (d.prime_power_window_countable_closure S.countable_toSet hS).1 (d.prime_power_window_countable_closure S.countable_toSet hS).2
  obtain ⟨N₀, ⟨ε⟩⟩ := Finite.exists_equiv_fin (ExtendedLieSubalgebraData ν (4 * n + b))
  have d0 := fun t => embedding_coeff_field_closure ε g' E (fun i => z i t) (fun i a α => map_zeta_ratio_inv_action i (embedding_coeff_mem_subfield hκ (g2 _) α)) (fun i j h => determinant_product_equations_of_fintype i j h t)
    fun i => ((unit_equation_ratio_height_le i).1 t).2
  obtain ⟨τ, _, directional_valuation_bounds, a1, a2, a3⟩ := exists_valuation_product_decomposition d.σ (fun i => eval_sum_elim_eq_algebra_map_mul (z (ε i))) (fun i e => (ofReal_pos.2 hη).not_ge
    ((unit_equation_ratio_height_le (ε i)).2.trans_eq ((congrArg _ e).trans (d.σ.recursive_weight_const_eq_zero 0)))) Finset.univ
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card (ExtendedLieSubalgebraData ν (8 * n + b)) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = Fintype.card (ExtendedLieSubalgebraData ν (4 * n + b)) := ⟨_, rfl⟩
  rw [← hr] at hc₁
  have add_le_mul_add_div : r' ≤ r ∧ r ≤ 2 ^ ν * r' ∧ 0 < r' := ⟨by rw [hr, hr']; exact lie_data_card_mono (by omega), by rw [hr, hr']; exact lie_data_card_doubling_le n b,
    by rw [hr']; exact Fintype.card_pos_iff.2 ⟨⟨0, by simp⟩⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, 34 * (8 * n + b) * r = p + 2 * r' * (4 * n) := Nat.exists_eq_add_of_le' (linear_rank_estimate add_le_mul_add_div.1)
  obtain ⟨q, hq⟩ : ∃ q, 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r' :=
    Nat.exists_eq_add_of_le' (scaled_rank_bound add_le_mul_add_div.1)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (ν + 1) * (3 * ν + 2 * ν * ν) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = p * (2 * ν * c' + Y) + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p := ⟨_, rfl⟩
  have ind := Data_1.alg_100 _ (fun i => z i (.inl 0)) E (fun i => ⟨map_zeta_ratio_inv_action i, ((unit_equation_ratio_height_le i).1 (.inl 0)).1.1⟩) (fun i j h => determinant_product_equations_of_fintype i j h (.inl 0))
    fun i => ((unit_equation_ratio_height_le i).1 (.inl 0)).2
  choose D U p1 p2 projection_eq_of_bracket_eq_zero using fun i => exi_109 _ d.Φ d.hom hκ A hA (z i (.inl 0)) ((unit_equation_ratio_height_le i).1 (.inl 0)).1.1
    ((ind (i + 1)).comp (Prod.mk (Fin.last i)) (Prod.mk_right_injective _)) ((4 * n + 2 * a) * (j + ν) + 8 * n + b) j
      (by omega) (by nlinarith)
  have hb' : ∀ i t, has_bounded_valuation_representation d.σ (fun O => sup_coordinate_valuation O (z i t)) 1 ∧ has_bounded_valuation_representation d.σ (fun O => sup_coordinate_valuation O fun c => eval (z i t) (d.Φ c)) 1 := fun i t =>
    have h := ((unit_equation_ratio_height_le i).1 t).1
    have h0 : z i t ≠ 0 := fun e => one_ne_zero (h.1.symm.trans (congrFun e 0))
    ⟨⟨_, inferInstance, _, h0, fun _ => rfl, h.2.2.1⟩, _, inferInstance, _, fun e => h0 (d.eq_zero_of_residue_pairings _ (congrFun e)), fun _ => rfl,
      h.2.2.2⟩
  have key := exists_uniform_valuation_bound_of_is_algebraic ((j + 2 * ν) * (j + ν) * p * h_loc_21981 + 1) (fun i a => z i (.inl 0) a.succ) (fun i a => ((unit_equation_ratio_height_le i).1 (.inl 0)).1.2.1 _)
    (ind _) (fun i => D i) (fun i => U i) (fun i => p1 i) (fun i => p2 i) τ directional_valuation_bounds (fun _ => _) (4 * n * (j * j))
    ((j + 2 * ν) * (j + ν) * p) _ _ a1
    (fun i => ⟨pow_ne_zero (j * j) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => d0 t) (pow_ne_zero 34 c0)),
      ((((has_bounded_valuation_representation.witt_filtration_finset_prod fun t => has_bounded_valuation_representation.witt_filtration_finset_prod fun i => (((hb' (ε i) t).2.pow (2 * a)).mul ((hb' (ε i) t).1.pow b))).pow (j * j)).mul
        ((hb' i (.inl 0)).2.pow (q * (j * j)))).mul (he.pow (2 * ν * j * p))).mul ((hb' i (.inl 0)).1.pow t)⟩) fun O hO i => by
      have h_loc_12522 : ∀ q : ℚ, (q : d.σ.Q) ∈ O := fun q => map_ratCast (algebraMap base_field d.σ.Q) q ▸ hO q
      obtain ⟨u, hu, u1, ξ, β, exists_continuous_polynomial_divided_difference, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := projection_eq_of_bracket_eq_zero i O (e O) h_loc_12522 (hg O).1 (hg O).2.1 (hg O).2.2
      refine ⟨u, hu, u1, ?_⟩
      have s2 := Finset.prod_le_prod' fun t (_ : t ∈ Finset.univ) => rat_func_derivation_identity O g hν h_loc_12522 exists_continuous_polynomial_divided_difference g1 recursive_bound_iff_norm_le le_rfl (fun α => g' α)
        (fun α => ⟨g2 α, (g' α).2⟩) fun i => z (ε i) t
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← hr'] at s2
      rw [map_pow, map_mul, map_pow, map_prod]
      refine app_100 ((map_ne_zero _).2 exists_continuous_polynomial_divided_difference.ne) ((map_ne_zero _).2 exists_continuous_polynomial_divided_difference.beta_ne_zero_1) ?_ s2 ?_ hp hq definable_formula_exists_arrays bracket_quadratic_form_le ?_
      · rw [a2, Finset.prod_comm, pow_mul, hr', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod' fun i _ => block_det_valuation_le O _ exists_continuous_polynomial_divided_difference.ne _
      · rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hc₁ ξ exists_continuous_polynomial_divided_difference.ne,
          show FinitePlacePairing g (2 * a) ξ β = _ from Matrix.det_mul_column _ _, Finset.prod_const, Finset.card_univ, ← hr, mul_pow,
          mul_right_comm, ← pow_mul, ← pow_mul, show 2 * a * (r * (ν + 1)) = 2 * (ν + 1) * a * r by ring, ← mul_pow,
          inv_mul_cancel₀ exists_continuous_polynomial_divided_difference.beta_ne_zero_1, one_pow, one_mul]
        rfl
      · exact quadratic_product_identity_1 (weighted_parameter_identity hp hq nonarchimedean_sum_le_one_mul) ht
  have lo : ((C * (a * r' * (j * j)) : ℕ) : ℝ≥0∞) ≤ (4 * n * (j * j) : ℕ) * d.σ.recursive_weight_bound directional_valuation_bounds := by
    rw [show 4 * n * (j * j) = a * s * (j * j) by rw [nonarchimedean_sum_le_one_mul], a3]
    refine le_trans ?_ (mul_le_mul_right (Finset.card_nsmul_le_sum _ _ _ fun i _ => (unit_equation_ratio_height_le (ε i)).2) _)
    rw [Nat.cast_mul, Finset.card_univ, ← hr', nsmul_eq_mul]
    exact (mul_le_mul_left h_loc_3215 _).trans_eq (by push_cast; ring)
  replace key := ((mul_le_mul_right lo _).trans key).trans (add_le_add (mul_le_mul_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hc'.le _)) le_rfl) _) (mul_le_mul_right h_loc_17017.le _))
  rw [← hr', Fintype.card_sum, Fintype.card_fin] at key
  norm_cast at key
  have norm_bound_operator_action : 4 * b ≤ a := by omega
  have f1 := quadratic_growth_dominates_linear_terms (c' := c') (a := a) hY hj (by omega) add_le_mul_add_div.2.2
  have f2 := combined_parameter_inequality hC norm_bound_operator_action add_le_mul_add_div.2.1 hq
  have fin : ∀ N A B : ℕ, (N + 1) * A ≤ (N + 1) * B + N → A ≤ B := fun N A B h => by_contra fun l => by
    linarith [Nat.mul_le_mul_left (N + 1) (show B + 1 ≤ A by omega)]
  have mul_106 := fin _ _ _ key
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Nat.mul_le_mul_right (j * j) f2
  clear * - mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection f1 ht
  linarith
theorem number_field_condition_of_finite_sets (hV : number_field_extension_condition_16) (N : ℕ) (hN : 1 ≤ N) : ValuedPolynomial_5.eventual_linear_change_height_criterion N := number_field_condition_of_eventual_emptiness (ν := N) (eventually_empty_approximation_data hV hN)
theorem valued_polynomial_condition_holds : ValuedPolynomial_5.erdos_szemeredi_pair_of_filtration := fun hV N hN => number_field_condition_of_finite_sets hV N hN

end
end ValuedPolynomial_5.ContainsSpecialLinear_1
