import P.ExistsUniformRelationBounds_M72764
import P.MemIffSupportWeightLe_M28137
import P.MemBinaryWeightFiltrationOfLe_M67784

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section arith

theorem two_le_polynomial_size (k : ℕ) : 2 ≤ constantSizeC_1 k := by
  unfold constantSizeC_1
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem cubic_le_polynomial_size_1 (k : ℕ) : 36 * k ^ 3 ≤ constantSizeC_1 k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have h_lt_382 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold constantSizeC_1
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)

private theorem polynomial_size_pos (k : ℕ) : (0 : ℝ) < constantSizeC_1 k := by
  have := two_le_polynomial_size k
  exact_mod_cast (show 0 < constantSizeC_1 k by omega)

theorem size_ratio_le_degree_constant {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / constantSizeC_1 k ≤ assemble_modular_levels k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ constantSizeC_1 k := by exact_mod_cast cubic_le_polynomial_size_1 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_lt_205 := polynomial_size_pos k
  have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [assemble_modular_levels, div_le_div_iff₀ h_lt_205 valuation_condition_of_analytic_hypotheses]
  nlinarith

theorem real_place_factor_pos_1 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < period_point_functional k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < centralizer_commute_image k := by unfold centralizer_commute_image; positivity
  have he : 0 < assemble_modular_levels k := by unfold assemble_modular_levels; positivity
  have hc : 0 < tot_100 k s 1 := by
    unfold tot_100
    rw [if_neg one_ne_zero]
    positivity
  unfold period_point_functional
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem paired_coordinate_weight_le_one (x : PairedCoordinateIndices ι φ s k) (l : ι) : (paired_coordinate_weight x l : ℝ) ≤ 1 := by
  have h2 := two_le_polynomial_size k
  have hx : (x.1 l : ℕ) < constantSizeC_1 k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ constantSizeC_1 k := max_le h2 hx.le
  simp only [paired_coordinate_weight, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (polynomial_size_pos k)]
  exact_mod_cast hle

private theorem level_operator_weight_le_one (x : PairedCoordinateIndices ι φ s k) (l : CompatibleLevelOperators ι κ φ s) : (level_operator_weight x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact paired_coordinate_weight_le_one x l
  · simp [level_operator_weight]
  · simp [level_operator_weight]
  · exact paired_coordinate_weight_le_one x l
  · simp [level_operator_weight]

theorem paired_weight_inl (x : PairedCoordinateIndices ι φ s k) (i : Fin s) (l : ι) : (paired_coordinate_weight_1 κ x i (.inl l) : ℝ) = paired_coordinate_weight x l := by
  have hT : (Sum.inl l : CompatibleLevelOperators ι κ φ s) ∈ valuation_test_family κ i := by simp [valuation_test_family]
  simp only [paired_coordinate_weight_1, hT, ↓reduceIte]
  rfl

theorem level_weight_le (x : PairedCoordinateIndices ι φ s k) (i : Fin s) (l : CompatibleLevelOperators ι κ φ s) :
    (paired_coordinate_weight_1 κ x i l : ℝ) ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i) l := by
  by_cases h : l ∈ valuation_test_family κ i
  · simp only [paired_coordinate_weight_1, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h, ↓reduceIte]
    exact level_operator_weight_le_one x l
  · simp [paired_coordinate_weight_1, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h]

theorem galois_rank_estimate {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => τ l + c) b = finrank_adjoin_le_card_of_galois_labels p τ b + c * finrank_adjoin_le_card_of_galois_labels p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb =>
    rw [support_partial_degree_add, support_partial_degree_add, support_partial_degree_add, ha, hb]; ring
  | single v e =>
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem index_embedding_injective_1 : Function.Injective (include_relation_term (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : RelationTerm (summand_degree ι κ φ n s) => u.1) h
  simp only [include_relation_term, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem weight_map_domain_1 (ω : CompatibleLevelOperators ι κ φ s → ℝ) (b : Mat_100 (fun _ : ι => n)) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain (include_relation_term (κ := κ) (φ := φ) (s := s) n) b) = finrank_adjoin_le_card_of_galois_labels p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [Finsupp.mapDomain_add, support_partial_degree_add, support_partial_degree_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
    rfl

theorem padic_atlas_map_extend {ω : CompatibleLevelOperators ι κ φ s → ℝ} {γ : ℝ} {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)}
    (h : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => ω (.inl l)) γ) :
    exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n P ∈ weight_filtration_1 p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  change a ∈ (rename (include_relation_term (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective index_embedding_injective_1] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [weight_map_domain_1]
  exact mem_iff_support_weight_le.1 h b hb

theorem fin_prod_mem_weight_filtration_mul {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → Pol_101 K dep), (∀ a, Q a ∈ weight_filtration_1 p dep K ω γ) → ∏ a, Q a ∈ weight_filtration_1 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_weight_filtration_add_2 (h 0) (fin_prod_mem_weight_filtration_mul m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem arithmetic_growth_condition_holds_1 : arithmetic_growth_condition_1 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_loc_15316 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_loc_11747⟩ := h_loc_15316
  have h_le_3708 : 0 ≤ lift_subspace_1 x i := by unfold lift_subspace_1; positivity
  have h_loc_4200 := size_ratio_le_degree_constant hk
  have he : 0 ≤ assemble_modular_levels k := by unfold assemble_modular_levels; positivity
  have hfac : ∀ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weight_filtration_1 p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (paired_coordinate_weight_1 κ x i l : ℝ)) (lift_subspace_1 x i) := by
    intro a
    apply padic_atlas_map_extend
    refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h1 : finrank_adjoin_le_card_of_galois_labels p 1 b ≤ k := mem_iff_support_weight_le.1 (hP a).1 b hb
    have h2 : finrank_adjoin_le_card_of_galois_labels p τ b ≤ γ i := mem_iff_support_weight_le.1 (hP a).2 b hb
    have hc : 0 ≤ assemble_modular_levels k / k + 3 / constantSizeC_1 k := by unfold assemble_modular_levels; positivity
    have h3 : (assemble_modular_levels k / k + 3 / constantSizeC_1 k) * finrank_adjoin_le_card_of_galois_labels p 1 b ≤ (assemble_modular_levels k / k + 3 / constantSizeC_1 k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h_loc_20182 : assemble_modular_levels k / k * k = assemble_modular_levels k := by field_simp
    have h_loc_1004 : 3 / (constantSizeC_1 k : ℝ) * k = 3 * k / constantSizeC_1 k := by ring
    have h4 : (assemble_modular_levels k / k + 3 / constantSizeC_1 k) * k = assemble_modular_levels k + 3 * k / constantSizeC_1 k := by rw [add_mul, h_loc_20182, h_loc_1004]
    have h5 := h_loc_11747 i
    have key : finrank_adjoin_le_card_of_galois_labels p (fun l => τ l + (assemble_modular_levels k / k + 3 / constantSizeC_1 k)) b ≤ lift_subspace_1 x i := by
      rw [galois_rank_estimate]
      linarith
    refine (adjoint_bound_mono (fun l => ?_) b).trans key
    show (paired_coordinate_weight_1 κ x i (.inl l) : ℝ) ≤ _
    rw [paired_weight_inl]
    linarith [(hfτ l).2]
  have height_bound_prod := fin_prod_mem_weight_filtration_mul m (fun a => exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := Alg_101.meb_100 (level_weight_le (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_weight_filtration_add_2 height_bound_prod hR'
  have hθ := real_place_factor_pos_1 s hk
  have h_le_1119 : 0 < N := lt_of_lt_of_le (polynomial_size_pos k) hN
  have exists_homogeneous_specialization := mul_le_mul_of_nonneg_right hm h_le_3708
  have h_le_4186 := mul_pos hθ h_le_1119
  refine mem_weighted_submodule_iff_support.2 fun a ha => ?_
  have hd := mem_iff_support_weight_le.1 hmul a ha
  unfold degree_weight
  nlinarith

end w_arith.ConstantTuple_1
