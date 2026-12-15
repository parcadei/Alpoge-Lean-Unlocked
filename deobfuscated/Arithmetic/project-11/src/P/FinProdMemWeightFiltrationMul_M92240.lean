import P.NumberFieldPolynomialProperty_M65210
import P.MemIffSupportWeightLe_M28137
import P.MemBinaryWeightFiltrationOfLe_M67784

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable [Pol_100]

section arith

private theorem two_le_twice_floor_exp_add_one (k : ℕ) : 2 ≤ Pol_100.sz k := by have := Pol_100.exi_138 k; omega

private theorem cubic_le_polynomial_size_2 (k : ℕ) : 36 * k ^ 3 ≤ Pol_100.sz k := by have := Pol_100.exi_138 k; omega

private theorem size_pos_1 (k : ℕ) : (0 : ℝ) < Pol_100.sz k := by
  have := two_le_twice_floor_exp_add_one k
  exact_mod_cast (show 0 < Pol_100.sz k by omega)

private theorem size_ratio_le_degree_constant {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / Pol_100.sz k ≤ ArithmeticGrowth.degree_constant_3
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ Pol_100.sz k := by exact_mod_cast cubic_le_polynomial_size_2 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_lt_205 := size_pos_1 k
  have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [ArithmeticGrowth.degree_constant_3, div_le_div_iff₀ h_lt_205 valuation_condition_of_analytic_hypotheses]
  nlinarith

private theorem real_place_factor_pos_1 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < ArithmeticGrowth.real_place_factor_1 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < ArithmeticGrowth.poly_growth_constant k := by unfold ArithmeticGrowth.poly_growth_constant; positivity
  have he : 0 < ArithmeticGrowth.degree_constant_3 k := by unfold ArithmeticGrowth.degree_constant_3; positivity
  have hc : 0 < ArithmeticGrowth.polynomial_weight_1 k s 1 := by
    unfold ArithmeticGrowth.polynomial_weight_1
    rw [if_neg one_ne_zero]
    positivity
  unfold ArithmeticGrowth.real_place_factor_1
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem indexed_weight_le_one (x : indexed_polynomial_data ι φ s k) (l : ι) : (coordinate_norm x l : ℝ) ≤ 1 :=
    by
  have h2 := two_le_twice_floor_exp_add_one k
  have hx : (x.1 l : ℕ) < Pol_100.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ Pol_100.sz k := max_le h2 hx.le
  simp only [coordinate_norm, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (size_pos_1 k)]
  exact_mod_cast hle

private theorem prime_family_weight_le_one (x : indexed_polynomial_data ι φ s k) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) :
    (prime_family_weight x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact indexed_weight_le_one x l
  · simp [prime_family_weight]
  · simp [prime_family_weight]
  · exact indexed_weight_le_one x l
  · simp [prime_family_weight]

private theorem paired_weight_inl (x : indexed_polynomial_data ι φ s k) (i : Fin s) (l : ι) : (prime_family_norm κ x i
    (.inl l) : ℝ) = coordinate_norm x l := by
  have hT : (Sum.inl l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) ∈ ArithmeticGrowth.level_indices κ i :=
      by simp [ArithmeticGrowth.level_indices]
  simp only [prime_family_norm, hT, ↓reduceIte]
  rfl

private theorem level_weight_le (x : indexed_polynomial_data ι φ s k) (i : Fin s) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) :
    (prime_family_norm κ x i l : ℝ) ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (ArithmeticGrowth.level_indices κ i) l := by
  by_cases h : l ∈ ArithmeticGrowth.level_indices κ i
  · simp only [prime_family_norm, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h, ↓reduceIte]
    exact prime_family_weight_le_one x l
  · simp [prime_family_norm, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h]

private theorem galois_rank_estimate {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => τ l + c) b = finrank_adjoin_le_card_of_galois_labels p τ b + c * finrank_adjoin_le_card_of_galois_labels p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb =>
    rw [support_partial_degree_add, support_partial_degree_add, support_partial_degree_add, ha, hb]; ring
  | single v e =>
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem index_embedding_injective_1 : Function.Injective (ArithmeticGrowth.lift_relation_term_to_ball_iteration (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : RelationTerm (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) => u.1) h
  simp only [ArithmeticGrowth.lift_relation_term_to_ball_iteration, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem weight_map_domain_1 (ω : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℝ) (b : Mat_100 (fun _ : ι => n)) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain (ArithmeticGrowth.lift_relation_term_to_ball_iteration (κ := κ) (φ := φ) (s := s) n) b) = finrank_adjoin_le_card_of_galois_labels p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [Finsupp.mapDomain_add, support_partial_degree_add, support_partial_degree_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
    rfl

private theorem padic_atlas_map_extend {ω : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℝ} {γ : ℝ} {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun _ : ι => n)}
    (h : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => ω (.inl l)) γ) :
    ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n P ∈ weight_filtration_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  change a ∈ (rename (ArithmeticGrowth.lift_relation_term_to_ball_iteration (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective index_embedding_injective_1] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [weight_map_domain_1]
  exact mem_iff_support_weight_le.1 h b hb

private theorem fin_prod_mem_weight_filtration_mul {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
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

theorem finite_prime_polynomial_condition : polynomial_interpolation_condition_1 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_loc_15316 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_loc_11747⟩ := h_loc_15316
  have h_le_3708 : 0 ≤ indexed_coordinate_weight x i := by unfold indexed_coordinate_weight; positivity
  have h_loc_4200 := size_ratio_le_degree_constant hk
  have he : 0 ≤ ArithmeticGrowth.degree_constant_3 k := by unfold ArithmeticGrowth.degree_constant_3; positivity
  have hfac : ∀ a, ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weight_filtration_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (prime_family_norm κ x i l : ℝ))
              (indexed_coordinate_weight x i) := by
    intro a
    apply padic_atlas_map_extend
    refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h1 : finrank_adjoin_le_card_of_galois_labels p 1 b ≤ k := mem_iff_support_weight_le.1 (hP a).1 b hb
    have h2 : finrank_adjoin_le_card_of_galois_labels p τ b ≤ γ i := mem_iff_support_weight_le.1 (hP a).2 b hb
    have hc : 0 ≤ ArithmeticGrowth.degree_constant_3 k / k + 3 / Pol_100.sz k :=
        by unfold ArithmeticGrowth.degree_constant_3; positivity
    have h3 : (ArithmeticGrowth.degree_constant_3 k / k + 3 / Pol_100.sz k) * finrank_adjoin_le_card_of_galois_labels p 1 b ≤ (ArithmeticGrowth.degree_constant_3 k / k +
        3 / Pol_100.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h_loc_20182 : ArithmeticGrowth.degree_constant_3 k / k * k = ArithmeticGrowth.degree_constant_3 k := by field_simp
    have h_loc_1004 : 3 / (Pol_100.sz k : ℝ) * k = 3 * k / Pol_100.sz k := by ring
    have h4 : (ArithmeticGrowth.degree_constant_3 k / k + 3 / Pol_100.sz k) * k = ArithmeticGrowth.degree_constant_3 k + 3 * k /
        Pol_100.sz k := by rw [add_mul, h_loc_20182, h_loc_1004]
    have h5 := h_loc_11747 i
    have key : finrank_adjoin_le_card_of_galois_labels p
        (fun l => τ l + (ArithmeticGrowth.degree_constant_3 k / k + 3 / Pol_100.sz k)) b ≤ indexed_coordinate_weight x i := by
      rw [galois_rank_estimate]
      linarith
    refine (adjoint_bound_mono (fun l => ?_) b).trans key
    show (prime_family_norm κ x i (.inl l) : ℝ) ≤ _
    rw [paired_weight_inl]
    linarith [(hfτ l).2]
  have height_bound_prod := fin_prod_mem_weight_filtration_mul m
      (fun a => ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := Alg_101.meb_100 (level_weight_le (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_weight_filtration_add_2 height_bound_prod hR'
  have hθ := real_place_factor_pos_1 s hk
  have h_le_1119 : 0 < N := lt_of_lt_of_le (size_pos_1 k) hN
  have exists_homogeneous_specialization := mul_le_mul_of_nonneg_right hm h_le_3708
  have h_le_4186 := mul_pos hθ h_le_1119
  refine mem_weighted_submodule_iff_support.2 fun a ha => ?_
  have hd := mem_iff_support_weight_le.1 hmul a ha
  unfold ArithmeticGrowth.weighted_degree_scale
  nlinarith

end ExplicitBounds_1.FinitePolynomialData
