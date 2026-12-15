module
public import P.CoeffSwapCoeff_M35508
public import P.Value_M01369
public import P.EvalWeightedHomogeneousScale_M39248
public import P.IsMeromorphicUnitAtCusp_M61609
public import P.ScaledBallMeanLeIntegral_M76085

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1

structure ValuativeRankOneBounds.UniformBasisBound (σ : ValuativeRankOneBounds) (n : ℕ) : Prop where
  prime_matrix_condition_of_siegel_geometry : σ.g ≤ n
  exists_curve_derivation_bound : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.FilteredRationalSection ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure PolynomialDegreeParameters.UniformBasisBound {σ : ValuativeRankOneBounds} (β : PolynomialDegreeParameters σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  exists_integer_of_power_basis_exists_root : β.M ≤ n

structure WeightedBasisData.UniformBasisBound (s : WeightedBasisData) (n : ℕ) : Prop where
  model : s.σ.UniformBasisBound n
  branch : s.β.UniformBasisBound n

structure PivotLineSystem.UniformBasisBound {s : WeightedBasisData} {φ : Type} (c : PivotLineSystem s φ) (n : ℕ) : Prop where
  unit_action : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure PivotPairData.UniformBasisBound {s : WeightedBasisData} {ψ φ : Type} (c : PivotPairData s ψ φ) (n : ℕ) : Prop where
  unit_action : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem ValuativeRankOneBounds.UniformBasisBound.mono {σ : ValuativeRankOneBounds} (h : σ.UniformBasisBound m) (hm : m ≤ n) : σ.UniformBasisBound n :=
  ⟨h.prime_matrix_condition_of_siegel_geometry.trans hm, h.exists_curve_derivation_bound.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem PolynomialDegreeParameters.UniformBasisBound.mono {σ : ValuativeRankOneBounds} {β : PolynomialDegreeParameters σ} (h : β.UniformBasisBound m) (hm : m ≤ n) : β.UniformBasisBound n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.exists_integer_of_power_basis_exists_root.trans hm⟩

theorem WeightedBasisData.UniformBasisBound.mono {s : WeightedBasisData} (h : s.UniformBasisBound m) (hm : m ≤ n) : s.UniformBasisBound n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem PivotLineSystem.UniformBasisBound.mono {s : WeightedBasisData} {φ : Type} {c : PivotLineSystem s φ} (h : c.UniformBasisBound m) (hm : m ≤ n) :
    c.UniformBasisBound n :=
  ⟨h.unit_action.trans hm, fun f l => (h.index f l).trans hm⟩

theorem PivotPairData.UniformBasisBound.mono {s : WeightedBasisData} {ψ φ : Type} {c : PivotPairData s ψ φ} (h : c.UniformBasisBound m) (hm : m ≤ n) :
    c.UniformBasisBound n :=
  ⟨h.unit_action.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev rank_one_bound_type (σ : ValuativeRankOneBounds) : Type :=
  (σ.Γ × degree_polynomial_data σ.eight_times_genus_sub_one) ⊕ (σ.Γ × Σ s : σ.FilteredRationalSection, degree_polynomial_data (σ.wt s * σ.eight_times_genus_sub_one ^ 2)) ⊕
    (σ.Γ × degree_polynomial_data (σ.eight_times_genus_sub_one + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1)) ⊕
    (σ.Γ × (Fin (σ.eight_times_genus_sub_one + 1) × Fin (σ.eight_times_genus_sub_one - 1)) × degree_polynomial_data (4 * σ.eight_times_genus_sub_one)) ⊕
    (σ.Γ × degree_polynomial_data (4 * σ.eight_times_genus_sub_one ^ 3))

private def encode_chart_coefficient_index {σ : ValuativeRankOneBounds} : σ.ChartCoefficientIndex → rank_one_bound_type σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem rank_one_index_injective {σ : ValuativeRankOneBounds} : Function.Injective (encode_chart_coefficient_index (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [encode_chart_coefficient_index]

private def encode_root_variable {σ : ValuativeRankOneBounds} {β : PolynomialDegreeParameters σ} : β.RootVariable → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem degree_parameter_index_injective {σ : ValuativeRankOneBounds} {β : PolynomialDegreeParameters σ} :
    Function.Injective (encode_root_variable (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [encode_root_variable]

variable {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

section Genus_1
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem eight_mul_genus_sub_eight_le_iterate : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.functional_sub_le_of_replacement (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem genus_dimension_le_iterate_add_five : genus_dimension g ≤ G^[i + 5] b := by
  have h_le_3848 : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.pow_le_span_bounded_monomials (eight_mul_genus_sub_eight_le_iterate hG hg) (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num)) h_le_3848

theorem dimension_degree_bound_le_iterate (hd : d ≤ G^[i] b) : dimension_degree_bound g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.step_succ_le_step hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (hG.functional_sub_le_of_replacement (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.mat_101 h₁ h₇

theorem power_product_le_geometric_bound (hd : d ≤ G^[i] b) : Nat.card (FiniteSetWithZeroAndFinset g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (dimension_degree_bound g d)) ≤ G^[i + 6] b :=
    hG.card_fin_le_iterate (hG.up (dimension_degree_bound_le_iterate hG hg hd) (by omega))
  have hS : Nat.card (Fin (genus_dimension g + 1)) ≤ G^[i + 6] b := hG.card_fin_le_iterate (hG.step_succ_le_step (genus_dimension_le_iterate_add_five hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.card_fin_le_iterate (hG.exists_uniform_auxiliary_threshold (i := i + 5) (by norm_num))
  exact hG.card_fun_le_iterate_succ h₃ (hG.card_fun_le_iterate_succ hF hS)

theorem polynomial_index_le_iterate (hk : k ≤ G^[i] b) : two_mul_sub_one_mul_pred g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.mat_101 (hG.functional_sub_le_of_replacement h₂) (hG.functional_sub_le_of_replacement (hG.up hg (by omega)))

private theorem affine_genus_bound_le_iterate_add_five : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.lev_100 (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) (eight_mul_genus_sub_eight_le_iterate hG hg))
    (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num))

theorem exponent_le_sum_exponent_of_injective (k : ValuationUnitChart g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (affine_genus_bound_le_iterate_add_five hG hg)

theorem card_valuation_unit_chart_le : Nat.card (ValuationUnitChart g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.step_succ_le_step (affine_genus_bound_le_iterate_add_five hG hg))

theorem card_polynomial_index_le_1 : Nat.card (chart_finite_index g) ≤ G^[i + 10] b :=
  hG.card_sigma_le_iterate (hG.up (card_valuation_unit_chart_le hG hg) (by omega)) fun k =>
    hG.card_fin_le_iterate (polynomial_index_le_iterate hG (i := i + 5) (hG.up hg (by omega)) (exponent_le_sum_exponent_of_injective hG hg k))

theorem card_polynomial_index_le : Nat.card (dimension_indexed_polynomial_indices g) ≤ G^[i + 11] b :=
  hG.card_sum_le_iterate (card_polynomial_index_le_1 hG hg) (hG.card_bool_le_iterate (i := i + 9))

end Genus_1

namespace ValuativeRankOneBounds.UniformBasisBound
variable {σ : ValuativeRankOneBounds} (h : σ.UniformBasisBound (G^[i] b))
include h

theorem genus_expression_le_iterate_add_three : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := eight_mul_genus_sub_eight_le_iterate hG h.prime_matrix_condition_of_siegel_geometry

theorem section_weight_mul_genus_sq_le_iterate (t : σ.FilteredRationalSection) : σ.wt t * σ.eight_times_genus_sub_one ^ 2 ≤ G^[i + 5] b :=
  hG.mat_101 (hG.up (h.weight t) (by omega)) (hG.pow_le_span_bounded_monomials (h.genus_expression_le_iterate_add_three hG) (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)))

theorem card_chart_coefficients_le_iterate : Nat.card σ.ChartCoefficientIndex ≤ G^[i + 16] b := by
  have hp := h.genus_expression_le_iterate_add_three hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.exists_curve_derivation_bound (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (degree_polynomial_data d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.degree_data_card_le_iterate hd) hj
  have hA : Nat.card (σ.Γ × degree_polynomial_data σ.eight_times_genus_sub_one) ≤ G^[i + 11] b := hG.card_prod_finset_le hΓ (hT hp (by omega))
  have h_loc_3106 : Nat.card σ.FilteredRationalSection ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.FilteredRationalSection, degree_polynomial_data (σ.wt s * σ.eight_times_genus_sub_one ^ 2)) ≤ G^[i + 11] b :=
    hG.card_prod_finset_le hΓ (hG.card_sigma_le_iterate h_loc_3106 fun t => hG.up (hG.degree_data_card_le_iterate (h.section_weight_mul_genus_sq_le_iterate hG t)) (by omega))
  have hC : Nat.card (σ.Γ × degree_polynomial_data (σ.eight_times_genus_sub_one + 8)) ≤ G^[i + 11] b :=
    hG.card_prod_finset_le hΓ (hT (hG.lev_100 hp (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.eight_times_genus_sub_one + 1 ≤ G^[i + 5] b :=
      hG.step_succ_le_step (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.card_fin_le_iterate (hG.exists_uniform_auxiliary_threshold (i := i + 6) (by omega))
    have combined_bound_eq : Nat.card (degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1)) ≤ G^[i + 8] b := hG.up (hG.degree_data_card_le_iterate h3) (by omega)
    have h₁ : Nat.card (Fin 2 × degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1)) ≤ G^[i + 9] b := hG.card_prod_finset_le (hn (by norm_num)) combined_bound_eq
    have h₂ : Nat.card (Fin 3 × Fin 2 × degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1)) ≤ G^[i + 10] b :=
      hG.card_prod_finset_le (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.card_prod_finset_le (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.eight_times_genus_sub_one + 1) × Fin (σ.eight_times_genus_sub_one - 1)) × degree_polynomial_data (4 * σ.eight_times_genus_sub_one)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.eight_times_genus_sub_one ≤ G^[i + 4] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.eight_times_genus_sub_one + 1)) ≤ G^[i + 4] b := hG.card_fin_le_iterate (hG.step_succ_le_step hp)
    have hp₂ : Nat.card (Fin (σ.eight_times_genus_sub_one - 1)) ≤ G^[i + 4] b := hG.card_fin_le_iterate (hG.up (hG.functional_sub_le_of_replacement hp) (by omega))
    have height_bound_scaled_monomial : Nat.card (Fin (σ.eight_times_genus_sub_one + 1) × Fin (σ.eight_times_genus_sub_one - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.card_prod_finset_le hp₁ hp₂) (by omega)
    have integral_base_eq : Nat.card (degree_polynomial_data (4 * σ.eight_times_genus_sub_one)) ≤ G^[i + 9] b := hG.up (hG.degree_data_card_le_iterate h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.eight_times_genus_sub_one + 1) × Fin (σ.eight_times_genus_sub_one - 1)) × degree_polynomial_data (4 * σ.eight_times_genus_sub_one)) ≤ G^[i + 10] b :=
      hG.card_prod_finset_le height_bound_scaled_monomial integral_base_eq
    exact hG.card_prod_finset_le hΓ h₁
  have hF : Nat.card (σ.Γ × degree_polynomial_data (4 * σ.eight_times_genus_sub_one ^ 3)) ≤ G^[i + 11] b := by
    have h_loc_24111 : 4 * σ.eight_times_genus_sub_one ^ 3 ≤ G^[i + 5] b :=
      hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num)) (hG.pow_le_span_bounded_monomials hp (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)))
    exact hG.card_prod_finset_le hΓ (hT h_loc_24111 (by omega))
  have hsum : Nat.card (rank_one_bound_type σ) ≤ G^[i + 16] b :=
    hG.card_sum_le_iterate (hG.up hA (by omega)) (hG.card_sum_le_iterate (hG.up hB (by omega)) (hG.card_sum_le_iterate (hG.up hC (by omega))
      (hG.card_sum_le_iterate (hG.up hD (by omega)) (hG.card_sum_le_iterate hE hF))))
  exact hG.card_le_iterate_of_injective rank_one_index_injective hsum

end ValuativeRankOneBounds.UniformBasisBound

theorem PolynomialDegreeParameters.UniformBasisBound.card_root_variables_le_iterate {σ : ValuativeRankOneBounds} {β : PolynomialDegreeParameters σ} (h : β.UniformBasisBound (G^[i] b)) :
    Nat.card β.RootVariable ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.card_fin_le_iterate (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.card_fin_le_iterate h.values
  have h_loc_5812 : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.card_sum_le_iterate (hG.up hr (by omega)) (hG.card_prod_finset_le hr hr)
  exact hG.card_le_iterate_of_injective degree_parameter_index_injective (hG.card_sum_le_iterate hd h_loc_5812)

namespace WeightedBasisData.UniformBasisBound
variable {s : WeightedBasisData} (h : s.UniformBasisBound (G^[i] b))
include h

theorem degree_bound_le_iterate_1 : s.scaled_genus_degree_succ ≤ G^[i + 5] b :=
  hG.step_succ_le_step (hG.mat_101 (h.model.genus_expression_le_iterate_add_three hG) (hG.up h.branch.degree (by omega)))

theorem index_degree_mul_lt (η : s.polynomial_family_index_1) : s.polynomial_index_degree η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.one_le_log_norm_discr_sum
  | inr v => exact hG.up h.branch.degree (by omega)

theorem coefficient_bound_le_iterate (c : dimension_indexed_polynomial_indices s.σ.g) : s.polynomial_index_weight_1 c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact exponent_le_sum_exponent_of_injective hG h.model.prime_matrix_condition_of_siegel_geometry k.1
  | inr _ => exact Nat.zero_le _

theorem card_polynomial_index_space_le_iterate : Nat.card (polynomial_index_space (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_fin_le_iterate h.branch.values
  exact hG.up (hG.card_subtype_le_iterate _ (hG.card_prod_finset_le (hG.card_finset_le_iterate hr) (hG.card_prod_finset_le hr hr)))
    (by omega)

theorem card_admissible_support_le : Nat.card (admissible_support_index (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_fin_le_iterate h.branch.values
  exact hG.card_prod_finset_le (hG.up hr (by omega)) (hG.card_prod_finset_le (hG.up hr (by omega)) (hG.card_prod_finset_le hr hr))

theorem card_polynomial_index_le_2 : Nat.card s.polynomial_family_index_1 ≤ G^[i + 4] b :=
  hG.card_sum_le_iterate (hG.up h.model.exists_curve_derivation_bound (by omega)) (h.card_polynomial_index_space_le_iterate hG)

theorem card_polynomial_index_functions_le : Nat.card (dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ) ≤ G^[i + 12] b :=
  hG.card_fun_le_iterate_succ (card_polynomial_index_le hG h.model.prime_matrix_condition_of_siegel_geometry) (hG.card_fin_le_iterate (hG.up (h.degree_bound_le_iterate_1 hG) (by omega)))

theorem weighted_basis_size_le_iterate : s.weighted_basis_size ≤ G^[i + 5] b :=
  hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num))
    (hG.pow_le_span_bounded_monomials (h.model.genus_expression_le_iterate_add_three hG) (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)))

private theorem j_height_bound_le_iterate : s.j_invariant_height_bound ≤ G^[i + 5] b :=
  hG.lev_100 (hG.pow_le_span_bounded_monomials (h.model.genus_expression_le_iterate_add_three hG) (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem j_invariant_height_le_iterate : s.j_invariant_height_bound ≤ G^[i + 12] b := hG.up (h.j_height_bound_le_iterate hG) (by omega)

theorem pair_weight_le_iterate : s.unimodular_tuple_pair_height_weight ≤ G^[i + 20] b := by
  have hF : Fintype.card (dimension_indexed_polynomial_indices s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_polynomial_index_le hG h.model.prime_matrix_condition_of_siegel_geometry
  have hT : s.scaled_genus_degree_succ ≤ G^[i + 11] b := hG.up (h.degree_bound_le_iterate_1 hG) (by omega)
  have h_loc_9582 : 8 * s.σ.eight_times_genus_sub_one + 2 ≤ G^[i + 5] b :=
    hG.lev_100 (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) (h.model.genus_expression_le_iterate_add_three hG))
      (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound ≤ G^[i + 12] b :=
    hG.up (hG.mat_101 h_loc_9582 (h.j_height_bound_le_iterate hG)) (by omega)
  unfold WeightedBasisData.unimodular_tuple_pair_height_weight
  exact hG.up (hG.mat_101 (hG.mat_101 hF hT) hP) (by omega)

end WeightedBasisData.UniformBasisBound

end w_arith.scalar_extension_condition_1
