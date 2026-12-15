import P.IntegralMatrixWitness_M04338
import P.IntegerInvariantNonneg_M45836
import P.MatrixMeasureMulLe_M86219

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V.is_adapted_family w_arith.V.is_adapted_family.ArithmeticSpecialization_2 w_arith.V.is_adapted_family.NumberFieldForms_2
open w_arith.V.EffectiveForm_1
open Fintype (card)

private theorem adapted_family_mono {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : height_bound_with_error.is_adapted_family.bounded_integral_coordinates_1 κ R y) (hR : R ≤ R') :
        height_bound_with_error.is_adapted_family.bounded_integral_coordinates_1 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem polynomial_estimate_of_witt_bounds (witt_variable_renaming_of_polynomial_bounds : height_bound_with_error.is_adapted_family.ideal_element_log_approximation) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : exists_weighted_witt_specialization G) (algebra : ArithmeticPolynomials.arithmetic_polynomial_condition_6 G)
    (short : ArithmeticPolynomials.bounded_integral_matrix_approximation G)
    (bound : ArithmeticPolynomials.number_field_polynomial_condition_26 G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g PeriodGrowthBounds W₀ ModularBranchData T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (h_mem_2379 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : Bounded_1 g den) (hnum : ∀ l, Bounded_1 g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h_loc_5812 : r ≤ r₁) (h_le_1542 : (short d (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)).choose ≤ PeriodGrowthBounds)
    (h_loc_19809 : W₀ = κ * k + PeriodGrowthBounds + 2)
    (h_mem_1963 : ModularBranchData = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * ModularBranchData + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * ModularBranchData + W₀ +
      Fintype.card (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) * W₀ +
      (Fintype.card (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (h_lt_883 : 0 < k')
    (h_lt_505 : 0 < ρ) (h_le_5827 : ρ ≤ 1) (h_loc_18951 : ρ ≤ r / (4 * (PeriodGrowthBounds + 1)))
    (h_loc_12641 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (h_le_7320 : ρ ≤ (wide d
      (height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ))
      (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
          (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      height_bound_with_error.is_adapted_family.ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * w_arith.derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
        IntegralPolynomialModel.sum_variable_polynomial p _ n (β := β) (height_bound_with_error.is_adapted_family.specialize (s ∘ c) den) ≠ 0 →
        height_bound_with_error.is_adapted_family.weighted_witt_fraction_bound p _ n (height_bound_with_error.is_adapted_family.specialize (s ∘ c) den)
            (fun l => height_bound_with_error.is_adapted_family.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      height_bound_with_error.is_adapted_family.bounded_integral_coordinates_1 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M exists_ad_nilpotent_eigenvector_of_row_pairings hγ' hu hK
  have := Fintype.ofFinite σ
  have exists_bihomogeneous_coordinates := height_bound_with_error.is_adapted_family.number_field_polynomial_bound_holds_6
  obtain ⟨h_arg_14289, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (height_bound_with_error.is_adapted_family.polynomial_relation_index α β
          (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ))
    (auxiliary_relation_polynomials den num e u a E Subtype.val q) (g + 1)
    (ArithmeticPolynomials.IntegralPolynomialModels.bounded_rational_substitution_1 den num e u Subtype.val hg1 h_mem_2379 hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)).choose_spec
  generalize (short d (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)).choose = BoundedProjectionData at h_le_1542 hC
  obtain ⟨h_loc_21368, h_le_1680⟩ :=
    (wide d (height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ))
      (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
          (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose_spec
  generalize (wide d (height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ))
    (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
        (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose = ρ'
    at h_le_7320 h_loc_21368 h_le_1680
  classical
  have h_lt_1294 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_loc_21368) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' h_le_7320
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) with hm
  by_contra h_arg_12917
  have h_le_8600 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_7538 : 1 ≤ ρ * J := h_le_8600.trans exists_ad_nilpotent_eigenvector_of_row_pairings.discr
  have h_loc_16021 : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h h_lt_505.le
    linarith
  have h_le_1940 : ρ * J ≤ J := mul_le_of_le_one_left h_loc_16021.le h_le_5827
  have hJ1 : 1 ≤ J := h_loc_7538.trans h_le_1940
  have h_le_323 : number_field_log_bound F ≤ J := exists_ad_nilpotent_eigenvector_of_row_pairings.discr.trans h_le_1940
  have complex_function_pairing : ¬ height_bound_with_error.is_adapted_family.bounded_integral_coordinates_1 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    h_arg_12917 (adapted_family_mono h (mul_le_mul_of_nonneg_right h_loc_5812 h_loc_16021.le))
  have exists_normalized_moment_derivative : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_le_1461 : k ≤ k' := by omega
  have h_loc_17627 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have integral_linear_independence : ∀ l, lie_hom_of_commutator (z l) ≤ k * J := fun l =>
    (exists_ad_nilpotent_eigenvector_of_row_pairings.size l).1.trans (mul_le_mul_of_nonneg_right (exists_ad_nilpotent_eigenvector_of_row_pairings.size l).2 h_loc_16021.le)
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (integer_invariant_nonneg exists_bihomogeneous_coordinates (z l)).trans (exists_ad_nilpotent_eigenvector_of_row_pairings.size l).1) h_loc_16021
  set D : 𝓞 F := eval_sum_vars c (z ∘ Sum.inl) den with hD
  have h_loc_7895 : eval (z ∘ Sum.inl) (height_bound_with_error.is_adapted_family.specialize c den) = D := eval_specialize_1 c _ den
  have hD0 : D ≠ 0 := exists_ad_nilpotent_eigenvector_of_row_pairings.det_den_ne_zero
  have h_le_3808 : lie_hom_of_commutator D ≤ G g * ((k + 1) * J) :=
    have h_loc_12468 : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := exists_ad_nilpotent_eigenvector_of_row_pairings.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := integral_linear_independence (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, prime_measure_eq_1, h_arg_12855, h_arg_5112⟩ := ArithmeticPolynomials.IntegralPolynomialModels.exists_bounded_principal_multiple witt_variable_renaming_of_polynomial_bounds D hD0
  rw [hd] at h_arg_12855 h_arg_5112
  set local_section_compatible : 𝓞 F := ζ * D with h_loc_10308
  have h_ne_zero_83 : local_section_compatible ≠ 0 := mul_ne_zero prime_measure_eq_1 hD0
  set U : 𝓞 F := z (.inl u) ^ a * local_section_compatible ^ E with hU
  set y : (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have h_le_2257 : ∀ b, lie_hom_of_commutator (y b) ≤ κ * k * J := fun b => by
    have := monomial_bound_of_degree exists_bihomogeneous_coordinates b.1 (fun s => z (.inl (e s))) (k * J) (fun s => integral_linear_independence _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, h_arg_9553, h_arg_10056⟩ := ArithmeticPolynomials.IntegralPolynomialModels.exists_nat_log_in_unit_interval
      (r * J + κ * k * J + PeriodGrowthBounds * number_field_log_bound F) (by positivity)
  have h_le_1259 : (PeriodGrowthBounds : ℝ) * number_field_log_bound F ≤ r * J / 4 := by
    have h1 : (PeriodGrowthBounds : ℝ) * number_field_log_bound F ≤ PeriodGrowthBounds * (ρ * J) :=
      mul_le_mul_of_nonneg_left exists_ad_nilpotent_eigenvector_of_row_pairings.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (PeriodGrowthBounds + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp h_loc_18951
    have h3 := mul_le_mul_of_nonneg_right h2 h_loc_16021.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) → 𝓞 F, (∀ i, lie_hom_of_commutator (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => homogeneous_relation_bound_1 exists_bihomogeneous_coordinates κ (r * J) (by positivity) _ complex_function_pairing cc hc hs
  obtain ⟨t, v, dif_105, log_height_le_of_size_bound⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) h_le_2257
    (by linarith [mul_le_mul_of_nonneg_right h_le_1542 (by linarith : (0 : ℝ) ≤ number_field_log_bound F)]) hind
  set mm : (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) →
      (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with h_arg_13742
  have h_loc_13724 : lie_hom_of_commutator (w : 𝓞 F) = Real.log w := by
    have := log_height_int_cast exists_bihomogeneous_coordinates (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, w_arith.derivation_finset_prod]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, lie_hom_of_commutator (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (log_height_le_of_size_bound b i).1
    have h2 : BoundedProjectionData * number_field_log_bound F ≤ PeriodGrowthBounds * number_field_log_bound F := mul_le_mul_of_nonneg_right h_le_1542 (by linarith)
    change lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have h_loc_15027 : (W₀ : ℝ) = κ * k + PeriodGrowthBounds + 2 := by rw [h_loc_19809]; push_cast; ring
  have h_le_3647 : r * J + κ * k * J + PeriodGrowthBounds * J + J ≤ W₀ * J := by
    rw [h_loc_15027]
    have := mul_le_of_le_one_left h_loc_16021.le hr1
    linarith
  have h_le_3681 : (PeriodGrowthBounds : ℝ) * number_field_log_bound F ≤ PeriodGrowthBounds * J := mul_le_mul_of_nonneg_left h_le_323 (Nat.cast_nonneg _)
  have h_le_5323 : Real.log w ≤ W₀ * J := by linarith
  have h_le_7901 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + PeriodGrowthBounds * number_field_log_bound F := by positivity
    linarith
  have h_loc_24050 : (ModularBranchData : ℝ) = G g * (k + 1) + 2 * d := by rw [h_mem_1963]; push_cast; ring
  have h_loc_19178 : lie_hom_of_commutator D ≤ ModularBranchData * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [h_loc_24050]
    linarith
  have h_le_2340 : lie_hom_of_commutator local_section_compatible ≤ ModularBranchData * J := by
    have : lie_hom_of_commutator D + 2 * d * number_field_log_bound F ≤ ModularBranchData * J := by
      rw [h_loc_24050]
      linarith [mul_le_mul_of_nonneg_left h_le_323 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have h_le_3158 : lie_hom_of_commutator ζ ≤ d * ModularBranchData * J := by
    have h1 := log_height_le_add_log_three exists_bihomogeneous_coordinates ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * lie_hom_of_commutator D ≤ ((d : ℝ) - 1) * (ModularBranchData * J) :=
      mul_le_mul_of_nonneg_left h_loc_19178 (by linarith)
    linarith
  have h_le_5373 : lie_hom_of_commutator U ≤ a * k * J + E * ModularBranchData * J := by
    have h1 := modular_size_mul_le exists_bihomogeneous_coordinates (z (.inl u) ^ a) (local_section_compatible ^ E)
    have h2 := height_pow_le_mul exists_bihomogeneous_coordinates (z (.inl u)) a
    have h3 := height_pow_le_mul exists_bihomogeneous_coordinates local_section_compatible E
    have h4 : (a : ℝ) * lie_hom_of_commutator (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (integral_linear_independence _) (by positivity)
    have h5 : (E : ℝ) * lie_hom_of_commutator local_section_compatible ≤ E * (ModularBranchData * J) := mul_le_mul_of_nonneg_left h_le_2340 (by positivity)
    linarith
  have h_le_7191 : ∀ b i, lie_hom_of_commutator (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le h_loc_16021.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * ModularBranchData + 2 * W₀ := by rw [hT]; push_cast; ring
  have h_loc_17646 : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * ModularBranchData * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ ModularBranchData * J ∧ 0 ≤ d * ModularBranchData * J ∧ 0 ≤ E * ModularBranchData * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set smul_mixed_monomial_inl := extended_coordinate_assignment_1 z ζ local_section_compatible U (w : 𝓞 F) t v y with hzx
  have h_le_152 : ∀ x, lie_hom_of_commutator (smul_mixed_monomial_inl (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change lie_hom_of_commutator ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change lie_hom_of_commutator local_section_compatible ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change lie_hom_of_commutator U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change lie_hom_of_commutator (w : 𝓞 F) ≤ T * J
        rw [h_loc_13724]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change lie_hom_of_commutator (t b) ≤ T * J
      have := (log_height_le_of_size_bound b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change lie_hom_of_commutator (v b i) ≤ T * J
      have := (log_height_le_of_size_bound b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change lie_hom_of_commutator (mm b i) ≤ T * J
      have := h_le_7191 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set h_loc_20110 : height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) → ℝ :=
    Sum.elim τ (fun x => lie_hom_of_commutator (smul_mixed_monomial_inl (.inr x)) / J) with h_le_367
  have h_loc_8940 : h_loc_20110 (.inr (.inl 3)) = Real.log w / J := by
    change lie_hom_of_commutator (w : 𝓞 F) / J = _
    rw [h_loc_13724]
  have h_loc_15519 : h_loc_20110 (.inr (.inl 1)) = lie_hom_of_commutator local_section_compatible / J := rfl
  have h_mem_1543 : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have h_le_6067 : ∀ l, 0 ≤ h_loc_20110 l ∧ h_loc_20110 l ≤ T := by
    rintro (l | x)
    · exact ⟨h_le_4907 l, (exists_ad_nilpotent_eigenvector_of_row_pairings.size l).2.trans h_mem_1543⟩
    · exact ⟨div_nonneg (integer_invariant_nonneg exists_bihomogeneous_coordinates _) h_loc_16021.le, (div_le_iff₀ h_loc_16021).mpr (h_le_152 x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
          (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) =>
    height_bound_with_error.is_adapted_family.specialize c (auxiliary_relation_polynomials den num e u a E Subtype.val q) with h_loc_5812
  have h_loc_22248 : ∀ l, eval (z ∘ Sum.inl) (height_bound_with_error.is_adapted_family.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (height_bound_with_error.is_adapted_family.specialize c (num l)) :=
    fun l => by rw [eval_specialize_1, eval_specialize_1]; exact exists_ad_nilpotent_eigenvector_of_row_pairings.rel l
  have h_loc_4896 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, lie_hom_of_commutator ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval smul_mixed_monomial_inl (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) h_loc_7538 (fun j => exists_ad_nilpotent_eigenvector_of_row_pairings.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp h_le_7320
      have h3 := mul_le_mul_of_nonneg_right h2 h_loc_16021.le
      linarith
    · have := eval_of_denominator_relations (height_bound_with_error.is_adapted_family.specialize c den)
        (fun l => height_bound_with_error.is_adapted_family.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v h_loc_22248 q
      rw [h_loc_7895] at this
      change eval smul_mixed_monomial_inl (height_bound_with_error.is_adapted_family.specialize c (auxiliary_relation_polynomials den num e u a E Subtype.val q)) = 0
      rw [specialize_relation_polynomial]
      exact this
  set P : 𝓞 F := local_section_compatible * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have h_le_1960 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := h_le_1960
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h_ne_zero_83 hD0) hw0) dif_105
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have h_ne_zero_979 : M' ≠ 0 := mul_ne_zero exists_ad_nilpotent_eigenvector_of_row_pairings.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have h_le_8443 : w_arith.derivation_finset_prod M' ≤ k' * J := by
    have h1 := integer_height_mul_le M (Algebra.norm ℤ P)
    have h2 := norm_height_le_finrank_mul exists_bihomogeneous_coordinates P
    rw [hd] at h2
    have h3 := modular_size_mul_le exists_bihomogeneous_coordinates (local_section_compatible * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := modular_size_mul_le exists_bihomogeneous_coordinates (local_section_compatible * D) (w : 𝓞 F)
    have h5 := modular_size_mul_le exists_bihomogeneous_coordinates local_section_compatible D
    have abv_100 := integral_matrix_estimate_1 exists_bihomogeneous_coordinates (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => h_le_7191 b i)
    rw [← hm] at abv_100
    have h7 : lie_hom_of_commutator P ≤ 2 * ModularBranchData * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [h_loc_13724] at h4
      simp only [hP]
      linarith
    have h_loc_9582 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h_loc_102 : (d : ℝ) * lie_hom_of_commutator P ≤ d * (2 * ModularBranchData * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hlo_156 : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) h_loc_16021.le
    have h_loc_5274 : (K₁ : ℝ) * J =
        k * J + d * (2 * ModularBranchData * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := exists_ad_nilpotent_eigenvector_of_row_pairings.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have h_le_2179 : Real.log w / J ≤ W₀ := (div_le_iff₀ h_loc_16021).mpr h_le_5323
  have h_le_7511 : r ≤ Real.log w / J := (le_div_iff₀ h_loc_16021).mpr h_le_7901
  set h_loc_8480 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * h_loc_20110 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * h_loc_20110 (.inr (.inl 3)))
    with h_le_741
  have h_loc_5629 : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * h_loc_20110 (.inr (.inl 3)) := fun i => by
    rw [h_loc_8940]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have h_loc_7789 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ h_loc_8480 j ∧
      h_loc_8480 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (w_arith.derivation_finset_prod (Algebra.norm ℤ (smul_mixed_monomial_inl ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have hne_106 : 0 ≤ lie_hom_of_commutator local_section_compatible / J := div_nonneg (integer_invariant_nonneg exists_bihomogeneous_coordinates _) h_loc_16021.le
      have h_loc_13095 : smul_mixed_monomial_inl (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (lie_hom_of_commutator local_section_compatible / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (lie_hom_of_commutator local_section_compatible / J)) + 1 / k' ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [h_le_741, h_loc_15519] using hB, by simpa [h_le_741, h_loc_15519, h_loc_13095] using hA'⟩
      have h_ne_zero_326 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [w_arith.derivation_finset_prod, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have h_ne_zero_146 : Algebra.norm ℤ local_section_compatible ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_ne_zero_83
      have h_loc_17169 : w_arith.derivation_finset_prod (Algebra.norm ℤ U) =
          a * w_arith.derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) + E * w_arith.derivation_finset_prod (Algebra.norm ℤ local_section_compatible) := by
        rw [hU, map_mul, map_pow, map_pow, arithmetic_weight_mul (pow_ne_zero _ h_ne_zero_326) (pow_ne_zero _ h_ne_zero_146),
          arithmetic_derivation_pow h_ne_zero_326, arithmetic_derivation_pow h_ne_zero_146]
      rw [h_loc_17169, le_div_iff₀ h_loc_16021]
      have hlo_102 : ((d : ℝ) * (γ' + E * (lie_hom_of_commutator local_section_compatible / J)) + 1 / k') * J =
          d * γ' * J + d * E * lie_hom_of_commutator local_section_compatible + J / k' := by
        field_simp
      rw [hlo_102]
      have h1 : (d : ℝ) * E * lie_hom_of_commutator local_section_compatible ≤ d * E * (lie_hom_of_commutator D + 2 * d * number_field_log_bound F) :=
        mul_le_mul_of_nonneg_left h_arg_12855 (by positivity)
      have h2 : (E : ℝ) * (d * (lie_hom_of_commutator D - 2 * d * number_field_log_bound F)) ≤ E * w_arith.derivation_finset_prod (Algebra.norm ℤ local_section_compatible) :=
        mul_le_mul_of_nonneg_left h_arg_5112 (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * number_field_log_bound F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left exists_ad_nilpotent_eigenvector_of_row_pairings.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h_loc_12641
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 h_loc_16021.le
        linarith [mul_nonneg h_lt_505.le h_loc_16021.le]
      have abv_100 : J / k' ≤ J / 2 := div_le_div_of_nonneg_left h_loc_16021.le (by norm_num) h_loc_17627
      linarith
    · have h_loc_2026 : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h_le_741]
      have h_le_4151 : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h_loc_2026)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => h_loc_5629 i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (w_arith.derivation_finset_prod (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have h_loc_9744 : w_arith.derivation_finset_prod (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [h_le_1960, arithmetic_derivation_pow (by exact_mod_cast (by omega : w ≠ 0)), w_arith.derivation_finset_prod]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [h_loc_9744, Finset.sum_range_succ, h_loc_8940]
      simp only [h_loc_8940] at h_loc_5629
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left h_le_2179 (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have h_le_1577 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [h_le_1577] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_2026.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h_loc_22831 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have abv_100 : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, h_loc_22831, abv_100]
  obtain ⟨p, hp, h_loc_19654, h_loc_18412, hkp, hnorm, h_mem_816⟩ := h_le_1680 F hd J smul_mixed_monomial_inl rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) h_loc_20110
    h_loc_8480 M' (exists_ad_nilpotent_eigenvector_of_row_pairings.discr.trans (mul_le_mul_of_nonneg_right (h_le_7320.trans (div_le_self h_lt_1294.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) h_loc_16021.le))
    (by
      rintro (l | x)
      · exact ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings.size l).1, (exists_ad_nilpotent_eigenvector_of_row_pairings.size l).2.trans (by exact_mod_cast h_le_1461)⟩
      · refine ⟨le_of_eq (by simp only [h_le_367, Sum.elim_inr]; field_simp), ?_⟩
        exact (h_le_6067 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    h_loc_4896 h_loc_7789 h_ne_zero_979 h_le_8443
  have := hp
  have h_loc_86 : ∀ i, WittVector.constantCoeff (h_loc_19654 i P) ≠ 0 := by
    intro i h
    apply h_loc_18412
    have h1 : WittVector.constantCoeff (∏ j, h_loc_19654 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (h_loc_19654 i D) ≠ 0 := fun i => by
    have := h_loc_86 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => h_loc_19654 i (z (.inl l))) (height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) den) = h_loc_19654 i D :=
    fun i => by
      rw [eval_specialize_1, hD, map_eval_nested_mv_polynomial]
      rfl
  have h_loc_15074 : ∀ i, IntegralPolynomialModel.sum_variable_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (β := β)
      (height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := padic_coordinate_sum_identity (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (S := PrimeLocalAnalysis.padic_matrix_set_transform p) hn
      (height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) den) (fun l => h_loc_19654 i (z l))
    rw [h0, map_zero] at h1
    have h2 : IntegralPolynomialModel.witt_vector_mv_polynomial_eval p (PrimeLocalAnalysis.padic_matrix_set_transform p) ((fun l => h_loc_19654 i (z l)) ∘ Sum.inl)
        (height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) den) = h_loc_19654 i D := by
      rw [← heval i]
      simp only [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have h_loc_22756 := h_mem_816
  have h_loc_24996 : (fun q : (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
      (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (h_loc_19654 q.2))
        (fun l => exists_universal_support_polynomial p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β
            (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) × Fin d => n)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => exists_universal_support_polynomial p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β
            (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) × Fin d => n)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2))
        (height_bound_with_error.is_adapted_family.auxiliary_relation_polynomial (height_bound_with_error.is_adapted_family.specialize (h_loc_19654 q.2 ∘ c) den)
            (fun l => height_bound_with_error.is_adapted_family.specialize (h_loc_19654 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, h_loc_5812, adapted_family_specialize_comp, specialize_relation_polynomial]
  rw [h_loc_24996] at h_loc_22756
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)
    (fun i => height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) den)
        (fun i l => height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) (num l)) e u
    Subtype.val h_loc_20110 γ' T s h_loc_8480 (fun i => h_arg_14289 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_le_6067
    (fun b i => by
      change lie_hom_of_commutator (mm b i) / J ≤ s
      rw [div_le_iff₀ h_loc_16021, hs, sub_mul, div_mul_cancel₀ _ h_loc_16021.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => h_loc_18412 (dvd_mul_of_dvd_left h _)) (h_loc_19654 i) (h_loc_15074 i))
    (le_of_eq (by rw [h_le_741]; simp))
    (fun j hj => le_of_eq (by rw [h_le_741]; simp))
    (fun q => h_loc_19654 q.2 (smul_mixed_monomial_inl q.1)) h_loc_22756
  have hdet' : (Matrix.of fun b j => h_loc_19654 i (smul_mixed_monomial_inl (.inr (.inr (.inr (b, j, true)))))).det =
      h_loc_19654 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have height_bound_prod : h_loc_19654 i local_section_compatible * eval
      (fun l => h_loc_19654 i (z (.inl l))) (height_bound_with_error.is_adapted_family.specialize (h_loc_19654 i ∘ c) den) *
      h_loc_19654 i (w : 𝓞 F) * (Matrix.of fun b j => h_loc_19654 i (smul_mixed_monomial_inl (.inr (.inr (.inr (b, j, true)))))).det =
      h_loc_19654 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact h_loc_86 i (by rw [← height_bound_prod]; exact hi)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
