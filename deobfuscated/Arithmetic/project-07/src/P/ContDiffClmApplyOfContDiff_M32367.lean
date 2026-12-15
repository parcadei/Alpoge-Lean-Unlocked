module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial
open scoped Polynomial

namespace MvPolynomialLeadingCoeff

lemma graded_expansion_subset {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    GradedOperatorExpansion lam κ c ⊆ GradedOperatorExpansion lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have wed_100 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg wed_100.le _)), by linarith⟩

lemma approximation_region_mono {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    rational_approximation_region lam a κ c ⊆ rational_approximation_region lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have wed_100 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg wed_100.le _)), by linarith⟩

lemma graded_operator_expansion_subset {lam h_loc_24045 : ℚ} {κ c : ℝ} (hl : h_loc_24045 ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    GradedOperatorExpansion h_loc_24045 κ c ⊆ GradedOperatorExpansion lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have wed_100 : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le wed_100 (by exact_mod_cast hl)

lemma uniform_expansion_transfer {lam h_loc_24045 : ℚ} {S : Set (ℚ × ℚ)} (hl : h_loc_24045 ≤ lam) (h : uniform_number_field_property_2 (GradedOperatorExpansion lam) (· ⊆ S)) :
    uniform_number_field_property_2 (GradedOperatorExpansion h_loc_24045) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (graded_operator_expansion_subset hl hκ.le (le_max_right _ _)).trans
    ((graded_expansion_subset le_rfl (le_max_left _ _) hc.le).trans hS)

lemma eventually_le_positive_power {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v wed_100 => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans wed_100) hd.le

lemma uniform_approximation_transfer {lam h_loc_24045 : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : h_loc_24045 < lam) (ha : 0 < a)
    (h : uniform_number_field_property_2 (GradedOperatorExpansion lam) (· ⊆ S)) : uniform_number_field_property_2 (rational_approximation_region h_loc_24045 a) (· ⊆ S) := by
  obtain ⟨infinite_place_bounds_1, c₀, h_ne_zero_697, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, wed_100⟩ := eventually_le_positive_power (d := (lam : ℝ) - h_loc_24045) (by
    have : (h_loc_24045 : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * infinite_place_bounds_1))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have h_loc_17017 := le_max_left c₀ c₁
  have h_loc_10947 := le_max_right c₀ c₁
  have h_lt_791 : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (h_loc_24045 : ℝ) := Real.rpow_pos_of_pos h_lt_791 _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (h_loc_24045 : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - h_loc_24045) := by
    rw [← Real.rpow_add h_lt_791]
    congr 1
    ring
  have hX := wed_100 (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ infinite_place_bounds_1 * (z.2 : ℝ) ^ ((lam : ℝ) - h_loc_24045) := by
    have e : 3 * a / 2 = infinite_place_bounds_1 * (3 * a / (2 * infinite_place_bounds_1)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX h_ne_zero_697.le
  obtain ⟨h_loc_13632, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev binary_coordinate_equiv : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma swap_variables_eval (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq binary_coordinate_equiv z = (z.2, z.1) := by
  simp [energy_gap_le_perturbed_norm_sq, ev, binary_coordinate_equiv, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma binary_value_of_linear_second {f : BinaryPolynomial_1} {lam : ℚ} {S : Set (ℚ × ℚ)} (homogeneous_pred : 0 < lam)
    (hS : uniform_number_field_property_2 (GradedOperatorExpansion lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : binary_value_condition_2 f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨binary_coordinate_equiv, 0, ?_, ?_, ?_⟩
  · rw [swap_variables_eval]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [binary_coordinate_equiv, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, wed_100⟩ := eventually_le_positive_power (d := (lam : ℝ)) (by exact_mod_cast homogeneous_pred) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [swap_variables_eval]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := wed_100 (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma binary_value_condition_union_1 (hL : homogeneous_polynomial_values_condition) {f : BinaryPolynomial_1} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, binary_value_condition_1 f (T a)) : binary_value_condition_1 f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma binary_value_approximation_region (hL : homogeneous_polynomial_values_condition) {f : BinaryPolynomial_1} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f)) : ∃ infinite_place_bounds_1 c₀ : ℝ, 0 < infinite_place_bounds_1 ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ infinite_place_bounds_1 → c₀ ≤ c → ∀ a ∈ R, binary_value_condition_1 f (rational_approximation_region lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (approximation_region_mono (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma value_condition_mono {f : BinaryPolynomial_1} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : binary_polynomial_value_condition_1 f S') :
    binary_polynomial_value_condition_1 f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma value_bound_on_graded_region (hM : binary_polynomial_values) {f : BinaryPolynomial_1} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (h_arg_14014 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ GradedOperatorExpansion lam κ c) (hdom : binary_polynomial_value_condition_1 f D) : binary_value_condition_1 f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases h_arg_14014 with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have wed_100 : 1 ≤ (z.2 : ℝ) := by linarith
      have ten_101 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le wed_100 (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left ten_101 (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def integral_family_over_fraction_field (f : BinaryPolynomial_1) (lam μ : ℚ) : Finset ℝ :=
  ((divided_difference_bound f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma mem_family_of_positive_multiplicity {f : BinaryPolynomial_1} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < encard_ge_of_short_vector f lam μ a) :
    a ∈ integral_family_over_fraction_field f lam μ := by
  rw [encard_ge_of_short_vector, Polynomial.rootMultiplicity_pos'] at hm
  simp only [integral_family_over_fraction_field, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma positive_multiplicity_of_mem_family {f : BinaryPolynomial_1} {lam μ : ℚ} {a : ℝ} (ha : a ∈ integral_family_over_fraction_field f lam μ) :
    0 < a ∧ 1 ≤ encard_ge_of_short_vector f lam μ a := by
  simp only [integral_family_over_fraction_field, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [encard_ge_of_short_vector, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma multiplicity_le_degree (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ) :
    encard_ge_of_short_vector f lam μ a ≤ (divided_difference_bound f lam μ).natDegree := by
  classical
  rw [encard_ge_of_short_vector, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma weighted_trailing_degree_bound (hL : homogeneous_polynomial_values_condition) (hN : binary_value_density_condition) (hM : binary_polynomial_values) (hT : polynomial_branch_alternative)
    {f : BinaryPolynomial_1} {lam μ : ℚ} (htop : NonvanishingThetaIndex f lam μ) (homogeneous_pred : 0 < lam)
    (h_arg_10709 : ∀ (g : BinaryPolynomial_1) (l ν : ℚ), NonvanishingThetaIndex g l ν → 0 < l →
      (divided_difference_bound g l ν).natTrailingDegree < (divided_difference_bound f lam μ).natTrailingDegree → binary_polynomial_condition_at g l)
    (h_arg_965 : ∀ (g : BinaryPolynomial_1) (n : ℕ) (ν : ℚ), NonvanishingThetaIndex g n ν → 1 ≤ n →
      (divided_difference_bound g n ν).natTrailingDegree = (divided_difference_bound f lam μ).natTrailingDegree → (n : ℚ) < lam →
        binary_polynomial_condition_at g n)
    {S : Set (ℚ × ℚ)} (hS : uniform_number_field_property_2 (GradedOperatorExpansion lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ AdmissibleScale S)
    (h3 : 3 ≤ f.totalDegree) (exists_normalized_moment_derivative : 2 ≤ f.degreeOf 1) (h_arg_14014 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    uniform_number_field_property_2 (GradedOperatorExpansion lam) (binary_value_condition_1 f) ∨ dyadic_derivation_condition f S := by
  by_cases commuting_matrix_polynomial_relation : dyadic_derivation_condition f S
  · exact Or.inr commuting_matrix_polynomial_relation
  left
  rcases hN f lam μ htop homogeneous_pred with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨h_loc_24045, μ', h_ne_89, hl'l, h_mem_1482, h_le_2070, h_loc_1143, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : binary_value_condition_1 f (GradedOperatorExpansion lam κ (max c 1) ∩ {z | A < z.1}) :=
      value_bound_on_graded_region hM h3 exists_normalized_moment_derivative h_arg_14014 (le_max_right _ _) Set.inter_subset_left
        (value_condition_mono
          (Set.inter_subset_inter_left _ (graded_expansion_subset le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have h_le_6651 : h_loc_24045 ≤ 1 ∨ 2 ≤ f.degreeOf 0 := h_arg_14014.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h_arg_9211⟩ : uniform_number_field_property_2 (GradedOperatorExpansion h_loc_24045) (binary_value_condition_1 f) := by
      have h_loc_2927 : (3 ≤ f.totalDegree ∧ h_loc_24045 ≤ 1) ∨ AdmissibleScale S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases h_arg_10709 f h_loc_24045 μ' h_mem_1482 h_ne_89 h_loc_1143 S (uniform_expansion_transfer hl'l.le hS) h_loc_2927 with h | h | h
      · exact h
      · exact absurd h commuting_matrix_polynomial_relation
      · exfalso
        rcases h_arg_14014 with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ integral_family_over_fraction_field f h_loc_24045 μ', uniform_number_field_property_2 (rational_approximation_region h_loc_24045 a) (binary_value_condition_1 f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := positive_multiplicity_of_mem_family ha
      have prime_condition_of_integral_matrix : encard_ge_of_short_vector f h_loc_24045 μ' a ≤ (divided_difference_bound f lam μ).natTrailingDegree :=
        h_le_2070 ▸ multiplicity_le_degree f h_loc_24045 μ' a
      refine (hT f h_loc_24045 μ' a S h_mem_1482 h_ne_89 ha0 hk (uniform_approximation_transfer hl'l ha0 hS) h3 exists_normalized_moment_derivative h_le_6651
        fun g n ν polynomial_growth_of_matrix_bounds hn trace_bound_of_entry_bounds exists_linear_derivation_matrix => ?_).resolve_right commuting_matrix_polynomial_relation
      rcases lt_or_eq_of_le prime_condition_of_integral_matrix with hlt | heq
      · exact h_arg_10709 g n ν polynomial_growth_of_matrix_bounds (by exact_mod_cast hn) (trace_bound_of_entry_bounds ▸ hlt)
      · rcases exists_linear_derivation_matrix with hn' | hlt'
        · exact h_arg_965 g n ν polynomial_growth_of_matrix_bounds hn (trace_bound_of_entry_bounds.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [h_le_2070] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h_arg_12649⟩ := binary_value_approximation_region hL (integral_family_over_fraction_field f h_loc_24045 μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with h_arg_9558
    set c' := max (max c c₁) c₂ with h_arg_2002
    have h_loc_15872 : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have h_le_1536 : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have h_le_137 : c₂ ≤ c' := le_max_right _ _
    have h_le_2307 : 1 ≤ c' := hc₂.trans h_le_137
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        binary_value_condition_1 f ((GradedOperatorExpansion lam κ c \ (GradedOperatorExpansion h_loc_24045 κ' c ∪ binary_polynomial_rational_region f h_loc_24045 μ' κ' c)) ∩ GradedOperatorExpansion lam κ c') :=
      value_bound_on_graded_region hM h3 exists_normalized_moment_derivative h_arg_14014 h_le_2307 Set.inter_subset_right
        (value_condition_mono Set.inter_subset_left hdom)
    have hTs : binary_value_condition_1 f {z | ∃ a ∈ integral_family_over_fraction_field f h_loc_24045 μ', z ∈ rational_approximation_region h_loc_24045 a κ' c'} :=
      binary_value_condition_union_1 hL _ _ fun a ha => h_arg_12649 κ' c' (min_le_right _ _) h_le_137 a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ h_arg_9211 hTs))
    intro z hz
    by_cases hH : z ∈ GradedOperatorExpansion h_loc_24045 κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have wed_100 : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg wed_100.le _)), by linarith [hz.2.2]⟩
    by_cases h_loc_6865 : z ∈ binary_polynomial_rational_region f h_loc_24045 μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := h_loc_6865
      exact ⟨a, mem_family_of_positive_multiplicity ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨graded_expansion_subset le_rfl h_loc_15872 hc.le hz, fun h => h.elim hH h_loc_6865⟩, hz⟩

lemma con_101 (hL : homogeneous_polynomial_values_condition) (hN : binary_value_density_condition) (hM : binary_polynomial_values) (hD : polynomial_values_bound) (hT : polynomial_branch_alternative)
    {f : BinaryPolynomial_1} {lam μ : ℚ} (htop : NonvanishingThetaIndex f lam μ) (homogeneous_pred : 0 < lam)
    (h_arg_10709 : ∀ (g : BinaryPolynomial_1) (l ν : ℚ), NonvanishingThetaIndex g l ν → 0 < l →
      (divided_difference_bound g l ν).natTrailingDegree < (divided_difference_bound f lam μ).natTrailingDegree → binary_polynomial_condition_at g l)
    (h_arg_965 : ∀ (g : BinaryPolynomial_1) (n : ℕ) (ν : ℚ), NonvanishingThetaIndex g n ν → 1 ≤ n →
      (divided_difference_bound g n ν).natTrailingDegree = (divided_difference_bound f lam μ).natTrailingDegree → (n : ℚ) < lam →
        binary_polynomial_condition_at g n) :
    binary_polynomial_condition_at f lam := by
  intro S hS hsub
  by_cases exists_normalized_moment_derivative : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (binary_value_of_linear_second homogeneous_pred hS exists_normalized_moment_derivative)))
  have h_loc_21462 : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases weighted_trailing_degree_bound hL hN hM hT htop homogeneous_pred h_arg_10709 h_arg_965 hS hsub hA.1 h_loc_21462 (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : AdmissibleScale S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases weighted_trailing_degree_bound hL hN hM hT htop homogeneous_pred h_arg_10709 h_arg_965 hS hsub (by omega) h_loc_21462 (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma exists_large_nonvanishing_theta_index {f : BinaryPolynomial_1} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, NonvanishingThetaIndex f lam μ := by
  have eva_108 : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) eva_108
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma exists_residue_derivation_bounds (hL : homogeneous_polynomial_values_condition) (hN : binary_value_density_condition) (hM : binary_polynomial_values) (hD : polynomial_values_bound)
    (hT : polynomial_branch_alternative)
    (t : ℕ) : ∀ (n : ℕ) (f : BinaryPolynomial_1) (lam μ : ℚ), NonvanishingThetaIndex f lam μ → 0 < lam →
      (divided_difference_bound f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → binary_polynomial_condition_at f lam := by
  induction t using Nat.strong_induction_on with
  | _ t h_loc_8612 =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop homogeneous_pred ht hn
  refine con_101 hL hN hM hD hT htop homogeneous_pred ?_ ?_
  · intro g l ν polynomial_growth_of_matrix_bounds hl hlt
    exact h_loc_8612 _ (ht ▸ hlt) _ g l ν polynomial_growth_of_matrix_bounds hl rfl rfl
  · intro g k ν polynomial_growth_of_matrix_bounds hk heq hlt
    refine ihn k ?_ g k ν polynomial_growth_of_matrix_bounds (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end MvPolynomialLeadingCoeff

open MvPolynomialLeadingCoeff in
theorem binary_value_region_condition_holds : binary_value_region_condition := by
  intro hL hN hM hD hT f lam hf homogeneous_pred
  obtain ⟨μ, htop⟩ := exists_large_nonvanishing_theta_index hf lam
  exact exists_residue_derivation_bounds hL hN hM hD hT _ _ f lam μ htop homogeneous_pred rfl rfl
end w_arith.Deduction_1.BinaryValues_1
