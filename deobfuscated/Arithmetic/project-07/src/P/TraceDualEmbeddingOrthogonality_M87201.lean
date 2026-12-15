module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace MvPolynomialDecomposition

def binary_polynomial_equiv : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 := renameEquiv ℚ (Equiv.swap 0 1)

lemma swap_coordinates_apply (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq binary_polynomial_equiv z = (z.2, z.1) := by
  simp [energy_gap_le_perturbed_norm_sq, binary_polynomial_equiv, ev]

lemma energy_gap_zero : energy_gap_le_perturbed_norm_sq binary_polynomial_equiv 0 = 0 := by
  simp [swap_coordinates_apply]

lemma swap_vars_involutive (f : BinaryPolynomial_1) : binary_polynomial_equiv (binary_polynomial_equiv f) = f := by
  simp only [binary_polynomial_equiv, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma total_degree_swap_vars (f : BinaryPolynomial_1) : (binary_polynomial_equiv f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (binary_polynomial_equiv f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (binary_polynomial_equiv f) = f from swap_vars_involutive f] at h

lemma degree_of_zero_swap_vars (f : BinaryPolynomial_1) : (binary_polynomial_equiv f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [binary_polynomial_equiv] using h

lemma trace_dual_embedding_orthogonality (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma theta_index_one_of_ne_zero {f : BinaryPolynomial_1} (hf : f ≠ 0) : NonvanishingThetaIndex f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [trace_dual_embedding_orthogonality] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have eva_108 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support eva_108 (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, trace_dual_embedding_orthogonality]
    simp [wt]

lemma ne_zero_of_theta_index {g : BinaryPolynomial_1} {lam μ : ℚ} (h : NonvanishingThetaIndex g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma mem_graded_operator_expansion_one_iff {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ GradedOperatorExpansion 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [GradedOperatorExpansion]

lemma mem_linear_approximation_region {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ rational_approximation_region 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [rational_approximation_region]

lemma binary_value_of_linear_second_1 {f : BinaryPolynomial_1} (h : f.degreeOf 1 ≤ 1) : binary_value_condition_2 f admissible_support_index := by
  refine ⟨binary_polynomial_equiv, 0, energy_gap_zero, by rw [degree_of_zero_swap_vars]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [swap_coordinates_apply]
  exact ⟨hc.le, ht.le⟩

lemma polynomial_action_ext {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    rational_approximation_region lam a κ c ⊆ rational_approximation_region lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma binary_value_condition_union_1 (hL : homogeneous_polynomial_values_condition) (f : BinaryPolynomial_1) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, binary_value_condition_1 f (T a)) : binary_value_condition_1 f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma binary_value_approximation_region (hL : homogeneous_polynomial_values_condition) (f : BinaryPolynomial_1) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, binary_value_condition_1 f (rational_approximation_region lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨h_loc_14707, coeff_add_2, h_loc_9485, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ h_loc_14707, max c coeff_add_2, lt_min hκ h_loc_9485, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (polynomial_action_ext (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (polynomial_action_ext (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end MvPolynomialDecomposition

open MvPolynomialDecomposition in
theorem valuation_extension_bound_holds_1 : quantitative_condition_of_siegel_family := by
  intro hL hA hM hT hS h_arg_6004 f hf
  by_cases commuting_matrix_polynomial_relation : dyadic_derivation_condition f admissible_support_index
  · exact Or.inr commuting_matrix_polynomial_relation
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (binary_value_of_linear_second_1 hd)) commuting_matrix_polynomial_relation
  have has_deriv_at_linear_mul_difference : 2 ≤ f.degreeOf 1 := by omega
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : NonvanishingThetaIndex f 1 (f.totalDegree : ℚ) := theta_index_one_of_ne_zero eq_zero_of_rat_mul_integral
  obtain ⟨h_mem_1338, c1, h_le_1469, hc1, h1⟩ : uniform_number_field_property_2 (GradedOperatorExpansion 1) (binary_value_condition_1 f) := by
    have hsub : uniform_number_field_property_2 (GradedOperatorExpansion 1) (· ⊆ admissible_support_index) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mem_graded_operator_expansion_one_iff] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases h_arg_6004 f 1 eq_zero_of_rat_mul_integral one_pos admissible_support_index hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h commuting_matrix_polynomial_relation
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨h_le_5430, c2, h_loc_17468, nor_101, h2⟩ : uniform_number_field_property_2 (GradedOperatorExpansion 1) (binary_value_condition_1 (binary_polynomial_equiv f)) := by
    have hg0 : binary_polynomial_equiv f ≠ 0 := by
      intro h
      exact eq_zero_of_rat_mul_integral (by simpa using congrArg binary_polynomial_equiv.symm h)
    have hgd : 3 ≤ (binary_polynomial_equiv f).totalDegree := by rwa [total_degree_swap_vars]
    have hsub : uniform_number_field_property_2 (GradedOperatorExpansion 1) (· ⊆ energy_gap_le_perturbed_norm_sq binary_polynomial_equiv ⁻¹' admissible_support_index) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mem_graded_operator_expansion_one_iff] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, swap_coordinates_apply]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases h_arg_6004 _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT binary_polynomial_equiv f admissible_support_index energy_gap_zero).2.2.2.2.2.1 h) commuting_matrix_polynomial_relation
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : binary_value_condition_1 f (energy_gap_le_perturbed_norm_sq binary_polynomial_equiv '' GradedOperatorExpansion 1 h_le_5430 c2) :=
    (hT binary_polynomial_equiv f (GradedOperatorExpansion 1 h_le_5430 c2) energy_gap_zero).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [swap_coordinates_apply]⟩) h2
  set p := (divided_difference_bound f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < encard_ge_of_short_vector f 1 (f.totalDegree : ℚ) a) with hR
  have h_mem_1190 : ∀ a : ℝ, 0 < a → 0 < encard_ge_of_short_vector f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [encard_ge_of_short_vector] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have h_mem_1028 : ∀ a ∈ R, uniform_number_field_property_2 (rational_approximation_region 1 a) (binary_value_condition_1 f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : uniform_number_field_property_2 (rational_approximation_region 1 a) (· ⊆ admissible_support_index) := ⟨a / 2, 1, by positivity, one_pos, fun z hz => by
      rw [mem_linear_approximation_region] at hz
      have h' := (abs_le.1 hz.1).1
      have wed_100 : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast wed_100.le⟩⟩
    rcases hS f 1 _ a admissible_support_index htop one_pos ha0 hm hsub hf has_deriv_at_linear_mul_difference (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => h_arg_6004 g n (ne_zero_of_theta_index hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h commuting_matrix_polynomial_relation
  obtain ⟨h_le_157, curve_point_vanishing_of_fiber_hypotheses, h_le_4497, hc3, h3⟩ := binary_value_approximation_region hL f 1 R h_mem_1028
  have h_loc_24669 : binary_value_condition_1 f (⋃ a ∈ R, rational_approximation_region 1 a h_le_157 curve_point_vanishing_of_fiber_hypotheses) := binary_value_condition_union_1 hL f R _ h3
  set A : ℚ := (⌈1 / h_le_5430⌉₊ : ℚ) with h_arg_14139
  have hA1 : 1 / h_le_5430 ≤ (A : ℝ) := by
    rw [h_arg_14139, Rat.cast_natCast]
    exact Nat.le_ceil _
  have h_ne_zero_861 : (0 : ℝ) ≤ A := by
    rw [h_arg_14139, Rat.cast_natCast]
    positivity
  have hκ : 0 < min h_mem_1338 h_le_157 := lt_min h_le_1469 h_le_4497
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110, hdom⟩ := hA f 1 _ (min h_mem_1338 h_le_157) A htop one_pos hκ
  have h4 : binary_value_condition_1 f
      (GradedOperatorExpansion 1 A integer_ring_criterion_of_saturation \ (GradedOperatorExpansion 1 (min h_mem_1338 h_le_157) integer_ring_criterion_of_saturation ∪ binary_polynomial_rational_region f 1 f.totalDegree (min h_mem_1338 h_le_157) integer_ring_criterion_of_saturation)) := by
    refine hM f _ hdom (fun z hz => ?_) hf has_deriv_at_linear_mul_difference (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := mem_graded_operator_expansion_one_iff.1 hz.1
      have wed_100 : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast wed_100⟩
    · have hz' := (mem_graded_operator_expansion_one_iff.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation)⌉₊
  have hnr : max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : curve_point_vanishing_of_fiber_hypotheses ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have h_le_4618 : integer_ring_criterion_of_saturation ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : admissible_support_index ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ GradedOperatorExpansion 1 h_mem_1338 c1 ∪
      energy_gap_le_perturbed_norm_sq binary_polynomial_equiv '' GradedOperatorExpansion 1 h_le_5430 c2 ∪
      (GradedOperatorExpansion 1 A integer_ring_criterion_of_saturation \ (GradedOperatorExpansion 1 (min h_mem_1338 h_le_157) integer_ring_criterion_of_saturation ∪ binary_polynomial_rational_region f 1 f.totalDegree (min h_mem_1338 h_le_157) integer_ring_criterion_of_saturation)) ∪
      ⋃ a ∈ R, rational_approximation_region 1 a h_le_157 curve_point_vanishing_of_fiber_hypotheses := by
    rintro z ⟨hu, wed_100⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg wed_100])))))
    have nonvanishing_on_closed_ball_of_preconnected : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have h_loc_306 : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have height_cons_one_le_sum : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ h_mem_1338 * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (mem_graded_operator_expansion_one_iff.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ h_le_5430 * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        mem_graded_operator_expansion_one_iff.2 ⟨by exact_mod_cast height_cons_one_le_sum, h42, by simp; linarith⟩,
        by simp [swap_coordinates_apply]⟩))
    by_cases h_le_902 : z ∈ binary_polynomial_rational_region f 1 f.totalDegree (min h_mem_1338 h_le_157) integer_ring_criterion_of_saturation
    · obtain ⟨a, ha, hm, hza⟩ := h_le_902
      rw [mem_linear_approximation_region] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, h_mem_1190 a ha hm, mem_linear_approximation_region.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) height_cons_one_le_sum.le)
    · refine Or.inl (Or.inr ⟨mem_graded_operator_expansion_one_iff.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * h_le_5430 := by rwa [div_le_iff₀ h_loc_17468] at hA1
        have hlt : h_le_5430 * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * h_le_5430) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (h_le_5430 * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le h_ne_zero_861
      · rintro (hz | hz)
        · have hz' := (mem_graded_operator_expansion_one_iff.1 hz).2.1
          have : (min h_mem_1338 h_le_157) * (z.2 : ℝ) ≤ h_mem_1338 * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) height_cons_one_le_sum.le
          exact h31 (by linarith)
        · exact h_le_902 hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) h_loc_24669

end w_arith.Deduction_1.BinaryValues_1
