module

public import P.CommuteOrBoundedCommonMultiple_M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem threshold_pair_card_bound (n g : ℕ) :
    Fintype.card (extension_index_1 n g) = (threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem threshold_pair_card_estimate (n g : ℕ) :
    Fintype.card (indexed_field_data n g) = (Finset.univ \ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem card_index_sum (n g : ℕ) :
    Fintype.card (extension_index_1 n g) + Fintype.card (indexed_field_data n g) = (commute_or_bounded_common_multiple n + 1) * 2 ^ g := by
  rw [threshold_pair_card_bound, threshold_pair_card_estimate, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem field_extension_bound_eq_1 (N n M g : ℕ) : field_extension_bound_1 N n M g = N * n * M * Fintype.card (extension_index_1 n g) := by
  simp only [field_extension_bound_1, Fintype.card_prod, Fintype.card_fin]
  ring

theorem extension_degree_eq_product (N n M g : ℕ) : extension_degree_bound_in_four_parameters N n M g = N * n * M * Fintype.card (indexed_field_data n g) := by
  simp only [extension_degree_bound_in_four_parameters, Fintype.card_prod, Fintype.card_fin]
  ring

theorem field_extension_bound_eq (N n M g : ℕ) :
    field_extension_bound_1 N n M g + extension_degree_bound_in_four_parameters N n M g = N * n * M * ((commute_or_bounded_common_multiple n + 1) * 2 ^ g) := by
  rw [field_extension_bound_eq_1, extension_degree_eq_product, ← card_index_sum, mul_add]

theorem extension_degree_le_field_bound_mul (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : extension_degree_bound_in_four_parameters N n M g ≤ 60 * field_extension_bound_1 N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := card_compl_threshold_pairs_le (k := n) (r := commute_or_bounded_common_multiple n) hn rfl hD
  rw [extension_degree_eq_product, field_extension_bound_eq_1, threshold_pair_card_estimate, threshold_pair_card_bound]
  calc N * n * M * (Finset.univ \ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)).card) := by ring

theorem one_le_card_index_type {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (extension_index_1 n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (commute_or_bounded_common_multiple n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have ten_101 : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [threshold_index_pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    ten_101]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem one_le_field_extension_bound {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ field_extension_bound_1 N n M g := by
  rw [field_extension_bound_eq_1]
  have h := one_le_card_index_type hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem integer_count_of_extension_bound {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t)) (t : Fin (field_extension_bound_1 N n M g)) :
    integer_count_condition β₀ η n (extension_degree_profile (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := h_mem_156 ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [extension_degree_profile, h0, Nat.zero_sub]

theorem extension_index_estimate {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t)) (h_loc_4690 : β₀ ≤ 1 / 100) (hη : 0 < η) (h_loc_7175 : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (extension_degree_bound_in_four_parameters N n M g)) (b : Bool) :
    integer_count_condition β₀ η n (extended_index_family (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have h_le_2750 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact h_loc_7175
  have analytic_bound_of_normalizer_reduction : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (integer_count_scale_estimate (k := n) (h := 1) f h_mem_156 h_loc_4690 one_pos hη (r := commute_or_bounded_common_multiple n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD h_le_2750 2 ⌈x⌉₊ analytic_bound_of_normalizer_reduction).2 _

theorem sum_fin_reindex_triple {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem scaled_cardinality_bound {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ weighted_multiplicity_sum_1 β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (integer_scale_cutoff β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := quadratic_count_lower_bound (k := n) f h_mem_156 hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold weighted_multiplicity_sum_1 at h
  simp only [sum_fin_reindex_triple] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem sum_encoded_indices {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (field_extension_bound_1 N n M g), ((extension_degree_profile (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (extension_index_1 n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (field_extension_bound_1 N n M g), ((extension_degree_profile (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × extension_index_1 n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × extension_index_1 n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem weight_count_lower_bound {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ weighted_multiplicity_sum_1 β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ weighted_multiplicity_sum_1 β₀ η (extension_degree_profile (n := n) (M := M) f g) := by
  have h := scaled_cardinality_bound f h_mem_156 hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (extension_index_1 n g) := by exact_mod_cast one_le_card_index_type hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((field_extension_bound_1 N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (extension_index_1 n g) := by
    rw [field_extension_bound_eq_1]; push_cast; ring
  unfold weighted_multiplicity_sum_1
  simp only [sum_encoded_indices, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (extension_index_1 n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (extension_index_1 n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound
