module

public import P.PolynomialListSizeBounds_M65761
public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisIndexStepSpec_M77663
public import P.EncodingBoundsOfSmallRange_M23469
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.IntervalIndexUnique_M92070

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def prime_sum_parameters (E : BlowupSequenceOpenCover L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : PrimeSumParameters_1 L :=
  fun τ j k => if (τ, j) = V then 0 else E.prime_data_of_galois_weights σ r τ j k

open Classical in
def witt_polynomial_bounds (E : BlowupSequenceOpenCover L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : PolynomialListBounds L :=
  fun τ j => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem nonzero_polynomial_entry_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → PolynomialListBounds L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.PolynomialListSizeBounds f n m F Λ) (period_pairing_add_left_1 : f a τ i ≠ 0)
    (hq : SmallRangeSequence E.w E.sc m q) :
    E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F) =
        E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F (E.galois_index_step (τ, i))) +
          E.frame_vanishing_and_independence (prime_sum_parameters E (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F (E.galois_index_step (τ, i))) ∧
      E.EncodingSizeBounds m (E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F (E.galois_index_step (τ, i)))) q ∧
      E.EncodingSizeBounds m (E.frame_vanishing_and_independence (prime_sum_parameters E (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F (E.galois_index_step (τ, i)))) q ∧
      E.EncodingSizeBounds m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) q ∧
      E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F (E.galois_index_step (τ, i))) τ' j μ ≤
        E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds (E.galois_index_step (τ, i)).1 (E.galois_index_step (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.frame_vanishing_and_independence (prime_sum_parameters E (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F (E.galois_index_step (τ, i))) τ' j μ ≤
        E.exists_multiple_of_eigenvalue_mem (witt_polynomial_bounds E F (E.galois_index_step (τ, i))) τ' j μ) ∧
      (∀ τ' j, galois_polynomial_bounds (E.galois_index_step (τ, i)).1 (E.galois_index_step (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, witt_polynomial_bounds E F (E.galois_index_step (τ, i)) τ' j ≤ m) ∧
      E.compatible_polynomial_bounds (galois_polynomial_bounds (E.galois_index_step (τ, i)).1 (E.galois_index_step (τ, i)).2 F) (witt_polynomial_bounds E F (E.galois_index_step (τ, i))) ∧
      ((E.lie_word_functional_of_graph_condition (galois_polynomial_bounds (E.galois_index_step (τ, i)).1 (E.galois_index_step (τ, i)).2 F) +
          E.lie_word_functional_of_graph_condition (witt_polynomial_bounds E F (E.galois_index_step (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.conjugate_index_1 (galois_polynomial_bounds (E.galois_index_step (τ, i)).1 (E.galois_index_step (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.conjugate_index_1 (witt_polynomial_bounds E F (E.galois_index_step (τ, i))) W ≤ F) := by
  classical
  set V := E.galois_index_step (τ, i) with h_arg_13208
  set σ := E.conjugate_bound_sequence (combine_polynomial_list_bounds f) with h_arg_14565
  have h_loc_21171 : i < E.preserves_product_and_polynomial := by have := hI.support_add_lt a τ i period_pairing_add_left_1; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_loc_21171⟩
  have h_mem_2350 : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.preserves_product_and_polynomial → E.galois_index_step (τ', j) = (τ', j) → (τ', j) ∈ E.configuration_weight_sum := by
    intro τ' j hj ht
    unfold BlowupSequenceOpenCover.configuration_weight_sum
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have h_le_4700 : E.galois_index_step V = V := PolynomialLocus.galois_index_step_idempotent_1 E (τ, i)
  have hV2 : V.2 < E.preserves_product_and_polynomial := PolynomialLocus.index_step_lt E (x := (τ, i)) h_loc_21171
  have h_loc_12459 : ∀ W ∈ E.configuration_weight_sum, ∀ k, σ W k ≤ E.A := fun W hW k => (E.combined_conjugate_bound_le hI hW k).trans hI.scaled_quotient_le
  have hanti : ∀ W ∈ E.configuration_weight_sum, Antitone (σ W) := fun W hW => (E.conjugate_bounds_nonneg (combine_polynomial_list_bounds f) hW).1
  have h_monic_9 : F ≤ m := hI.degree_le_size
  have hm1 : 1 ≤ m := hI.one_le_parameter.trans hI.n_le_m
  have projective_residue_value_3 : ∀ τ' j k, E.prime_data_of_galois_weights σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (h_loc_12459 _ (h_mem_2350 hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have h_le_1471 : ∀ τ' j k, E.prime_data_of_galois_weights σ F τ' j (k + 1) ≤ E.prime_data_of_galois_weights σ F τ' j k := by
    intro τ' j k
    simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
    by_cases hc : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (h_mem_2350 hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have h_le_8021 : ∀ τ' j k, F ≤ k → E.prime_data_of_galois_weights σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have h_le_2042 : ∀ τ' j k, m ≤ k → E.prime_data_of_galois_weights σ F τ' j k = 0 := fun τ' j k hk => h_le_8021 τ' j k (h_monic_9.trans hk)
  have hT : ∀ τ' j k, E.weighted_prime_data (σ V) F V τ' j k = if (τ', j) = V then E.prime_data_of_galois_weights σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have h_loc_17870 : j < E.preserves_product_and_polynomial := hj ▸ hV2
      rw [if_pos h]
      simp [BlowupSequenceOpenCover.weighted_prime_data,   BlowupSequenceOpenCover.prime_data_of_galois_weights, h, h_le_4700, h_loc_17870]
    · rw [if_neg h]
      simp [BlowupSequenceOpenCover.weighted_prime_data, h]
  have hR : ∀ τ' j k, prime_sum_parameters E σ F V τ' j k = if (τ', j) = V then 0 else E.prime_data_of_galois_weights σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) = E.frame_vanishing_and_independence (E.weighted_prime_data (σ V) F V) + E.frame_vanishing_and_independence (prime_sum_parameters E σ F V) := by
    funext τ' k μ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have h_le_4761 : ∀ τ' j k, E.weighted_prime_data (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact projective_residue_value_3 _ _ _
    · exact zero_le_one
  have h_le_3743 : ∀ τ' j k, E.weighted_prime_data (σ V) F V τ' j (k + 1) ≤ E.weighted_prime_data (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact h_le_1471 _ _ _
    · exact le_rfl
  have h_le_1557 : ∀ τ' j k, m ≤ k → E.weighted_prime_data (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact h_le_2042 _ _ _ hk
    · rfl
  have h_le_1991 : ∀ τ' j k, prime_sum_parameters E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact projective_residue_value_3 _ _ _
  have h_le_933 : ∀ τ' j k, prime_sum_parameters E σ F V τ' j (k + 1) ≤ prime_sum_parameters E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact h_le_1471 _ _ _
  have h_le_4542 : ∀ τ' j k, m ≤ k → prime_sum_parameters E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact h_le_2042 _ _ _ hk
  have h_le_6571 : E.EncodingSizeBounds m (E.frame_vanishing_and_independence (E.weighted_prime_data (σ V) F V)) q :=
    ⟨hm1, hI.nat_abs_le_level_bound, hI.m_le_z, PolynomialLocus.frame_power_series_condition_1 E h_le_4761 h_le_3743 h_le_1557, hq⟩
  have hne_107 : E.EncodingSizeBounds m (E.frame_vanishing_and_independence (prime_sum_parameters E σ F V)) q :=
    ⟨hm1, hI.nat_abs_le_level_bound, hI.m_le_z, PolynomialLocus.frame_power_series_condition_1 E h_le_1991 h_le_933 h_le_4542, hq⟩
  have h_ne_zero_1014 : E.EncodingSizeBounds m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) q :=
    ⟨hm1, hI.nat_abs_le_level_bound, hI.m_le_z, PolynomialLocus.frame_power_series_condition_1 E projective_residue_value_3 h_le_1471 h_le_2042, hq⟩
  have h_loc_4252 : E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q := by
    refine E.encoding_bounds_of_small_range _ (fun τ' j => ?_) hm1 hI.nat_abs_le_level_bound hI.m_le_z hq
    unfold galois_polynomial_bounds
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have h_le_3436 : ∀ τ' j μ, E.frame_vanishing_and_independence (E.weighted_prime_data (σ V) F V) τ' j μ ≤ E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds V.1 V.2 F) τ' j μ := by
    refine PolynomialLocus.frame_weight_le E h_le_4761 (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [galois_polynomial_bounds, h1, h2, and_self, if_true] at hk
      exact h_le_8021 _ _ _ (not_lt.1 hk)
    · rfl
  have h_loc_46 : ∀ τ' j μ, E.frame_vanishing_and_independence (prime_sum_parameters E σ F V) τ' j μ ≤ E.exists_multiple_of_eigenvalue_mem (witt_polynomial_bounds E F V) τ' j μ := by
    refine PolynomialLocus.frame_weight_le E h_le_1991 (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ', j) = (τ', j)
      · have hg : witt_polynomial_bounds E F V τ' j = F := by
          simp only [witt_polynomial_bounds]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact h_le_8021 _ _ _ (not_lt.1 hk)
      · simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have h_mem_1413 : ∀ τ' j, galois_polynomial_bounds V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold galois_polynomial_bounds; split_ifs
    · exact h_monic_9
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, witt_polynomial_bounds E F V τ' j ≤ m := by
    intro τ' j; unfold witt_polynomial_bounds; split_ifs
    · exact h_monic_9
    · exact Nat.zero_le _
  have hap : E.compatible_polynomial_bounds (galois_polynomial_bounds V.1 V.2 F) (witt_polynomial_bounds E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold galois_polynomial_bounds at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold witt_polynomial_bounds at hgy
    split_ifs at hgy with hc
    · have hy' : E.galois_index_step y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, h_le_4700, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.card_eq_finrank_1, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_loc_6983 : ∀ g : PolynomialListBounds L, (∀ τ' j, g τ' j ≤ F) → E.lie_word_functional_of_graph_condition g ≤ Fintype.card E.w.D * E.preserves_product_and_polynomial * F := by
    intro g hg
    unfold BlowupSequenceOpenCover.lie_word_functional_of_graph_condition
    calc ∑ τ', ∑ j ∈ Finset.range E.preserves_product_and_polynomial, g τ' j ≤ ∑ h_arg_3846 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.preserves_product_and_polynomial, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.preserves_product_and_polynomial * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, galois_polynomial_bounds V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold galois_polynomial_bounds; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_loc_23712 : ∀ τ' j, witt_polynomial_bounds E F V τ' j ≤ F := by
    intro τ' j; unfold witt_polynomial_bounds; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_le_3987 : ((E.lie_word_functional_of_graph_condition (galois_polynomial_bounds V.1 V.2 F) + E.lie_word_functional_of_graph_condition (witt_polynomial_bounds E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := h_loc_6983 _ hgV
    have h2 := h_loc_6983 _ h_loc_23712
    have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.one_le_card_domain
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.extension_set_of_finset := E.w.card_domain_le_bound
    have nonvanishing_on_closed_ball_of_frequently : E.w.extension_set_of_finset ^ 10 ≤ E.Z := E.extension_set_le
    have has_deriv_at_linear_mul_difference : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ exists_normalized_moment_derivative (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.extension_set_of_finset ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have h_loc_13288 : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have h_loc_8746 : (E.preserves_product_and_polynomial : ℝ) ≤ E.Z := by
      have hK : E.preserves_product_and_polynomial ≤ E.g.K := by
        rw [E.canonical_order_change_frame]
        have := E.two_le_threshold
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.filtration_mono
    have h_loc_17884 : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 h_monic_9).trans hI.m_le_z
    have hsum : ((E.lie_word_functional_of_graph_condition (galois_polynomial_bounds V.1 V.2 F) + E.lie_word_functional_of_graph_condition (witt_polynomial_bounds E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.preserves_product_and_polynomial * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.lie_word_functional_of_graph_condition (galois_polynomial_bounds V.1 V.2 F) + E.lie_word_functional_of_graph_condition (witt_polynomial_bounds E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.preserves_product_and_polynomial * F + Fintype.card E.w.D * E.preserves_product_and_polynomial * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have h_le_8301 : (0 : ℝ) ≤ E.preserves_product_and_polynomial := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.lie_word_functional_of_graph_condition (galois_polynomial_bounds V.1 V.2 F) + E.lie_word_functional_of_graph_condition (witt_polynomial_bounds E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.preserves_product_and_polynomial * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.preserves_product_and_polynomial * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul h_loc_13288 h_loc_8746 h_le_8301 (by linarith)) h_loc_17884 hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have h_le_520 : ∀ W, E.conjugate_index_1 (galois_polynomial_bounds V.1 V.2 F) W ≤ F := by
    intro W
    unfold BlowupSequenceOpenCover.conjugate_index_1
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = W), galois_polynomial_bounds V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold galois_polynomial_bounds
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have h_le_6849 : ∀ W, E.conjugate_index_1 (witt_polynomial_bounds E F V) W ≤ F := by
    intro W
    unfold BlowupSequenceOpenCover.conjugate_index_1
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = W), witt_polynomial_bounds E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.galois_index_step x = W := (Finset.mem_filter.1 hx).2
          unfold witt_polynomial_bounds
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.galois_index_step x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, h_le_6571, hne_107, h_ne_zero_1014, h_loc_4252, h_le_3436, h_loc_46, h_mem_1413, hdR, hap, h_le_3987, h_le_520, h_le_6849⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8

end
