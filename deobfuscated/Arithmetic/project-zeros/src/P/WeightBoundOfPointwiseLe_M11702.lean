module

public import P.ExistsResidueSpecialization_M80458
public import P.ResidueReindexOfCoordinateAgreement_M27845
public import P.ExistsUniformAffineRelationBound_M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L)

open Classical in
def restrict_polynomial_bounds (f : PolynomialListBounds L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : PolynomialListBounds L :=
  fun τ j => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) ∈ A then f τ j else 0

def transform_polynomial_list (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) : PolynomialListBounds L := restrict_polynomial_bounds E f {V}

open Classical in
def restrict_galois_prime_data (v : PrimeSumParameters_1 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : PrimeSumParameters_1 L :=
  fun τ j k => if E.galois_index_step (τ, j) ∈ A then v τ j k else 0

theorem restrict_singleton_1 (v : PrimeSumParameters_1 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    restrict_galois_prime_data E v {V} = E.transform_prime_data v V := by
  funext τ j k
  simp only [restrict_galois_prime_data, BlowupSequenceOpenCover.transform_prime_data]
  by_cases hV : E.galois_index_step (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem frame_data_eq_vanishing (v : PrimeSumParameters_1 L) : E.frame_vanishing_and_independence (restrict_galois_prime_data E v E.configuration_weight_sum) = E.frame_vanishing_and_independence v := by
  funext τ k μ
  unfold BlowupSequenceOpenCover.frame_vanishing_and_independence
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [restrict_galois_prime_data]
  rw [if_pos (mem_configuration_of_fixed E τ (Finset.mem_range.1 hj))]

open Classical in
theorem galois_prime_data_add_bound (v : PrimeSumParameters_1 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.frame_vanishing_and_independence (restrict_galois_prime_data E v (insert V A)) = E.frame_vanishing_and_independence (restrict_galois_prime_data E v A) + E.frame_vanishing_and_independence (E.transform_prime_data v V) := by
  funext τ k μ
  simp only [Pi.add_apply, BlowupSequenceOpenCover.frame_vanishing_and_independence]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [restrict_galois_prime_data, BlowupSequenceOpenCover.transform_prime_data, Finset.mem_insert]
  by_cases h1 : E.galois_index_step (τ, j) = V
  · have h2 : E.galois_index_step (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.galois_index_step (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem frame_condition_transform_prime (v : PrimeSumParameters_1 L) : E.frame_vanishing_and_independence v = ∑ V ∈ E.configuration_weight_sum, E.frame_vanishing_and_independence (E.transform_prime_data v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.transform_prime_data]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (mem_configuration_of_fixed E τ (Finset.mem_range.1 hj))]

theorem restricted_polynomial_bound {v : PrimeSumParameters_1 L} {f : PolynomialListBounds L} (h : ∀ τ k μ, E.frame_vanishing_and_independence v τ k μ ≤ E.exists_multiple_of_eigenvalue_mem f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.frame_vanishing_and_independence (restrict_galois_prime_data E v A) τ k μ ≤ E.exists_multiple_of_eigenvalue_mem (restrict_polynomial_bounds E f A) τ k μ := by
  by_cases hμ : ∃ eventually_eq_of_equal_invariants < E.preserves_product_and_polynomial, μ ∈ E.real_slice eventually_eq_of_equal_invariants
  · obtain ⟨eventually_eq_of_equal_invariants, hj0, h0⟩ := hμ
    have wed_100 := h τ k μ
    rw [frame_evaluation_eq E _ hj0 h0, root_indicator_eq_ite E _ hj0 h0] at wed_100
    rw [frame_evaluation_eq E _ hj0 h0, root_indicator_eq_ite E _ hj0 h0]
    simp only [restrict_galois_prime_data]
    by_cases hA : E.galois_index_step (τ, eventually_eq_of_equal_invariants) ∈ A
    · have hc : restrict_polynomial_bounds E f A τ eventually_eq_of_equal_invariants = f τ eventually_eq_of_equal_invariants := by
        simp only [restrict_polynomial_bounds]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact wed_100
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [frame_zero_outside_slices E _ hμ]
    exact zero_le

theorem series_condition_restrict {m : ℕ} {v : PrimeSumParameters_1 L} (h : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (restrict_galois_prime_data E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.preserves_product_and_polynomial).filter (fun j => E.galois_index_step (τ, j) ∈ A), E.real_slice j with hS
  have h_loc_22687 : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => measurable_set_real_slice_1 E j
  have h_loc_2313 : ∀ {eventually_eq_of_equal_invariants : ℕ} {μ : ℝ}, eventually_eq_of_equal_invariants < E.preserves_product_and_polynomial → μ ∈ E.real_slice eventually_eq_of_equal_invariants → (μ ∈ S ↔ E.galois_index_step (τ, eventually_eq_of_equal_invariants) ∈ A) := by
    intro eventually_eq_of_equal_invariants μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, h_loc_6509⟩
      have h_inj_43 := (Finset.mem_filter.1 hj).2
      by_cases h_loc_15441 : j = eventually_eq_of_equal_invariants
      · exact h_loc_15441 ▸ h_inj_43
      · exact (false_of_mem_distinct_real_slices E h_loc_15441 h_loc_6509 h0).elim
    · intro hA
      exact ⟨eventually_eq_of_equal_invariants, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.frame_vanishing_and_independence (restrict_galois_prime_data E v A) τ k = S.indicator (E.frame_vanishing_and_independence v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ eventually_eq_of_equal_invariants < E.preserves_product_and_polynomial, μ ∈ E.real_slice eventually_eq_of_equal_invariants
    · obtain ⟨eventually_eq_of_equal_invariants, hj0, h0⟩ := hμ
      rw [frame_evaluation_eq E _ hj0 h0]
      simp only [restrict_galois_prime_data]
      by_cases hA : E.galois_index_step (τ, eventually_eq_of_equal_invariants) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((h_loc_2313 hj0 h0).2 hA), frame_evaluation_eq E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((h_loc_2313 hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [frame_zero_outside_slices E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', frame_zero_outside_slices E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.frame_vanishing_and_independence (restrict_galois_prime_data E v A) τ k μ ≤ E.frame_vanishing_and_independence v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator h_loc_22687
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [mem_real_slice_iff_1 E hμ, mem_real_slice_iff_1 E hμ']
    by_cases h_loc_8925 : μ ∈ S
    · rw [Set.indicator_of_mem h_loc_8925, Set.indicator_of_mem (hiff.1 h_loc_8925)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem h_loc_8925, Set.indicator_of_notMem (fun h' => h_loc_8925 (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases h_loc_8925 : μ ∈ S
    · rw [Set.indicator_of_mem h_loc_8925, h0]
    · rw [Set.indicator_of_notMem h_loc_8925]

theorem weight_bound_of_pointwise_le {m : ℕ} {f : PolynomialListBounds L} (h : ∀ τ j, f τ j ≤ m) : galois_weight_type.power_series_evaluation_condition E.g m (E.exists_multiple_of_eigenvalue_mem f) := by
  intro τ
  have hle : ∀ k μ, E.exists_multiple_of_eigenvalue_mem f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ eventually_eq_of_equal_invariants < E.preserves_product_and_polynomial, μ ∈ E.real_slice eventually_eq_of_equal_invariants
    · obtain ⟨eventually_eq_of_equal_invariants, hj0, h0⟩ := hμ
      rw [root_indicator_eq_ite E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [eigenvalue_term_eq_zero_off_slice E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.preserves_product_and_polynomial, if k < f τ j then (E.real_slice j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (measurable_set_real_slice_1 E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.eli_100 j
    · rw [Set.indicator_of_mem ((mem_real_slice_iff_1 E hμ).2 hij),
        Set.indicator_of_mem ((mem_real_slice_iff_1 E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((mem_real_slice_iff_1 E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((mem_real_slice_iff_1 E hμ').1 h'))]
  · intro k μ hμ
    refine eigenvalue_term_eq_zero_off_slice E _ fun j hj hmem => ?_
    simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (iterate_parameter_lt_bound E ht hj) hμt

open Classical in
theorem projective_chain_of_finite_support {m : ℕ} {f : PolynomialListBounds L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.preserves_product_and_polynomial ≤ j → f τ j = 0) :
    E.ProjectiveKobayashiChain m (E.lie_word_functional_of_graph_condition f) f := by
  suffices H : ∀ (n : ℕ) (f : PolynomialListBounds L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.preserves_product_and_polynomial ≤ j → f τ j = 0) →
      E.lie_word_functional_of_graph_condition f = n → E.ProjectiveKobayashiChain m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.preserves_product_and_polynomial
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.preserves_product_and_polynomial ∧ 0 < f τ j := by
      by_contra eva_108
      push_neg at eva_108
      have : E.lie_word_functional_of_graph_condition f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (eva_108 τ j (Finset.mem_range.1 hj))
      omega
    have h_loc_19101 := sum_update_add_old_1 E f τ hj (f τ j - 1)
    set f' : PolynomialListBounds L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have h_le_3987 : E.lie_word_functional_of_graph_condition f' = n := by omega
    obtain ⟨F', hF', h_arg_3826⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) h_le_3987
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases combine_arithmetic_bounds : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), combine_arithmetic_bounds, h_arg_3826]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases combine_arithmetic_bounds : i = n + 1
      · rw [if_pos combine_arithmetic_bounds]
        exact hm τ' j'
      · rw [if_neg combine_arithmetic_bounds]
        exact hF'.2.2 i (by omega) τ' j'

theorem complexity_eq_conjugate_index (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V) = E.conjugate_index_1 f V := by
  unfold BlowupSequenceOpenCover.lie_word_functional_of_graph_condition BlowupSequenceOpenCover.conjugate_index_1 transform_polynomial_list restrict_polynomial_bounds
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.galois_index_step (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem restrict_polynomial_bounds_compatible (f f' : PolynomialListBounds L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.compatible_polynomial_bounds (restrict_polynomial_bounds E f A) (transform_polynomial_list E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [transform_polynomial_list, restrict_polynomial_bounds] at hfx hfy
  have hA : E.galois_index_step (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.galois_index_step (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem lifting_degree_decomposition {m : ℕ} {f : PolynomialListBounds L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.lie_word_functional_of_graph_condition f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h1 : E.lie_word_functional_of_graph_condition f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.preserves_product_and_polynomial * m) := by
    unfold BlowupSequenceOpenCover.lie_word_functional_of_graph_condition
    calc ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, f τ j ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.preserves_product_and_polynomial, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.lie_word_functional_of_graph_condition f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.preserves_product_and_polynomial : ℝ) * m) := by exact_mod_cast h1
  have hd := card_galois_le_quarter E
  have hK := index_le_half_scale E
  calc (E.lie_word_functional_of_graph_condition f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.preserves_product_and_polynomial : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg h_diff 3]

theorem configuration_card_le_sq : (E.configuration_weight_sum.card : ℝ) ≤ E.Z ^ 2 := by
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h1 : E.configuration_weight_sum.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.preserves_product_and_polynomial := by
    classical
    unfold BlowupSequenceOpenCover.configuration_weight_sum
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.configuration_weight_sum.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial := by exact_mod_cast h1
  have hd := card_galois_le_quarter E
  have hK := index_le_half_scale E
  calc (E.configuration_weight_sum.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem relative_differential_point_data_of_bounds {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.RelativeDifferentialPointData m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have h_mem_539 := upsilon_le_one_add_twice E
  have int_109 := E.number_field_measure_eq
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have iterate_two_pow_le_ack := mul_le_mul_of_nonneg_left a2 (pow_nonneg h_diff 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold BlowupSequenceOpenCover.Υ BlowupSequenceOpenCover.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem specialization_affine_invariant {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : characteristic_locus → mem_of_coordinate_extension E.w.D E.top)
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) : E.exists_residue_specialization r (E.exists_uniform_affine_relation_bound_1 r X H) = E.exists_residue_specialization r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (le_ceil_fifth_power E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [residue_specialization_apply_1 E r (E.exists_uniform_affine_relation_bound_1 r X H)]
  simp only [BlowupSequenceOpenCover.exists_uniform_affine_relation_bound_1]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem residue_observable_decomposition {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : characteristic_locus → mem_of_coordinate_extension E.w.D E.top)
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : siegel_uniformization_1 (fun o => (X o, H o))) : siegel_uniformization_1 (E.exists_uniform_affine_relation_bound_1 r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := residue_reindex_of_coordinate_agreement E hr
  have double_le_scaled_pow := residue_specialization_uniformization E hr X H h
  obtain ⟨hu, -⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 (E.exists_residue_specialization r X) H double_le_scaled_pow
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.slice_count r →
      siegel_uniformization_1 (fun o (j : E.w.D) => ((((E.exists_residue_specialization r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10

end

