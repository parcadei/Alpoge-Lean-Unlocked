import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.PlaceValZero_M94220

namespace w_arith.IntermediateFieldIndependence_2.Height

open scoped Classical

namespace FinsuppSubmodule_2

variable {L : Type} [Field L] (S : FiniteFieldFamily L)

noncomputable def indexed_cartier_divisor (i : S.ι) : CartierDivisor L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.component_divisor i

theorem generator_cube_order (hC : Bou_101) (hM : GaussSumFactorizationData) (i : S.ι) (P : Place_1 L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = indexed_cartier_divisor S i P := by
  obtain ⟨h0, h_loc_11950⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 h0, h_loc_11950]
  simp [indexed_cartier_divisor]
  ring

theorem component_divisor_reduced (hM : GaussSumFactorizationData) (i : S.ι) : ∀ P ∈ (S.component_divisor i).support, S.component_divisor i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem marked_point_mem_support (hM : GaussSumFactorizationData) {δ : S.monodromy_comparison_condition} (hδ : δ ∈ S.filtration_data_of_injective_cast) : δ.2 ∈ (S.component_divisor δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem mem_weighted_subspace (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ galois_double_theta_translate L (indexed_cartier_divisor S i))
    (hnd : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.adj_100 δ).2.val (y (S.adj_100 δ).1 * S.gen (S.adj_100 δ) ^ (3 : ℤ))) : y ∈ S.FilteredRationalSection 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, indexed_cartier_divisor] using hy i, hnd⟩

theorem theta_translate_interpolation (hC : Bou_101) (hM : GaussSumFactorizationData) (i : S.ι) (hi : 0 < S.d i) (B : CartierDivisor L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (h_le_2249 : B.finrank_adjoin_le_card_of_galois_labels ≤ (S.component_divisor i).finrank_adjoin_le_card_of_galois_labels + 1) (c : Place_1 L (S.K i) → L) :
    ∃ f ∈ galois_double_theta_translate L (indexed_cartier_divisor S i), ∀ P ∈ B.support, P.finrank_le_sum_local_contributions 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  local_order_prescription hC (indexed_cartier_divisor S i) B hB (by
    have hK := hC.algebraic_extension_condition_2 L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).finrank_adjoin_le_card_of_galois_labels + (S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := CartierDivisor.support_partial_degree_add _ _
    rw [indexed_cartier_divisor, CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => generator_cube_order S hC hM i P) c

theorem exists_filtered_section_of_degree_zero (hC : Bou_101) (hM : GaussSumFactorizationData) (hS : S.valuative_submodule_condition) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.FilteredRationalSection 3 0, (∀ i (P : Place_1 L (S.K i)), P.finrank_le_sum_local_contributions 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.adj_100 δ).2.val (y (S.adj_100 δ).1 * S.gen (S.adj_100 δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : Place_1 L (S.K j), P.valuation_pow_degree_le_of_total_degree_le (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, ind_103⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := exists_exact_ideal_order hC (indexed_cartier_divisor S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).finrank_adjoin_le_card_of_galois_labels + (S.component_divisor j).finrank_adjoin_le_card_of_galois_labels := CartierDivisor.support_partial_degree_add _ _
    rw [indexed_cartier_divisor, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have wed_100 : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ galois_double_theta_translate L (indexed_cartier_divisor S i) ∧ ∀ P ∈ (S.component_divisor i).support,
      P.finrank_le_sum_local_contributions 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.adj_100 ⟨i, P⟩).2.val (z (S.adj_100 ⟨i, P⟩).1 * S.gen (S.adj_100 ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := theta_translate_interpolation S hC hM i hi (S.component_divisor i) (component_divisor_reduced S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using wed_100
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have h_mem_1631 : ∀ i, y i ∈ galois_double_theta_translate L (indexed_cartier_divisor S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have h_loc_23498 : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.adj_100 δ).2.val (y (S.adj_100 δ).1 * S.gen (S.adj_100 δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have h_loc_8599 : ¬ 0 < S.d (S.adj_100 δ).1 := fun h => by have := (ind_103 δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (marked_point_mem_support S hM hδ)).2
      simp only [y, hi, h_loc_8599, ↓reduceIte]
      rw [this]
      norm_num
    · have h_lt_573 : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have h_loc_8599 : 0 < S.d (S.adj_100 δ).1 := (ind_103 δ hδ).mp h_lt_573
      have := ((hf _ h_loc_8599).2 _ (marked_point_mem_support S hM (S.adjoint_mem_iff.mpr hδ))).2
      simp only [y, hi, h_loc_8599, ↓reduceIte]
      rw [this, S.pointwise_refl_eq_1]
      norm_num
  refine ⟨y, mem_weighted_subspace S y h_mem_1631 hnd, fun i P => local_order_mul_nonneg hC (h_mem_1631 i) (generator_cube_order S hC hM i P).2, hnd,
    h_loc_23498 ▸ hs0, fun P => ?_⟩
  rw [h_loc_23498, hC.intermediate_field_polynomial_condition_holds_6 L (S.K j) P _ _ hs0 (generator_cube_order S hC hM j P).1, hsP, (generator_cube_order S hC hM j P).2]
  ring

end FinsuppSubmodule_2

open FinsuppSubmodule_2 in
theorem finitely_supported_submodule_property : valued_submodule_condition_1 := by
  intro hC hM L _ S hS β
  obtain ⟨hd, ind_103⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases analytic_polynomial_condition_of_special_linear : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := exists_filtered_section_of_degree_zero S hC hM ⟨hd, ind_103⟩ β.1 analytic_polynomial_condition_of_special_linear
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.filtration_data_of_injective_cast
  · have hj : S.d (S.adj_100 β).1 = 0 := by
      have h2 := ind_103 β hn
      have := (hd (S.adj_100 β).1).1
      by_contra h
      exact analytic_polynomial_condition_of_special_linear (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := exists_filtered_section_of_degree_zero S hC hM ⟨hd, ind_103⟩ _ hj
    have eva_108 : (S.adj_100 β).2.val (y (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.adj_100 β).2
      have h0 : y (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (generator_cube_order S hC hM _ (S.adj_100 β).2).1
      exact ((S.adj_100 β).2.value_ne_zero_iff_order_eq_zero hC h0 (Or.inr hp.ge)).mpr hp
    have com_102 : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using eva_108
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => com_102 (by rw [h]; exact place_val_zero hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.value_ne_zero_iff_order_eq_zero hC h0 (hreg β.1 β.2)).mp com_102⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm analytic_polynomial_condition_of_special_linear)
  have h_ne_zero_1056 : S.component_divisor β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : CartierDivisor L (S.K β.1) := S.component_divisor β.1 + Finsupp.single β.2 1 with h_arg_4920
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases h_le_4358 : P = β.2
    · subst h_le_4358
      simp [h_arg_4920, h_ne_zero_1056]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [h_arg_4920, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm h_le_4358, ↓reduceIte,
        add_zero] at hP ⊢
      exact component_divisor_reduced S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := theta_translate_interpolation S hC hM β.1 hi _ hB
    (by rw [h_arg_4920, CartierDivisor.support_partial_degree_add, weight_single_1]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.component_divisor β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases h_le_4358 : P = β.2
    · subst h_le_4358; simp [h_arg_4920, h_ne_zero_1056]
    · rw [Finsupp.mem_support_iff]
      simpa [h_arg_4920, Finsupp.single_apply, Ne.symm h_le_4358] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have house_zero_2 : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [component_divisor_reduced S hM _ P (marked_point_mem_support S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact place_val_zero hC _
  have h_mem_1631 : ∀ i, y i ∈ galois_double_theta_translate L (indexed_cartier_divisor S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := mem_weighted_subspace S y h_mem_1631 fun δ hδ => by
    rw [house_zero_2 δ hδ, house_zero_2 _ (S.adjoint_mem_iff.mpr hδ), mul_zero]
  have h_loc_19268 : β.2 ∈ B.support := by simp [h_arg_4920, h_ne_zero_1056]
  obtain ⟨hreg, com_102⟩ := hfv β.2 h_loc_19268
  simp only [↓reduceIte] at com_102
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, place_val_zero hC] at com_102; exact zero_ne_one com_102
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.value_ne_zero_iff_order_eq_zero hC h0 hreg).mp (by rw [com_102]; exact one_ne_zero)

end w_arith.IntermediateFieldIndependence_2.Height
