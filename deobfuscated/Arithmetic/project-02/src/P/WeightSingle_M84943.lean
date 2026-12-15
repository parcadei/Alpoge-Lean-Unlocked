import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace ExtensionFinsupp

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem weight_single_1 (Q : Place_1 k F) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single Q 1 : CartierDivisor k F) = 1 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

private theorem sub_single_le (E : CartierDivisor k F) (Q : Place_1 k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem divisor_sub_single_apply (E : CartierDivisor k F) (Q : Place_1 k F) :
    (E - Finsupp.single Q 1 : CartierDivisor k F) Q = E Q - 1 := by
  simp

private theorem sub_single_apply_of_ne (E : CartierDivisor k F) {P Q : Place_1 k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : CartierDivisor k F) P = E P := by
  simp [Ne.symm h]

variable [IsCurveFunctionField k F]

private theorem divisor_section_space_decrement (hN : riemann_roch_dim_drop_of_degree_ge_twice_genus) (hI : intermediate_field_polynomial_property) (E : CartierDivisor k F) (Q : Place_1 k F)
    (h : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels) : ∃ f ∈ galois_double_theta_translate k E, f ∉ galois_double_theta_translate k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have h_loc_5482 : galois_double_theta_translate k E = galois_double_theta_translate k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (theta_translate_mono hI (sub_single_le E Q))
  have := hN k F E Q h
  rw [← h_loc_5482] at this
  omega

private theorem exists_section_of_exact_order (hI : intermediate_field_polynomial_property) {E : CartierDivisor k F} {Q : Place_1 k F} {f : F}
    (hf : f ∈ galois_double_theta_translate k E) (hn : f ∉ galois_double_theta_translate k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra eva_108
    apply hP
    rw [sub_single_apply_of_ne E eva_108]
    exact hf P
  subst hPQ
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨eq_zero_of_rat_mul_integral, ?_⟩
  have h1 := (P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : CartierDivisor k F) P) ≤ P.valuation_pow_degree_le_of_total_degree_le f) := fun h => hP (Or.inr h)
  rw [divisor_sub_single_apply] at h2
  omega

private theorem exists_bounded_separating_integer (hN : riemann_roch_dim_drop_of_degree_ge_twice_genus) (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (E : CartierDivisor k F)
    (hE : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + 1 ≤ E.finrank_adjoin_le_card_of_galois_labels) {Q₁ Q₂ : Place_1 k F} (eva_108 : Q₁ ≠ Q₂) :
    ∃ q ∈ galois_double_theta_translate k E, ∃ q' ∈ galois_double_theta_translate k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.valuation_pow_degree_le_of_total_degree_le (q / q') ∧ Q₂.valuation_pow_degree_le_of_total_degree_le (q / q') ≤ -1 := by
  have hd : ∀ Q : Place_1 k F, 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ (E - Finsupp.single Q 1).finrank_adjoin_le_card_of_galois_labels := by
    intro Q
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, weight_single_1]
    omega
  obtain ⟨q, hq, module_condition_of_extension⟩ := divisor_section_space_decrement hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := divisor_section_space_decrement hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨tan_101, rat_norm_inv_two_le_one⟩ := exists_section_of_exact_order hI hq module_condition_of_extension
  obtain ⟨h_ne_zero_449, h_ne_zero_835⟩ := exists_section_of_exact_order hI hq' hqn'
  rw [sub_single_apply_of_ne E (Ne.symm eva_108)] at rat_norm_inv_two_le_one
  rw [sub_single_apply_of_ne E eva_108] at h_ne_zero_835
  have tangent_size_one_of_height_axioms := (Q₁.filtration_iff_le_valuation tan_101).mp (((hI k F _ q).mp hq) Q₁)
  have h_loc_20234 := (Q₂.filtration_iff_le_valuation h_ne_zero_449).mp (((hI k F _ q').mp hq') Q₂)
  rw [divisor_sub_single_apply] at tangent_size_one_of_height_axioms h_loc_20234
  refine ⟨q, theta_translate_mono hI (sub_single_le E Q₁) hq, q', theta_translate_mono hI (sub_single_le E Q₂) hq',
    tan_101, h_ne_zero_449, ?_, ?_⟩
  · rw [Q₁.ord_div hM tan_101 h_ne_zero_449]
    omega
  · rw [Q₂.ord_div hM tan_101 h_ne_zero_449]
    omega

private theorem infinite_curve_places (h_loc_22298 : intermediate_field_polynomial_condition_13) (int_109 : finite_place_support) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) : Infinite (Place_1 k F) := by
  obtain ⟨x, hx, -⟩ := (IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (F := F)
  have house_zero_2 : ∀ c : k, ∃ P : Place_1 k F, P.finrank_le_sum_local_contributions 1 (x - algebraMap k F c) := by
    intro c
    have eva_108 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero eva_108
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, exists_weighted_homogeneous_monic_relation⟩ := h_loc_22298 k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (hol_100 k (x - algebraMap k F c)⁻¹).divisor_degree_1 := by
      rw [exists_weighted_homogeneous_monic_relation]
      exact_mod_cast hpos
    by_contra szp_100
    push Not at szp_100
    have hz : (hol_100 k (x - algebraMap k F c)⁻¹).divisor_degree_1 = 0 := by
      unfold CartierDivisor.divisor_degree_1 Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := szp_100 P
      rw [holomorphic_order_eq_valuation_exponent int_109 hy0 P, P.valuation_exponent_inv_3 hM eva_108]
      rw [P.filtration_iff_le_valuation eva_108, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using house_zero_2
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').local_bound_sub hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').constant_eq_zero_of_vanishing hC h3)).symm

end ExtensionFinsupp

open ExtensionFinsupp in
theorem intermediate_field_finsupp_condition : valuation_specialization_condition_2 := by
  intro _ h_loc_18421 _ hN hSub hSR h_loc_7541 hH h_loc_22298 hI int_109 hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + 1 ≤ (n • Φ.K + 0).finrank_adjoin_le_card_of_galois_labels := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, h_loc_18421 k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (Place_1 k F) := infinite_curve_places h_loc_22298 int_109 hM hA hC
  have hsep : ∀ Q₁ Q₂ : Place_1 k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.valuation_pow_degree_le_of_total_degree_le f ∧ Q₂.valuation_pow_degree_le_of_total_degree_le f ≤ -1 := by
    intro Q₁ Q₂ eva_108
    obtain ⟨q, hq, q', hq', tan_101, h_ne_zero_449, h1, h2⟩ := exists_bounded_separating_integer hN hI hM _ exists_weighted_homogeneous_monic_relation eva_108
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', h_ne_zero_449, rfl⟩,
      div_ne_zero tan_101 h_ne_zero_449, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Place_1 k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (Place_1 k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, h_le_4646, eq_zero_of_rat_mul_integral, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at h_le_4646
    obtain ⟨c, rfl⟩ := h_le_4646
    have hc : c ≠ 0 := by
      rintro rfl
      exact eq_zero_of_rat_mul_integral (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨extension_size_le, hfin⟩ := hSub k F L hbot
  have := extension_size_le
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.rank_preserving_evaluation_bound L)
  have h_loc_21966 : Q ∈ T := (hT Q).1 rfl
  have h_loc_2301 : Q.exists_integral_tuple_nonvanishing L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, h_le_3885, eva_108⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have pol_110 : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h_loc_21966, h⟩
    rw [pol_110, Finset.sum_singleton, h_loc_2301] at hsum
    omega
  obtain ⟨f, h_le_4646, eq_zero_of_rat_mul_integral, h1, h2⟩ := hsep Q Q₂ eva_108.symm
  have h_loc_6604 : (⟨f, h_le_4646⟩ : L) ≠ 0 := fun h => eq_zero_of_rat_mul_integral (congrArg Subtype.val h)
  have r1 := h_loc_7541 k L F Q ⟨f, h_le_4646⟩ h_loc_6604
  have r2 := h_loc_7541 k L F Q₂ ⟨f, h_le_4646⟩ h_loc_6604
  rw [(hT Q₂).2 h_le_3885] at r2
  have is_unit_of_matrix_base_change : algebraMap L F ⟨f, h_le_4646⟩ = f := rfl
  rw [is_unit_of_matrix_base_change] at r1 r2
  rw [h_loc_2301] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.exists_integral_tuple_nonvanishing L : ℤ) := Int.natCast_nonneg _
  nlinarith

end w_arith.IntermediateFieldIndependence_2
