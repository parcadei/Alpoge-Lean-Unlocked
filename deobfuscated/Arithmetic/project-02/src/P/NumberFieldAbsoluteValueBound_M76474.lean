import P.ModelLiftingPrinciples_M96061
import P.GaloisEmbeddingEstimate_M82684
import P.LogHeightLeSumLocalBounds_M72479
import P.LogSupDiscrepancyBound_M16935

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module w_arith.dyadic_derivation_condition.FinitePlaces_1

namespace w_arith.dyadic_derivation_condition.FinitePlaces_1

def valuation_operator_weight {K L : Type} {n M c s : ℕ} : ValuationOperatorBounds K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end w_arith.dyadic_derivation_condition.FinitePlaces_1

namespace w_arith.dyadic_derivation_condition

theorem number_field_absolute_value_bound_47 : coordinate_comparison_condition := by
  intro compactness number_field_valuation_6 integer_condition_4 valuation_matrix_condition_8 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ hlo_133 hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (The_100 Δ P) (theta_value_support Δ P ι m f) (bounded_coordinate_set Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := exists_nonzero_homogeneous_auxiliary Δ P ι m f valuation_matrix_condition_8 hlo_133 hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_mem_1062, -⟩ := valuation_matrix_condition_8 k K Y Δ p m τ f P ι h τ₀ f₀ hlo_133 hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (theta_value_entry_nonvanishing Δ P)).biUnion fun c => (valuation_comparison_of_linear_forms Δ P c).toFinset) with h_arg_1752
  have hU : ∀ u ∈ U, P.der_117 u ≠ 0 := by
    intro u hu
    rw [h_arg_1752, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact h_mem_1062
    · exact jacobian_ne_zero_of_comparison_some Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have h_mem_1970 : ∀ c ∈ s, ∀ u, theta_value_entry_nonvanishing Δ P c → valuation_comparison_of_linear_forms Δ P c = some u → u ∈ U := fun c hc u wed_100 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, wed_100⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ bounded_coordinate_set Δ P c, O.valuation b < 1) → theta_value_entry_nonvanishing Δ P c := by
    intro O c hB
    by_contra wed_100
    have := hB 1 (by simp [bounded_coordinate_set, wed_100])
    simp at this
  set e := U.equivFin
  set eva_110 : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with h_arg_8130
  have h_ne_zero_489 : ∀ β, P.der_117 (eva_110 β) ≠ 0 := fun β => hU _ (e.symm β).2
  have h_ne_zero_433 : ∀ β i, eva_110 β i ≠ 0 := by
    intro β i h0
    apply h_ne_zero_489 β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.der_117 (eva_110 β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have wed_100 := hvalid O c hB
    cases hfr : valuation_comparison_of_linear_forms Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := integer_of_comparison_none Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [bounded_coordinate_set, wed_100, theta_constraint_entries])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, h_mem_1970 c hc u wed_100 hfr⟩, ?_⟩
      simp only [h_arg_8130, Equiv.symm_apply_apply]
      exact valuation_bound_of_coordinates Δ P ι m f wed_100 hfr hA hB i
  have hg : ∀ β, (ι (P.der_117 (eva_110 β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (h_ne_zero_489 β))
  choose tra_130 mul_pair_matrix_eq_mul_single finite_size_condition_1 hNB hCB using fun i => integer_condition_4 K (Fin U.card)
    (fun β => (ι (P.der_117 (eva_110 β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose h_arg_2098 h_arg_7887 using Δ.proper
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := by
    intro h0
    apply hlo_133.2.1.1
    simp [exists_joint_modular_model, h0]
  set h_loc_2098 : ℕ := ∏ i, mul_pair_matrix_eq_mul_single i with h_le_1618
  have h_lt_452 : 0 < h_loc_2098 := Finset.prod_pos fun i _ => hNB i
  set val_166 : ℝ := 1 + ∑ i, (finite_size_condition_1 i : ℝ) with h_loc_5678
  have h_loc_11196 : ∀ i, (finite_size_condition_1 i : ℝ) ≤ val_166 := fun i => by
    have := Finset.single_le_sum (f := fun i => (finite_size_condition_1 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have h_le_3350 : 1 ≤ val_166 := by
    have : 0 ≤ ∑ i, (finite_size_condition_1 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have h_le_2314 : 0 < val_166 := by linarith
  set L : ℕ := ∏ c ∈ s, valuation_operator_weight c with hL
  have h_lt_153 : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [valuation_operator_weight]
  set K1 : ℝ := m + Real.log val_166 / Real.log 2 with hK1
  have h_le_269 : 0 ≤ K1 := by
    have := Real.log_nonneg h_le_3350
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion tra_130 ∪ s.biUnion (fun c => theta_value_support Δ P ι m f c ∪ bounded_coordinate_set Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun symmetric_lift_of_box : Fin Δ.count × Fin Δ.size => row_position_coefficient Δ symmetric_lift_of_box.1 symmetric_lift_of_box.2) ∪
    Finset.univ.image (fun j => (row_position_coefficient Δ j (h_arg_2098 j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.der_117 (eva_110 β)), (ι (P.der_117 (eva_110 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (eva_110 β i)) ∪ Finset.univ.image (fun i => (ι (eva_110 β i))⁻¹)) with h_loc_7129
  refine ⟨U.card, eva_110, G, Real.log val_166 + K1 * Real.log L + Real.log h_loc_2098, h_ne_zero_489, ?_⟩
  intro F _ _ _ z hG hk
  have h_mem_708 : ∀ i, ∀ a ∈ tra_130 i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have image_mem_of_dual_frames : ∀ c ∈ s, ∀ a ∈ theta_value_support Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have mul_pair_indexed_matrix_apply : ∀ c ∈ s, ∀ a ∈ bounded_coordinate_set Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have homogeneous_relation_matrix : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have h_loc_10280 : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have analytic_condition_on_extension : ∀ j l, row_position_coefficient Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun symmetric_lift_of_box : Fin Δ.count × Fin Δ.size => row_position_coefficient Δ symmetric_lift_of_box.1 symmetric_lift_of_box.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (row_position_coefficient Δ j (h_arg_2098 j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (row_position_coefficient Δ j (h_arg_2098 j))⁻¹) (Finset.mem_univ j))))))
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have generator_lattice_pairs : ∀ β, ∀ a ∈ ({ι (P.der_117 (eva_110 β)), (ι (P.der_117 (eva_110 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (eva_110 β i)) ∪ Finset.univ.image (fun i => (ι (eva_110 β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have h_mem_952 : ∀ β, ι (P.der_117 (eva_110 β)) ∈ z.A := fun β => generator_lattice_pairs β _ (by simp)
  have h_mem_1933 : ∀ β, (ι (P.der_117 (eva_110 β)))⁻¹ ∈ z.A := fun β => generator_lattice_pairs β _ (by simp)
  have mu : ∀ β i, ι (eva_110 β i) ∈ z.A := fun β i => generator_lattice_pairs β _ (by simp)
  have mu' : ∀ β i, (ι (eva_110 β i))⁻¹ ∈ z.A := fun β i => generator_lattice_pairs β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.der_117 (eva_110 β))) with h_loc_2352
  set weight_sequence_coordinate : Fin U.card → Fin P.n → F := fun β i => z.val (ι (eva_110 β i)) with h_arg_10219
  set integer_constraint_entry : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with h_arg_11243
  have h_loc_4412 : ∀ β, J β ≠ 0 := fun β => specialization_bound_of_alg_size z (h_mem_952 β) (h_mem_1933 β) ((map_ne_zero ι).2 (h_ne_zero_489 β))
  have hUne : ∀ β i, weight_sequence_coordinate β i ≠ 0 := fun β i => specialization_bound_of_alg_size z (mu β i) (mu' β i) ((map_ne_zero ι).2 (h_ne_zero_433 β i))
  have h_ne_zero_139 : z.val (f 0) ≠ 0 := specialization_bound_of_alg_size z (matrix_coordinate_polynomial_of_nondegenerate 0) mf' eq_zero_of_rat_mul_integral
  have h_loc_21860 : ∀ i, integer_constraint_entry i ≠ 0 := fun i => specialization_bound_of_alg_size z (homogeneous_relation_matrix i) (h_loc_10280 i) (Y.x_ne i)
  have h_loc_15349 : ∀ j l, aeval integer_constraint_entry (Δ.eqn j l) = z.val (row_position_coefficient Δ j l) := fun j l =>
    ((valuation_aeval z hk Y.x homogeneous_relation_matrix (Δ.eqn j l)).2).symm
  have h_ne_zero_894 : ∀ j, ∃ l, aeval integer_constraint_entry (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨h_arg_2098 j, by rw [h_loc_15349]; exact specialization_bound_of_alg_size z (analytic_condition_on_extension j (h_arg_2098 j)) (mE' j) (h_arg_7887 j)⟩
  have h_loc_15625 : ∀ β, z.val ((ι (P.der_117 (eva_110 β))) ^ m) = J β ^ m := fun β => valuation_bound_of_curve_expansion z (h_mem_952 β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_arg_6613 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose local_valuation_ring h_loc_11557 using fun w : FinitePlace F => number_field_valuation_6 K F z w.1 (hna w)
  choose bounded_weighted_family_estimate h_arg_10908 h_arg_10440 h_arg_5864 using fun w => hs (local_valuation_ring w)
  have h_loc_4947 : ∀ w, theta_value_entry_nonvanishing Δ P (bounded_weighted_family_estimate w) := fun w => hvalid _ _ (h_arg_5864 w)
  set joint_relation_ideal : FinitePlace F → Fin U.card := fun w => if hfr : (valuation_comparison_of_linear_forms Δ P (bounded_weighted_family_estimate w)).isSome then
    e ⟨(valuation_comparison_of_linear_forms Δ P (bounded_weighted_family_estimate w)).get hfr, h_mem_1970 _ (h_arg_10908 w) _ (h_loc_4947 w) (Option.some_get hfr).symm⟩ else h_arg_6613 w with h_arg_12115
  have h_le_1960 : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := one_lt_abs_norm_height_one w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have h_loc_17642 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (h_le_1960 w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (joint_relation_ideal w))) -
    if ∃ i, w (weight_sequence_coordinate (joint_relation_ideal w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_arg_14208
  set has_normalized_inverse_data : FinitePlace F → ℝ := fun w =>
    if Δ.finite_place_point_condition integer_constraint_entry w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_arg_3948
  set determinant_product_equations : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (h_loc_2098 : F)) with h_arg_10604
  have h_loc_21814 : (h_loc_2098 : F) ≠ 0 := by exact_mod_cast h_lt_452.ne'
  have h_le_5601 : ∀ w : FinitePlace F, 0 < w (h_loc_2098 : F) := fun w => FinitePlace.pos_iff.2 h_loc_21814
  have h_le_6491 : ∀ w, 0 ≤ determinant_product_equations w := fun w => by
    have h1 : Real.log (w (h_loc_2098 : F)) ≤ 0 := Real.log_nonpos (h_le_5601 w).le (nat_cast_le_one_of_nonarchimedean_2 w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg h_le_269 (h_loc_17642 w)
      · exact le_rfl
    simp only [h_arg_10604]
    linarith
  have h_le_5717 : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (mul_pair_matrix_eq_mul_single i) * a (z.val (f i)) ≤ finite_size_condition_1 i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (h_mem_708 i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [h_loc_15625, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log val_166 := by
    intro v
    refine (log_sup_discrepancy_bound v.1 (fun i => z.val (f i)) h_ne_zero_139 one_pos h_le_2314 (v.pos_iff.2 (h_loc_4412 _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := h_le_5717 v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (mul_pair_matrix_eq_mul_single i) := by
      rw [show v.1 (mul_pair_matrix_eq_mul_single i : F) = v (mul_pair_matrix_eq_mul_single i : F) from rfl, infinite_place_apply_nat_cast]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (mul_pair_matrix_eq_mul_single i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ finite_size_condition_1 i * v.1 (J (aI v)) ^ m := h1
      _ ≤ val_166 * v.1 (J (aI v)) ^ m := by gcongr; exact h_loc_11196 i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * has_normalized_inverse_data w + determinant_product_equations w := by
    intro w
    have h_le_6794 : Real.log (w (J (joint_relation_ideal w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [h_arg_14208]
      split_ifs <;> linarith [h_loc_17642 w]
    have h_le_560 : 0 ≤ has_normalized_inverse_data w := by
      simp only [h_arg_3948]
      split_ifs
      exacts [h_loc_17642 w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (valuation_comparison_of_linear_forms Δ P (bounded_weighted_family_estimate w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, valuation_comparison_of_linear_forms Δ P (bounded_weighted_family_estimate w) = some u := Option.isSome_iff_exists.1 hfr
      have h_loc_13102 : (valuation_comparison_of_linear_forms Δ P (bounded_weighted_family_estimate w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have h_loc_14671 : eva_110 (joint_relation_ideal w) = u := by simp [h_arg_12115, hfr, h_arg_8130, h_loc_13102]
      have h_loc_2200 : ∀ a ∈ theta_value_support Δ P ι m f (bounded_weighted_family_estimate w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨image_mem_of_dual_frames _ (h_arg_10908 w) a ha, (h_loc_11557 w a (image_mem_of_dual_frames _ (h_arg_10908 w) a ha)).1.1 (h_arg_10440 w a ha)⟩
      have h_mem_1474 : ∀ b ∈ bounded_coordinate_set Δ P (bounded_weighted_family_estimate w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨mul_pair_indexed_matrix_apply _ (h_arg_10908 w) b hb, (h_loc_11557 w b (mul_pair_indexed_matrix_apply _ (h_arg_10908 w) b hb)).2.1 (h_arg_5864 w b hb)⟩
      have h_mem_2292 : ι (P.der_117 u) ∈ z.A := h_loc_14671 ▸ h_mem_952 (joint_relation_ideal w)
      have h_mem_886 : (ι (P.der_117 u))⁻¹ ∈ z.A := h_loc_14671 ▸ h_mem_1933 (joint_relation_ideal w)
      have key := galois_embedding_estimate Δ P ι m f z w (bounded_weighted_family_estimate w) u (h_loc_4947 w) hu hk h_loc_2200 h_mem_1474 matrix_coordinate_polynomial_of_nondegenerate h_ne_zero_139 h_mem_2292 h_mem_886 homogeneous_relation_matrix h_loc_10280 analytic_condition_on_extension
      have hT : T w = Real.log (w (z.val (ι (P.der_117 u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_arg_14208, h_loc_2352, h_arg_10219, h_loc_14671]
      rw [hT]
      linarith [h_le_6491 w]
    · have h_loc_12983 : valuation_comparison_of_linear_forms Δ P (bounded_weighted_family_estimate w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := integer_of_comparison_none Δ P h_loc_12983
      have h_loc_14671 : joint_relation_ideal w = h_arg_6613 w := by simp [h_arg_12115, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ bounded_coordinate_set Δ P (bounded_weighted_family_estimate w) := by
        have wed_100 := h_loc_4947 w
        rw [hn] at wed_100 ⊢
        simp [bounded_coordinate_set, theta_constraint_entries, wed_100]
      have hnA := mul_pair_indexed_matrix_apply _ (h_arg_10908 w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (h_loc_11557 w _ hnA).2.1 (h_arg_5864 w _ hnB)
      have com_102 : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [com_102] at hn1
      have coefficient_norm_4 : w (L : F) < 1 := by
        have hmem : bounded_weighted_family_estimate w ∈ s := h_arg_10908 w
        have h2 : valuation_operator_weight (bounded_weighted_family_estimate w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (bounded_weighted_family_estimate w), valuation_operator_weight c : ℕ) : F) ≤ 1 := nat_cast_le_one_of_nonarchimedean_2 w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (bounded_weighted_family_estimate w), valuation_operator_weight c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have noe_100 : ∀ i, w (h_loc_2098 : F) * w (z.val (f i)) ≤ val_166 * w (J (h_arg_6613 w)) ^ m := by
        intro i
        have h1 := h_le_5717 w.1 (h_arg_6613 w) (hbmax w) i
        have h2 : w (h_loc_2098 : F) ≤ w (mul_pair_matrix_eq_mul_single i : F) := by
          rw [h_le_1618, ← Finset.mul_prod_erase Finset.univ mul_pair_matrix_eq_mul_single (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := nat_cast_le_one_of_nonarchimedean_2 w (∏ j ∈ Finset.univ.erase i, mul_pair_matrix_eq_mul_single j)
          have h5 : 0 ≤ w (mul_pair_matrix_eq_mul_single i : F) := apply_nonneg w _
          calc w (mul_pair_matrix_eq_mul_single i : F) * w ((∏ j ∈ Finset.univ.erase i, mul_pair_matrix_eq_mul_single j : ℕ) : F) ≤ w (mul_pair_matrix_eq_mul_single i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (mul_pair_matrix_eq_mul_single i : F) := mul_one _
        have abv_100 : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (h_arg_6613 w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (h_loc_2098 : F) * w (z.val (f i)) ≤ w (mul_pair_matrix_eq_mul_single i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 abv_100
          _ ≤ finite_size_condition_1 i * w (J (h_arg_6613 w)) ^ m := h1
          _ ≤ val_166 * w (J (h_arg_6613 w)) ^ m := mul_le_mul_of_nonneg_right (h_loc_11196 i) h7
      have key := log_sup_discrepancy_bound w.1 (fun i => z.val (f i)) h_ne_zero_139 (h_le_5601 w) h_le_2314 (w.pos_iff.2 (h_loc_4412 _)) m noe_100
      have h_le_1748 : Real.log val_166 ≤ Real.log val_166 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (h_le_1960 w) (Real.log_nonneg h_le_3350)
      have h_loc_4299 : determinant_product_equations w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (h_loc_2098 : F)) := by
        simp only [h_arg_10604, coefficient_norm_4, ↓reduceIte]
      rw [h_loc_14671] at h_le_6794
      have e1 : (m : ℝ) * (Real.log (w (J (h_arg_6613 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left h_le_6794 hm0
      have e2 : 0 ≤ (m : ℝ) * has_normalized_inverse_data w := mul_nonneg hm0 h_le_560
      have spe_100 : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log val_166 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have finite_prime_condition_of_max_valuation_diff : (m : ℝ) * (Real.log (w (J (h_arg_6613 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (h_arg_6613 w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have commutator_of_weight_vector : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log val_166 + m * Real.log (w (J (h_arg_6613 w))) - Real.log (w (h_loc_2098 : F)) := key
      rw [h_loc_4299]
      linarith
  have pol_110 : T.support.Finite := by
    rw [h_arg_14208]
    convert finite_place_log_correction J weight_sequence_coordinate h_loc_4412 hUne joint_relation_ideal
  have h_finite_13 : has_normalized_inverse_data.support.Finite := (finite_exceptional_finite_places Δ integer_constraint_entry h_loc_21860 h_ne_zero_894).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [h_arg_3948, hb, ↓reduceIte])
  have number_field_polynomial_4 : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (finite_places_lt_one_nat (F := F) L h_lt_153).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have double_block_equiv_1 : (fun w : FinitePlace F => -Real.log (w (h_loc_2098 : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport h_loc_21814).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (h_loc_2098 : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have h_finite_133 : determinant_product_equations.support.Finite := (number_field_polynomial_4.union double_block_equiv_1).subset (Function.support_add _ _)
  have h_le_4108 : (fun w => (m : ℝ) * T w).support.Finite := pol_110.subset (Function.support_mul_subset_right _ _)
  have h_le_1496 : (fun w => (m : ℝ) * has_normalized_inverse_data w).support.Finite := h_finite_13.subset (Function.support_mul_subset_right _ _)
  have h_loc_15270 : (fun w => (m : ℝ) * T w + m * has_normalized_inverse_data w).support.Finite :=
    (h_le_4108.union h_le_1496).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * has_normalized_inverse_data w + determinant_product_equations w).support.Finite :=
    (h_loc_15270.union h_finite_133).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => h_ne_zero_139 (congr_fun h0 0)
  refine ⟨aI, joint_relation_ideal, (log_height_le_sum_local_bounds hx _ _ hsupp hinf hfin).trans ?_⟩
  have pairing_sub_left : adelic_height J weight_sequence_coordinate aI joint_relation_ideal = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold adelic_height
    rw [h_arg_14208]
    try congr!
  have hbc : Δ.projective_height integer_constraint_entry = ∑ᶠ w, has_normalized_inverse_data w := by
    simp only [GradedEquationFamily.projective_height, h_arg_3948, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * has_normalized_inverse_data w + determinant_product_equations w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, has_normalized_inverse_data w + ∑ᶠ w, determinant_product_equations w := by
    rw [finsum_add_distrib h_loc_15270 h_finite_133, finsum_add_distrib h_le_4108 h_le_1496, mul_finsum, mul_finsum]
  have h_loc_2737 := sum_log_prime_norm_le (F := F) L h_lt_153
  have h_le_4375 : ∑ᶠ w, determinant_product_equations w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log h_loc_2098 := by
    simp only [h_arg_10604]
    rw [finsum_add_distrib number_field_polynomial_4 double_block_equiv_1, finite_place_log_sum_1 h_loc_2098 h_lt_452]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left h_loc_2737 h_le_269
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_loc_19043 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log val_166) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log val_166 * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, h_loc_19043, pairing_sub_left, hbc]
  have e1 : (Real.log val_166 + K1 * Real.log L + Real.log h_loc_2098) * finrank ℚ F =
      Real.log val_166 * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log h_loc_2098 := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end w_arith.dyadic_derivation_condition
