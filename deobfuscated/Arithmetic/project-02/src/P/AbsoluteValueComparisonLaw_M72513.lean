import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem absolute_value_comparison_law : nonarchimedean_bound_condition_3 := by
  intro cl va valuation_bound_weighted_family la re k K _ _ _ _ X s b hb β L w hw hf h1 φ hφ t ht hy
  have := IsCurveFunctionField.field_identity_eq (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  obtain ⟨-, -, -, fin, -⟩ := va.relation_of_nonmembership k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  refine Real.iSup_le (fun ⟨i, j⟩ => ?_) ht
  by_cases he : b j - b i = 0
  · simpa [integral_and_residue_independent, hom_100, sub_eq_zero.mp he, hw.ne'] using ht
  simp only [integral_and_residue_independent, hom_100]
  rw [β.map_sub_swap (b i) (b j)]
  generalize hE : b j - b i = e at he
  have hρ : (0 : ℝ) < β e := by exact_mod_cast (Valuation.pos_iff β).mpr he
  set P : ℝ := ∏ l, max (β e : ℝ) (β (b i - b l)) with hP
  have P0 : 0 < P := Finset.prod_pos fun _ _ => lt_max_of_lt_left hρ
  have adjoint_relation_of_local_coordinates : 0 ≤ t * (P / β e) ^ w := by positivity
  rw [← inv_div, inv_pow, mul_inv_le_iff₀ (by positivity)]
  refine Real.iSup_le (fun n => ?_) adjoint_relation_of_local_coordinates
  rw [one_div, Real.rpow_inv_le_iff_of_pos (le_trans (by positivity) ((va.poly k β _ _ hρ).coeff _ 0)) adjoint_relation_of_local_coordinates
    (by positivity), ← Nat.cast_succ, Real.rpow_natCast]
  refine la k β L ((Finset.range (L + 1)).filter fun l => ¬b i + l * e ∈ Set.range b) _ _ e _ h1
    (fun l hl => by have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1; omega) ?_ he fun l hl => ?_
  · have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (L + 1)) fun l : ℕ => b i + l * e ∈ Set.range b
    have h3 : ((Finset.range (L + 1)).filter fun l : ℕ => b i + l * e ∈ Set.range b).card ≤ (Finset.univ.image b).card :=
      Finset.card_le_card_of_injOn (fun l => b i + l * e) (fun l hl => by simpa using (Finset.mem_filter.mp hl).2)
        fun l _ l' _ h => by simpa [he] using h
    have h4 : (Finset.univ.image b).card ≤ s := Finset.card_image_le.trans (by simp)
    have h5 := (va.extend_atlas_at_index k K X s b hb w φ hφ (n + 1)).2
    have abv_100 : (s - 2) * w * (n + 1) ≤ s * w * finrank_adjoin_le_card_of_galois_labels X := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) n.2
    rw [Finset.card_range] at h2
    unfold InvariantPairApproximation at hf
    omega
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := Finset.mem_filter.mp hl
  rw [valuation_bound_weighted_family k K X s b hb _ (fun y hy => by simpa using local_bound_pow_1 cl (r1 y hy) (n + 1)) _ exists_square_decomposition_of_quartic]
  refine (congrArg (hom_100 β) (finsum_mem_eq_finite_toFinset_sum _ (fin _))).trans_le ?_
  refine Finset.sum_induction _ (fun a => hom_100 β a ≤ _) (fun a a' h h' => (valuation_absolute_value_nonarchimedean β a a').trans (max_le h h'))
    (by simpa [hom_100] using pow_nonneg adjoint_relation_of_local_coordinates _) fun y hy' => ?_
  have hx := BaseChangeCompatibility.base_change_of_local_bound cl ((fin _).mem_toFinset.mp hy')
  have h2 := hy y ⟨hx.1, hx.2 ▸ exists_square_decomposition_of_quartic, i, j, l, by have := Finset.mem_range.mp l1; omega, hE ▸ hx.2⟩
  obtain ⟨l₀, h3⟩ := exists_eq_ciInf_of_finite (f := fun l => hom_100 β (y.val X.x - b l))
  rw [← h3, hx.2] at h2
  rw [((BaseChangeCompatibility.mul cl ⟨(r2 y hx.1 (hx.2 ▸ exists_square_decomposition_of_quartic)).1, rfl⟩ ((hx.exists_real_invertible_intertwiner cl b).pow cl w)).pow cl _).2]
  simp only [hom_100, map_pow, map_mul, map_prod, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_prod] at h2 ⊢
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))) _
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀' hρ, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul (le_max_left _ _) (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => ?_) (by positivity)
    (by positivity)
  rw [show b i + l * e - b m = l * e + (b i - b m) by ring]
  refine (valuation_absolute_value_nonarchimedean β _ _).trans (max_le_max ?_ le_rfl)
  rw [map_mul]
  exact mul_le_of_le_one_left hρ.le ((valuation_absolute_value_nonarchimedean β).apply_natCast_le_one (by simp) (by simp))

end w_arith.ValuedFieldExtensions_5.Data_1
