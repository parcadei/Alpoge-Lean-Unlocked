module

public import P.FractionalLinearDifference_M62941
public import P.ValuationEvalLeOneOfCoeffLeOne_M60365
public import P.LocalFieldConditionHolds_M76837
public import P.NumberFieldCriterion_M18388
public import P.NumberFieldLocalAssertion_M50825
public import P.HeightInvariantUnderFieldAut_M52888

public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

variable {F : Type} [Field F] [NumberField F]

private theorem fin_109 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem fin_111 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (fin_109 y⁻¹).subset fun v wed_100 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at wed_100 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 wed_100

private theorem finsum_predicate_eq_sum_ite {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem sum_log_norm_eq_rank_mul_height {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * field_element_size_1 y := by
  rw [field_element_size_1, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    finsum_predicate_eq_sum_ite hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem sum_log_norm_eq_rank_mul_tuple_weight {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * tuple_height_weight y := by
  rw [tuple_height_weight, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    finsum_predicate_eq_sum_ite hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem val_180 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : prime_exponent_1 v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [prime_exponent_1, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold prime_exponent_1 at h
  omega

private theorem val_137 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (prime_exponent_1 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * valuation_data_of_nat_units y := by
  rw [valuation_data_of_nat_units, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v wed_100 => hT v ?_).symm
  exact val_180 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul wed_100))

open scoped Classical in
private noncomputable def local_polynomial_error (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (prime_exponent_1 v (z - p i) : ℝ)) + prime_exponent_1 v (polynomial_pair_eval_1 A B z (τ z))) / 2 +
      ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem local_height_term_nonneg_1 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ local_polynomial_error τ p A B v z := by
  unfold local_polynomial_error
  positivity

private theorem lift_lower_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.lev_100 (hG.1.le_iterate_of_growth 2 g) (hG.1.thousand_le_majorant g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.thousand_le_majorant g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.pow_le_span_bounded_monomials h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem dedekind_number_field_property_8 : field_discriminant_condition_1 := by
  intro G G' hG h_loc_24408 g F _ _ τ M p A B hM hp hA hB hpL z hsq hz h_loc_23182
  have h_le_7396 : ∀ ρ ∈ conjugate_coordinate_set τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (height_invariant_under_field_aut F τ (p i)).le.trans (hp i)
  have h_le_8494 : (conjugate_coordinate_set τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := conjugate_coordinate_set τ p ∪
    (conjugate_coordinate_set τ p ×ˢ conjugate_coordinate_set τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have h_le_4342 : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((conjugate_coordinate_set τ p ×ˢ conjugate_coordinate_set τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul h_le_8494 h_le_8494)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h_le_8494 hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have h_le_3852 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have exh_100 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [h_le_7396 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, h_le_462, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, h_loc_17569⟩ := Finset.mem_product.1 h_le_462
          linarith [height_sub_le_1 ρ ρ', h_le_7396 ρ hρ, h_le_7396 ρ' h_loc_17569]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, h_loc_10887, h_arg_5820⟩ := h_loc_24408 F Y (2 * g + 1) h_le_3852
  have hlo_168 (v : HeightOneSpectrum (𝓞 F)) (wed_100 : v ∉ S) :
      (∀ ρ ∈ conjugate_coordinate_set τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ conjugate_coordinate_set τ p, ∀ ρ' ∈ conjugate_coordinate_set τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (h_arg_5820 v wed_100 y hy h0).le
    have hcoeff (P : F[X]) (hP : polynomial_growth_in_rational_combinations g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' h_loc_17569 eva_108 => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine h_arg_5820 v wed_100 _ ?_ (sub_ne_zero.2 eva_108)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ h_loc_17569))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ conjugate_coordinate_set τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have h_lt_49 (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have h_loc_9470 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ conjugate_coordinate_set τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (polynomial_pair_eval_1 A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (fin_109 z).union ((fin_109 _).union
      ((((conjugate_coordinate_set τ p).finite_toSet.biUnion fun ρ hρ =>
        fin_111 (hzρ ρ hρ)).subset fun v wed_100 => by
          obtain ⟨ρ, hρ, h⟩ := wed_100
          exact Set.mem_biUnion hρ h).union (fin_111 h_loc_23182)))
  set T := hT.toFinset
  have h_le_363 : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ conjugate_coordinate_set τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ conjugate_coordinate_set τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (polynomial_pair_eval_1 A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset h_le_363
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      local_polynomial_error τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v h_loc_2970 h_mem_1658
    obtain ⟨h1, h2, h3, h4⟩ := hlo_168 v h_mem_1658
    exact le_mul_of_one_le_left (hL v) (height_one_prime_criterion_3 F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz h_loc_23182 (hK.mem_toFinset.1 h_loc_2970))
  have h_loc_18314 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, local_polynomial_error τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v wed_100 => (Finset.mem_filter.1 wed_100).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v wed_100 => hlocal v (Finset.mem_filter.1 wed_100).1
      (Finset.mem_filter.1 wed_100).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (local_height_term_nonneg_1 ..) (hL v))
    intro v wed_100
    exact hT.mem_toFinset.2 (h_le_363 (hK.mem_toFinset.1 (Finset.mem_filter.1 wed_100).1))
  have hsplit : ∑ v ∈ T, local_polynomial_error τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (field_element_size_1 z + field_element_size_1 (τ z) +
        (∑ i, valuation_data_of_nat_units (z - p i) + valuation_data_of_nat_units (polynomial_pair_eval_1 A B z (τ z))) / 2 +
          ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, tuple_height_weight (z - ρ)) := by
    simp only [local_polynomial_error, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      sum_log_norm_eq_rank_mul_height fun v h => hT.mem_toFinset.2 (Or.inl h),
      sum_log_norm_eq_rank_mul_height fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      val_137 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => val_137 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => sum_log_norm_eq_rank_mul_tuple_weight fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have h_le_2133 : field_element_size_1 z + field_element_size_1 (τ z) +
      (∑ i, valuation_data_of_nat_units (z - p i) + valuation_data_of_nat_units (polynomial_pair_eval_1 A B z (τ z))) / 2 +
        ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, tuple_height_weight (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (polynomial_pair_eval_1 A B z (τ z))) / 2 +
        ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [number_field_local_assertion F z, number_field_local_assertion F (τ z),
      (local_field_condition_holds_2 F _).2 (h_lt_49 i), (local_field_condition_holds_2 F _).2 h_loc_23182,
      number_field_criterion_6 F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have h_loc_22808 : finite_prime_weight S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast lift_lower_bound hG g
    have h_exists_169 : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast h_le_4342
    push_cast at hN
    nlinarith [h_loc_10887, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc finite_set_proximity (conjugate_coordinate_set τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (polynomial_pair_eval_1 A B z (τ z))) / 2 +
              ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact h_loc_18314.trans (by rw [hsplit]; gcongr)
    _ = finite_prime_weight S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (polynomial_pair_eval_1 A B z (τ z))) / 2 +
              ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ h_loc_9470.ne', finite_prime_weight]
    _ ≤ _ := by linarith

end Corollaries_1.NumberFieldPolynomials_4
