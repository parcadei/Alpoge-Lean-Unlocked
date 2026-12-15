import P.ExistsGluedResidueData_M36312
import P.DegreeEqCard_M55328

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial Finset ArithmeticPolynomialMaps

variable {r k : ℕ}

private def word_subset_condition (I : Finset (Fin (r * k))) : Prop := expanded_multiindex_support (k := k) (label_count I) = I

private instance : DecidablePred (word_subset_condition (r := r) (k := k)) := fun _ => decEq _ _

private theorem word_subset_condition.eq {I I' : Finset (Fin (r * k))} (hI : word_subset_condition I) (hI' : word_subset_condition I')
    (h : label_count I = label_count I') : I = I' :=
  hI.symm.trans ((congrArg (expanded_multiindex_support (k := k)) h).trans hI')

private theorem label_count_le {m : ℕ} (hm : m ≤ k) (I : linear_independence_data m (r * k)) (i : Fin r) :
    label_count I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (label_count I.1)
  rw [degree_eq_card] at h1
  have := I.2.2
  omega

private theorem expanded_multiindex_support_bound {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (expanded_multiindex_support (k := k) μ).card = μ.degree := by
  rw [← degree_eq_card, expanded_label_count hμ]

private def polynomial_substitution_matrix {R : Type} [CommRing R] (m : ℕ) :
    Matrix (linear_independence_data m (r * k)) (linear_independence_data m (r * k)) R := fun I I' =>
  if word_subset_condition I.1 then (if label_count I'.1 = label_count I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem polynomial_substitution_matrix_identity {R : Type} [CommRing R] (m : ℕ) :
    (polynomial_substitution_matrix (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : linear_independence_data m (r * k), ¬word_subset_condition I.1 → ∀ I' : linear_independence_data m (r * k), word_subset_condition I'.1 →
      polynomial_substitution_matrix (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold polynomial_substitution_matrix
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => word_subset_condition I.1) hz]
  have h1 : Matrix.toSquareBlockProp (polynomial_substitution_matrix (R := R) (r := r) (k := k) m)
      (fun I => word_subset_condition I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold polynomial_substitution_matrix
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (word_subset_condition.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (polynomial_substitution_matrix (R := R) (r := r) (k := k) m)
      (fun I => ¬word_subset_condition I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold polynomial_substitution_matrix
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def independence_index_bound (m : ℕ) (I : linear_independence_data m (r * k)) : ℕ :=
  (if word_subset_condition I.1 then m else 0) + I.1.card

private def multiindex_weight_1 (m : ℕ) (I : linear_independence_data m (r * k)) : ℕ :=
  (Fintype.equivFin (linear_independence_data m (r * k)) I : ℕ) + Fintype.card (linear_independence_data m (r * k)) * independence_index_bound m I

private theorem multiindex_weight_strict_mono_1 {m : ℕ} {I I' : linear_independence_data m (r * k)}
    (h : independence_index_bound m I < independence_index_bound m I') : multiindex_weight_1 m I < multiindex_weight_1 m I' := by
  have h1 := (Fintype.equivFin (linear_independence_data m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (linear_independence_data m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold multiindex_weight_1
  omega

private theorem degree_mono_of_weight_lt {m : ℕ} {I I' : linear_independence_data m (r * k)}
    (h : multiindex_weight_1 m I < multiindex_weight_1 m I') : independence_index_bound m I ≤ independence_index_bound m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (multiindex_weight_strict_mono_1 hc).le)

private theorem multiindex_weight_injective {m : ℕ} :
    Function.Injective (multiindex_weight_1 (r := r) (k := k) m) := by
  have hN : ∀ I : linear_independence_data m (r * k), multiindex_weight_1 m I % Fintype.card (linear_independence_data m (r * k)) =
      (Fintype.equivFin (linear_independence_data m (r * k)) I : ℕ) := fun I => by
    rw [multiindex_weight_1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem multiindex_weight_lt_card_mul_1 {m : ℕ} {I : linear_independence_data m (r * k)} (hI : ¬word_subset_condition I.1) :
    multiindex_weight_1 m I < Fintype.card (linear_independence_data m (r * k)) * m := by
  have h1 := (Fintype.equivFin (linear_independence_data m (r * k)) I).2
  have h2 : Fintype.card (linear_independence_data m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (linear_independence_data m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold multiindex_weight_1 independence_index_bound
  rw [if_neg hI, zero_add]
  omega

private theorem card_mul_le_multiindex_weight_1 {m : ℕ} {I : linear_independence_data m (r * k)} (hI : word_subset_condition I.1) :
    Fintype.card (linear_independence_data m (r * k)) * m ≤ multiindex_weight_1 m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (linear_independence_data m (r * k))) (Nat.le_add_right m I.1.card)
  unfold multiindex_weight_1 independence_index_bound
  rw [if_pos hI]
  omega

private theorem word_subset_of_weight_lt {m : ℕ} {I I' : linear_independence_data m (r * k)} (hI : word_subset_condition I.1)
    (h : multiindex_weight_1 m I < multiindex_weight_1 m I') : word_subset_condition I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := degree_mono_of_weight_lt h
  unfold independence_index_bound at hl
  rw [if_pos hI] at hl
  by_cases hI' : word_subset_condition I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem card_le_of_multiindex_weight_lt {m : ℕ} {I I' : linear_independence_data m (r * k)} (hI : ¬word_subset_condition I.1)
    (hI' : ¬word_subset_condition I'.1) (h : multiindex_weight_1 m I < multiindex_weight_1 m I') : I.1.card ≤ I'.1.card := by
  have hl := degree_mono_of_weight_lt h
  unfold independence_index_bound at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem monomial_ite_zero (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (label_count J) (if J = a then x else 0) = if J = a then monomial (label_count a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def subset_pair_coeff (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem weighted_endomorphism_coeff_eq_zero {I I₀ : Finset (Fin (r * k))} (h : label_count I₀ = label_count I) :
    weighted_polynomial_endomorphism (subset_pair_coeff I I₀) = 0 := by
  simp only [weighted_polynomial_endomorphism, subset_pair_coeff, map_sub, sum_sub_distrib, monomial_ite_zero, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem phased_coordinate_difference {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    subset_coefficient_value s (subset_pair_coeff I I₀) I' =
      phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [subset_coefficient_value, subset_pair_coeff, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem phase_coordinate_delta {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    subset_coefficient_value s (fun J => if J = I then 1 else 0) I' =
      phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [subset_coefficient_value, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem phased_coordinate_self {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : phased_period_coordinate x I I = 1 := by
  simp [phased_period_coordinate]

private theorem period_coordinate_eq_zero_of_not_subset {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : phased_period_coordinate x I J = 0 := by
  simp [phased_period_coordinate, h]

private def polynomial_subset_coeff (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = expanded_multiindex_support α then P.coeff α else 0

private theorem subset_coeff_preserves_weight {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    weighted_polynomial_endomorphism (polynomial_subset_coeff (k := k) P) = P := by
  simp only [weighted_polynomial_endomorphism, polynomial_subset_coeff, map_sum, monomial_ite_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [expanded_label_count (hP α hα)]

private theorem subset_coeff_weighted_degree_bound {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    all_support_weights_le ℓ (polynomial_subset_coeff (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = expanded_multiindex_support α
  · obtain ⟨α, hα, rfl⟩ := h
    have com_102 : polynomial_subset_coeff (k := k) P (expanded_multiindex_support α) = P.coeff α := by
      rw [polynomial_subset_coeff, sum_eq_single α]
      · simp
      · intro β hβ eva_108
        rw [ite_eq_right]
        intro heq
        apply eva_108
        rw [← expanded_label_count (k := k) (hP β hβ), ← heq, expanded_label_count (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [com_102, expanded_multiindex_support_bound (hP α hα)]
    exact hle α
  · have com_102 : polynomial_subset_coeff (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [com_102, Int.cast_zero, abs_zero, zero_mul]
    exact hB

private theorem constant_coeff_taylor_substitution {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (taylor_hom_subst s P) = aeval s P := by
  unfold taylor_hom_subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section DifferentialExactness
variable {F : Type} [Field F]

private theorem substitution_matrix_sum {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : linear_independence_data m (r * k)} (hI : word_subset_condition I.1) :
    weighted_matrix_entry (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_substitution_matrix m) I c =
      ∑ I' : linear_independence_data m (r * k), if label_count I'.1 = label_count I.1 then subset_coefficient_value s c I'.1 else 0 := by
  unfold weighted_matrix_entry polynomial_substitution_matrix
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem vanishing_repeated_coordinate_specialization {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : linear_independence_data m (r * k)} (hI : word_subset_condition I.1) :
    weighted_matrix_entry (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_substitution_matrix m) I c =
      (taylor_hom_subst s (weighted_polynomial_endomorphism c)).coeff (label_count I.1) := by
  rw [substitution_matrix_sum s c hI, weighted_endomorphism_expansion, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if label_count I'.1 = label_count I.1 then subset_coefficient_value s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := degree_eq_card (k := k) I'.1
    rw [h, degree_eq_card] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem phased_coordinate_substitution {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : linear_independence_data m (r * k)} (hI : ¬word_subset_condition I.1) :
    weighted_matrix_entry (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_substitution_matrix m) I c =
      subset_coefficient_value s c I.1 := by
  unfold weighted_matrix_entry polynomial_substitution_matrix
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem phase_substitution_delta {m : ℕ} (s : Fin r → 𝓞 F) {I I' : linear_independence_data m (r * k)}
    (hI : word_subset_condition I.1) (hI' : word_subset_condition I'.1) (hc : I.1.card ≤ I'.1.card) :
    weighted_matrix_entry (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_substitution_matrix m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [substitution_matrix_sum s _ hI', sum_eq_single I]
  · simp only [phase_coordinate_delta, phased_coordinate_self]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : linear_independence_data m (r * k) => label_count I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (word_subset_condition.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : label_count b.1 = label_count I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, phase_coordinate_delta, period_coordinate_eq_zero_of_not_subset]
    intro hs
    have h1 := degree_eq_card (k := k) b.1
    rw [ht, degree_eq_card] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end DifferentialExactness

theorem number_field_polynomial_condition_holds_17 : repeated_integral_tuple_data_nonempty := by
  intro F _ _ r m k s ℓ H T hm uniform_intermediate_valuation_condition_1 exists_chain_preimage
  refine ⟨{
    g := polynomial_substitution_matrix m
    unit := by rw [polynomial_substitution_matrix_identity]; exact isUnit_one
    adapted := ?_
    rank := multiindex_weight_1 m
    rank_inj := multiindex_weight_injective
    cut := Fintype.card (linear_independence_data m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold polynomial_substitution_matrix at h
    by_cases hI : word_subset_condition I.1
    · rw [if_pos hI] at h
      by_cases ht : label_count I'.1 = label_count I.1
      · rw [← degree_eq_card (k := k) I'.1, ht, degree_eq_card]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : word_subset_condition I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (card_mul_le_multiindex_weight_1 hI)), ?_, ?_, ?_⟩
      · rw [phase_substitution_delta s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := word_subset_of_weight_lt hI hlt
        rw [phase_substitution_delta s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases blo_104 : J = I.1
        · rw [if_pos blo_104, if_pos (congrArg Finset.card blo_104)]
          simp
        · rw [if_neg blo_104, abs_zero]
          split_ifs <;> norm_num
    · have h_loc_3528 : label_count (expanded_multiindex_support (k := k) (label_count I.1)) = label_count I.1 :=
        expanded_label_count (label_count_le uniform_intermediate_valuation_condition_1 I)
      have eva_108 : I.1 ≠ expanded_multiindex_support (label_count I.1) := fun h => hI h.symm
      have hcard : (expanded_multiindex_support (k := k) (label_count I.1)).card = I.1.card := by
        rw [← degree_eq_card, h_loc_3528, degree_eq_card]
      have h_loc_24858 : word_subset_condition (expanded_multiindex_support (k := k) (label_count I.1)) := by
        unfold word_subset_condition
        rw [h_loc_3528]
      have com_102 : value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (subset_pair_coeff I.1 (expanded_multiindex_support (label_count I.1))) = 0 := by
        rw [subset_sum_eq_aeval, weighted_endomorphism_coeff_eq_zero h_loc_3528, map_zero]
      refine ⟨subset_pair_coeff I.1 (expanded_multiindex_support (label_count I.1)), fun _ => com_102, ?_, ?_, ?_⟩
      · rw [phased_coordinate_substitution s _ hI, phased_coordinate_difference, phased_coordinate_self,
          period_coordinate_eq_zero_of_not_subset _ (fun hs => eva_108 (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : word_subset_condition I'.1
        · rw [vanishing_repeated_coordinate_specialization s _ hI', weighted_endomorphism_coeff_eq_zero h_loc_3528]
          simp [taylor_hom_subst]
        · have hc := card_le_of_multiindex_weight_lt hI hI' hlt
          rw [phased_coordinate_substitution s _ hI', phased_coordinate_difference, period_coordinate_eq_zero_of_not_subset,
            period_coordinate_eq_zero_of_not_subset, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ h_loc_24858)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [subset_pair_coeff, if_pos rfl, if_neg eva_108, if_pos rfl]
          norm_num
        · by_cases h2 : J = expanded_multiindex_support (label_count I.1)
          · subst h2
            rw [subset_pair_coeff, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [subset_pair_coeff, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := exists_chain_preimage x hx
    have h_loc_6280 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := subset_coeff_preserves_weight h_loc_6280
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨polynomial_subset_coeff P, ?_, ?_, subset_coeff_weighted_degree_bound h_loc_6280 hB hle.2⟩
    · rw [subset_sum_eq_aeval, hdiag, ← constant_coeff_taylor_substitution, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I h_loc_11894
      have hI : word_subset_condition I.1 := by
        by_contra h
        exact absurd h_loc_11894 (not_le.2 (multiindex_weight_lt_card_mul_1 h))
      rw [vanishing_repeated_coordinate_specialization s _ hI, hdiag, hP _ (by rw [degree_eq_card]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := degree_eq_card (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem field_condition_of_valuation_germ : repeated_integral_tuple_data_nonempty := number_field_polynomial_condition_holds_17

end w_arith.AllDegreesForm_1
