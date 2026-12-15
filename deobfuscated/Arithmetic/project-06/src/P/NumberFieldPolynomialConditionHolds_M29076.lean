import P.ExistsGluedResidueData_M36312
import P.DegreeEqCard_M55328

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial Finset ArithmeticPolynomialMaps

variable {r k : ℕ}

private def word_subset_condition (I : Finset (Fin (r * k))) : Prop := expanded_multiindex_support (k := k) (label_count I) = I

private instance : DecidablePred (word_subset_condition (r := r) (k := k)) := fun _ => decEq _ _

private theorem ceiling_exponent_bound {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ witt_root_ceiling_bounds r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (mem_degree_window_iff.1 h).2).le.trans hm

private theorem expanded_multiindex_support_bound {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (expanded_multiindex_support (k := k) μ).card = μ.degree := by
  rw [← degree_eq_card, expanded_label_count hμ]

private theorem expanded_support_word_condition {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    word_subset_condition (expanded_multiindex_support (k := k) μ) := by
  unfold word_subset_condition
  rw [expanded_label_count hμ]

private def word_subset_equiv_bounded_multiindex {m : ℕ} (hm : m ≤ k) :
    {I : linear_independence_data m (r * k) // word_subset_condition I.1} ≃ {μ // μ ∈ witt_root_ceiling_bounds r m} where
  toFun I := ⟨label_count I.1.1, label_count_mem_degree_window I.1⟩
  invFun μ := ⟨⟨expanded_multiindex_support μ.1, by
    rw [expanded_multiindex_support_bound (ceiling_exponent_bound hm μ.2)]
    exact mem_degree_window_iff.1 μ.2⟩, expanded_support_word_condition (ceiling_exponent_bound hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (expanded_label_count (ceiling_exponent_bound hm μ.2))

private def polynomial_substitution_matrix {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (linear_independence_data m (r * k)) (linear_independence_data m (r * k)) R := fun I I' =>
  if word_subset_condition I.1 then substitution_coefficient Φ (label_count I.1) (label_count I'.1) else if I' = I then 1 else 0

private theorem substitution_matrix_is_unit {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : mutual_substitution_inverse_mod_order m Φ G) :
    IsUnit (polynomial_substitution_matrix (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => word_subset_condition I.1) (fun I hI I' hI' => by
    simp only [polynomial_substitution_matrix, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (polynomial_substitution_matrix (k := k) m Φ) (fun I => ¬word_subset_condition I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold polynomial_substitution_matrix
    rw [ite_eq_right I.2]
    by_cases h_loc_18809 : I = I'
    · subst h_loc_18809
      simp
    · rw [ite_eq_right h_loc_18809, ite_eq_right (fun h => h_loc_18809 (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ witt_root_ceiling_bounds r m} {μ // μ ∈ witt_root_ceiling_bounds r m} R := fun μ ν =>
    substitution_coefficient Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ witt_root_ceiling_bounds r m} {μ // μ ∈ witt_root_ceiling_bounds r m} R := fun μ ν =>
    substitution_coefficient G μ.1 ν.1
  have h_loc_15793 : Matrix.toSquareBlockProp (polynomial_substitution_matrix (k := k) m Φ) (fun I => word_subset_condition I.1) =
      A.submatrix (word_subset_equiv_bounded_multiindex hm) (word_subset_equiv_bounded_multiindex hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold polynomial_substitution_matrix
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact vanishes_to_order_aeval_monomial hG ν.1 0 (by
        rw [map_zero]
        exact (mem_degree_window_iff.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (mem_degree_window_iff.1 μ.2).2
    rw [low_degree_coeff_aeval hΦ hT (mem_degree_window_iff.1 μ.2).2, coeff_monomial, ← sum_coe_sort (witt_root_ceiling_bounds r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ witt_root_ceiling_bounds r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * substitution_coefficient Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, h_loc_15793, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def multiindex_weight_1 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : linear_independence_data m (r * k)) : ℕ :=
  if word_subset_condition I.1 then m * Fintype.card (linear_independence_data m (r * k)) + ρ (label_count I.1)
  else
    (Fintype.equivFin (linear_independence_data m (r * k)) I : ℕ) + Fintype.card (linear_independence_data m (r * k)) * I.1.card

private theorem multiindex_weight_lt_card_mul {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : linear_independence_data m (r * k)}
    (hI : ¬word_subset_condition I.1) : multiindex_weight_1 ρ I < m * Fintype.card (linear_independence_data m (r * k)) := by
  simp only [multiindex_weight_1, ite_eq_right hI]
  have h1 := (Fintype.equivFin (linear_independence_data m (r * k)) I).2
  have h2 : Fintype.card (linear_independence_data m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (linear_independence_data m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem card_mul_le_multiindex_weight {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : linear_independence_data m (r * k)}
    (hI : word_subset_condition I.1) : m * Fintype.card (linear_independence_data m (r * k)) ≤ multiindex_weight_1 ρ I := by
  simp only [multiindex_weight_1, ite_eq_left hI]
  omega

private theorem multiindex_weight_strict_mono {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : linear_independence_data m (r * k)} (hI : ¬word_subset_condition I.1) (hI' : ¬word_subset_condition I'.1)
    (h : I.1.card < I'.1.card) :
    multiindex_weight_1 ρ I < multiindex_weight_1 ρ I' := by
  simp only [multiindex_weight_1, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (linear_independence_data m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (linear_independence_data m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem card_le_of_multiindex_weight_lt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : linear_independence_data m (r * k)} (hI : ¬word_subset_condition I.1) (hI' : ¬word_subset_condition I'.1)
    (h : multiindex_weight_1 ρ I < multiindex_weight_1 ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (multiindex_weight_strict_mono ρ hI' hI hc).le)

private theorem multiindex_weight_injective {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (witt_root_ceiling_bounds r m)) :
    Function.Injective (multiindex_weight_1 (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : word_subset_condition I.1 <;> by_cases hI' : word_subset_condition I'.1
  · simp only [multiindex_weight_1, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (label_count_mem_degree_window I) (label_count_mem_degree_window I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg expanded_multiindex_support this).trans hI'))
  · have := multiindex_weight_lt_card_mul ρ hI'
    have := card_mul_le_multiindex_weight ρ hI
    omega
  · have := multiindex_weight_lt_card_mul ρ hI
    have := card_mul_le_multiindex_weight ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (multiindex_weight_strict_mono ρ hI hI' hc).ne
    · simp only [multiindex_weight_1, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (multiindex_weight_strict_mono ρ hI' hI hc).ne'

private theorem monomial_ite_zero (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (label_count J) (if J = a then x else 0) = if J = a then monomial (label_count a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def subset_pair_coeff (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem weighted_endomorphism_coeff_eq_zero (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : label_count I₀ = label_count I) :
    weighted_polynomial_endomorphism (subset_pair_coeff N I I₀) = 0 := by
  simp only [weighted_polynomial_endomorphism, subset_pair_coeff, map_sub, sum_sub_distrib, monomial_ite_zero, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem phased_coordinate_difference {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    subset_coefficient_value s (subset_pair_coeff N I I₀) I' =
      N * phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [subset_coefficient_value, subset_pair_coeff, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem phased_coordinate_self {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    phased_period_coordinate x I I = 1 := by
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

section DifferentialExactness
variable {F : Type} [Field F]

private theorem vanishing_repeated_coordinate_specialization {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : linear_independence_data m (r * k)} (hI : word_subset_condition I.1) :
    weighted_matrix_entry (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_substitution_matrix m Φ) I c =
      (aeval Φ (taylor_hom_subst s (weighted_polynomial_endomorphism c))).coeff (label_count I.1) := by
  rw [coeff_of_repeated_value_zero s hΦ c hc (by rw [degree_eq_card]; exact I.2.2)]
  unfold weighted_matrix_entry polynomial_substitution_matrix
  simp only [hI, ite_true]
  rfl

private theorem phased_coordinate_substitution {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : linear_independence_data m (r * k)} (hI : ¬word_subset_condition I.1) :
    weighted_matrix_entry (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_substitution_matrix m Φ) I c =
      subset_coefficient_value s c I.1 := by
  unfold weighted_matrix_entry polynomial_substitution_matrix
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end DifferentialExactness

theorem number_field_polynomial_condition_holds_17 : repeated_integral_tuple_data_nonempty := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨indexed_substitution_condition⟩
  obtain ⟨G, hG⟩ := indexed_substitution_condition.inv
  have hΦ : ∀ i, constantCoeff (indexed_substitution_condition.Φ i) = 0 := fun i => (hG.1 i).1
  have h_ne_zero_173 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : linear_independence_data m (r * k), ∀ i, label_count I.1 i ≤ k :=
    fun I => ceiling_exponent_bound hm (label_count_mem_degree_window I)
  have hwt : ∀ I : linear_independence_data m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := polynomial_substitution_matrix m indexed_substitution_condition.Φ
    unit := substitution_matrix_is_unit hm hG
    adapted := ?_
    rank := multiindex_weight_1 indexed_substitution_condition.rank
    rank_inj := multiindex_weight_injective indexed_substitution_condition.rank_inj
    step := fun I => if word_subset_condition I.1 then indexed_substitution_condition.step (label_count I.1) else 1
    frame_ne_succ_vanishing := ?_
    wt := fun I => if word_subset_condition I.1 then indexed_substitution_condition.wt (label_count I.1) else ℓ * I.1.card
    finsupp_weight_bound := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold polynomial_substitution_matrix at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (substitution_coeff_zero_of_degree_lt hΦ (by rw [degree_eq_card, degree_eq_card]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact indexed_substitution_condition.frame_ne_succ_vanishing _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp h_ne_zero_173
  · intro I
    split_ifs
    · exact indexed_substitution_condition.finsupp_weight_bound _ (label_count_mem_degree_window I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : word_subset_condition I.1
    · obtain ⟨P, hP, co_mul_vec_eq_map_of_real_mul_vec, house_zero_2, hle⟩ := indexed_substitution_condition.shift (label_count I.1) (label_count_mem_degree_window I) N
      have h_loc_6280 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := subset_coeff_preserves_weight h_loc_6280
      have com_102 : value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polynomial_subset_coeff P) = 0 := by
        rw [subset_sum_eq_aeval, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨polynomial_subset_coeff P, com_102, ?_, ?_, ?_⟩
      · rw [vanishing_repeated_coordinate_specialization s hΦ _ com_102 hI, hdiag, co_mul_vec_eq_map_of_real_mul_vec]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : word_subset_condition I'.1
        · rw [vanishing_repeated_coordinate_specialization s hΦ _ com_102 hI', hdiag]
          refine house_zero_2 _ (label_count_mem_degree_window I') ?_
          simp only [multiindex_weight_1, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((multiindex_weight_lt_card_mul _ hI').le.trans (card_mul_le_multiindex_weight _ hI)))
      · refine subset_coeff_weighted_degree_bound h_loc_6280 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have h_loc_3528 : label_count (expanded_multiindex_support (k := k) (label_count I.1)) = label_count I.1 :=
        expanded_label_count (hbound I)
      have eva_108 : I.1 ≠ expanded_multiindex_support (label_count I.1) := fun h => hI h.symm
      have hcard : (expanded_multiindex_support (k := k) (label_count I.1)).card = I.1.card := by
        rw [← degree_eq_card, h_loc_3528, degree_eq_card]
      have h_loc_24858 : word_subset_condition (expanded_multiindex_support (k := k) (label_count I.1)) := by
        unfold word_subset_condition
        rw [h_loc_3528]
      have com_102 : value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (subset_pair_coeff N I.1 (expanded_multiindex_support (label_count I.1))) = 0 := by
        rw [subset_sum_eq_aeval, weighted_endomorphism_coeff_eq_zero N h_loc_3528, map_zero]
      refine ⟨subset_pair_coeff N I.1 (expanded_multiindex_support (label_count I.1)), com_102, ?_, ?_, ?_⟩
      · rw [phased_coordinate_substitution s indexed_substitution_condition.Φ _ hI, phased_coordinate_difference, phased_coordinate_self,
          period_coordinate_eq_zero_of_not_subset _ (fun hs => eva_108 (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : word_subset_condition I'.1
        · rw [vanishing_repeated_coordinate_specialization s hΦ _ com_102 hI', weighted_endomorphism_coeff_eq_zero N h_loc_3528]
          simp [taylor_hom_subst]
        · have hc := card_le_of_multiindex_weight_lt indexed_substitution_condition.rank hI hI' hlt
          rw [phased_coordinate_substitution s indexed_substitution_condition.Φ _ hI', phased_coordinate_difference, period_coordinate_eq_zero_of_not_subset,
            period_coordinate_eq_zero_of_not_subset, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ h_loc_24858)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [subset_pair_coeff, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right eva_108, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = expanded_multiindex_support (label_count I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : linear_independence_data m (r * k) => word_subset_condition I.1)]
    have hoff : ∑ I : {I : linear_independence_data m (r * k) // ¬word_subset_condition I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if word_subset_condition I.1.1 then indexed_substitution_condition.wt (label_count I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (word_subset_equiv_bounded_multiindex hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ indexed_substitution_condition.total
    rw [← sum_coe_sort (witt_root_ceiling_bounds r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := ceiling_exponent_bound hm μ.2
    simp [word_subset_equiv_bounded_multiindex, expanded_support_word_condition hμ, expanded_label_count hμ, expanded_multiindex_support_bound hμ]

theorem field_condition_of_valuation_germ : repeated_integral_tuple_data_nonempty := number_field_polynomial_condition_holds_17

end w_arith.AllDegreesForm_1
