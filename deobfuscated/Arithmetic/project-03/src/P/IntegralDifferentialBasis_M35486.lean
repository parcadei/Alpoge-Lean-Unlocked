module
public import P.FiniteSetWithZeroAndFinset_M87127
public import P.LocalFactorCongruence_M67747

@[expose] public section

noncomputable section
namespace Corollaries_1.ArithmeticBasis_1
open Finset NumberField IsDedekindDomain Height Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

variable {K : Type} [Field K] {k : ℕ}

private def augmented_coordinates_2 (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def standard_monomial_coordinate_family (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def translated_variable_family (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (standard_monomial_coordinate_family k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def finsum_over_fiber_eq_base_add_ite (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def polynomial_fiber_coefficients (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then finsum_over_fiber_eq_base_add_ite f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then finsum_over_fiber_eq_base_add_ite f s a else 0) + a * if i = some j then 1 else 0

private def IntegralDifferentialBasis (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def local_coordinate_choice [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < valuation_pow_degree_le_of_total_degree_le (p.valuation K) (t j - 1) ∧ valuation_pow_degree_le_of_total_degree_le (p.valuation K) (a * t j - 1) ≤ valuation_pow_degree_le_of_total_degree_le (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < valuation_pow_degree_le_of_total_degree_le (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem finite_index_map_injective : Function.Injective (standard_monomial_coordinate_family k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [standard_monomial_coordinate_family]

private theorem augmented_coordinates_comp_pair (s a : K) (t : Fin k → K) : augmented_coordinates_2 s a t ∘ standard_monomial_coordinate_family k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem aeval_pderiv_rename_pair (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (augmented_coordinates_2 s a t) (pderiv l (rename (standard_monomial_coordinate_family k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = standard_monomial_coordinate_family k 0 from rfl,
      pderiv_rename finite_index_map_injective, aeval_rename, augmented_coordinates_comp_pair]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = standard_monomial_coordinate_family k 1 from rfl,
      pderiv_rename finite_index_map_injective, aeval_rename, augmented_coordinates_comp_pair]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem tangent_augmented_coordinates {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    Tangent_1 (translated_variable_family f) (augmented_coordinates_2 s a t) (polynomial_fiber_coefficients f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [translated_variable_family]
      rw [aeval_rename, augmented_coordinates_comp_pair, hf]
    all_goals simp [translated_variable_family, augmented_coordinates_2]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (augmented_coordinates_2 s a t) (pderiv (.inr j) (translated_variable_family f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, translated_variable_family, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, translated_variable_family, aeval_pderiv_rename_pair]
      · simp [e, M, translated_variable_family, aeval_pderiv_rename_pair]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [translated_variable_family, aeval_pderiv_rename_pair]
      simp [Fintype.sum_sum_type, polynomial_fiber_coefficients]
      split_ifs
      · rw [finsum_over_fiber_eq_base_add_ite, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [translated_variable_family, polynomial_fiber_coefficients, Fintype.sum_sum_type, Pi.single_apply]
    · simp [translated_variable_family, polynomial_fiber_coefficients, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [augmented_coordinates_2, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [augmented_coordinates_2]
        · simp [h, Ne.symm h]

private theorem augmented_equations_bounded (sizes : bombieri_lang_height_conjecture_1) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : Bounded_1 g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : Bounded_1 g (translated_variable_family (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → Bounded_1 m P → Bounded_1 n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, Bounded_1 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have bounded_field_representation_one : ∀ m, Bounded_1 m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, Bounded_1 m P → Bounded_1 m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have log_height_add_le_of_finrank_le : ∀ {m} {P Q : MvPolynomial V ℤ}, Bounded_1 m P → Bounded_1 m Q → Bounded_1 (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, Bounded_1 m P → Bounded_1 n Q → Bounded_1 (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [translated_variable_family, sub_eq_add_neg]
    exact mono (by omega) (log_height_add_le_of_finrank_le (log_height_add_le_of_finrank_le (hX _) (hneg (hX _))) (bounded_field_representation_one 2))
  · have hk : 0 < k := j.pos
    simp only [translated_variable_family, sub_eq_add_neg]
    exact mono (by omega) (log_height_add_le_of_finrank_le (log_height_add_le_of_finrank_le (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (bounded_field_representation_one 3))

private theorem det_option_of_triangular {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]

private theorem valuation_point_coordinate_bound (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : IntegralDifferentialBasis I) :
    coordinate_minor (augmented_coordinates_2 s a t) (polynomial_fiber_coefficients f s a t) I =
      s⁻¹ * ∏ j, polynomial_fiber_coefficients f s a t (some j) (I (some j)) / augmented_coordinates_2 s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [coordinate_minor, det_option_of_triangular]
  · simp [hI0, polynomial_fiber_coefficients, augmented_coordinates_2]
  · intro i
    simp [hI0, polynomial_fiber_coefficients]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, polynomial_fiber_coefficients, hij']

private theorem lifted_tangent_component (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : IntegralDifferentialBasis I) (j : Fin k) : polynomial_fiber_coefficients f s a t (some j) (I (some j)) / augmented_coordinates_2 s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, polynomial_fiber_coefficients, augmented_coordinates_2, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem log_finite_place_eq_neg_valuation [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(valuation_pow_degree_le_of_total_degree_le (w.maximalIdeal.valuation K) y : ℝ) * log_residue_norm w.maximalIdeal := by
  have wed_100 : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ wed_100,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, valuation_pow_degree_le_of_total_degree_le, Int.cast_neg, neg_neg, log_residue_norm, WithZero.toAdd_unzero_eq_log wed_100]

private theorem log_product_formula_2 [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have exh_100 := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at exh_100
  simpa [Real.log_pow] using exh_100

private theorem finite_place_eq_one_of_valuation [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have exh_100 := log_finite_place_eq_neg_valuation w hy
  rw [(valuation_exponent_zero_iff _ hy).2 h] at exh_100
  simp only [Int.cast_zero, neg_zero, zero_mul] at exh_100
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) exh_100

private theorem tangent_at_selected_place [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (polynomial_fiber_coefficients f s a t (some j) (local_coordinate_choice Q a t w.maximalIdeal (some j)) /
        augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal (some j))))) =
      (submodule_le_of_prime_scale (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * log_residue_norm w.maximalIdeal := by
  obtain ⟨exc_101, mem_base_of_mem_dvr_localizations, hat_apply_scaled⟩ := ht j
  have h_loc_21032 : t j - 1 ≠ 0 := sub_ne_zero.2 mem_base_of_mem_dvr_localizations
  have h_ne_zero_856 : a * t j - 1 ≠ 0 := sub_ne_zero.2 hat_apply_scaled
  have h_ne_zero_780 : a * t j ≠ 0 := mul_ne_zero ha exc_101
  simp only [local_coordinate_choice]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with wed_100 <;>
    have h_loc_1628 : valuation_pow_degree_le_of_total_degree_le v 1 = 0 := (valuation_exponent_zero_iff v one_ne_zero).2 (map_one v)
  · have hz : t j * (polynomial_fiber_coefficients f s a t (some j) (.inr (some (.inl j))) /
        augmented_coordinates_2 s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [polynomial_fiber_coefficients, augmented_coordinates_2]
    have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le v (t j) = 0 := by
      have := (order_add_of_order_lt_1 v one_ne_zero h_loc_21032 (h_loc_1628 ▸ h1.2.1)).2
      rwa [add_sub_cancel, h_loc_1628] at this
    rw [hz, log_finite_place_eq_neg_valuation w (mul_ne_zero exc_101 (inv_ne_zero h_loc_21032)),
      valuation_exponent_mul v exc_101 (inv_ne_zero h_loc_21032), valuation_exponent_inv_3, h_loc_11950]
    have hc : submodule_le_of_prime_scale v (t j) (a * t j) = valuation_pow_degree_le_of_total_degree_le v (t j - 1) := by
      simp only [submodule_le_of_prime_scale, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (polynomial_fiber_coefficients f s a t (some j) (.inr (some (.inr j))) /
        augmented_coordinates_2 s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [polynomial_fiber_coefficients, augmented_coordinates_2]; ring
    have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le v (a * t j) = 0 := by
      have := (order_add_of_order_lt_1 v one_ne_zero h_ne_zero_856 (h_loc_1628 ▸ h2.2)).2
      rwa [add_sub_cancel, h_loc_1628] at this
    rw [hz, log_finite_place_eq_neg_valuation w (mul_ne_zero h_ne_zero_780 (inv_ne_zero h_ne_zero_856)),
      valuation_exponent_mul v h_ne_zero_780 (inv_ne_zero h_ne_zero_856), valuation_exponent_inv_3, h_loc_11950]
    have hc : submodule_le_of_prime_scale v (t j) (a * t j) = valuation_pow_degree_le_of_total_degree_le v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [submodule_le_of_prime_scale, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (polynomial_fiber_coefficients f s a t (some j) (.inl (some j)) / augmented_coordinates_2 s a t (.inl (some j))) = 1 := by
      simp [polynomial_fiber_coefficients, augmented_coordinates_2, exc_101]
    have hc : submodule_le_of_prime_scale v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [submodule_le_of_prime_scale, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem augmented_at_selected_place [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, submodule_le_of_prime_scale (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        submodule_le_of_prime_scale (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * log_residue_norm w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (polynomial_fiber_coefficients f s a t (some j) (local_coordinate_choice Q a t w.maximalIdeal (some j)) /
        augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => tangent_at_selected_place f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ log_residue_norm w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        submodule_le_of_prime_scale (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        log_residue_norm w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [log_residue_norm]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (finite_place_eq_one_of_valuation w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [local_coordinate_choice] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (finite_place_eq_one_of_valuation w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem augmented_outside_selected_places [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (mem_base_of_mem_dvr_localizations : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (polynomial_fiber_coefficients f s a t (some j) (local_coordinate_choice Q a t w.maximalIdeal (some j)) /
        augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, local_coordinate_choice Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [local_coordinate_choice, hw]
  have hex : ¬ ∃ i, w (augmented_coordinates_2 s a t (local_coordinate_choice Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (finite_place_eq_one_of_valuation w hs hs1)
    · rw [hI j] at hi
      exact hi (finite_place_eq_one_of_valuation w (ht j) (mem_base_of_mem_dvr_localizations j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [polynomial_fiber_coefficients, augmented_coordinates_2, ht j]

private theorem lifted_field_basis_local_coordinates [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : IntegralDifferentialBasis (local_coordinate_choice Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [local_coordinate_choice]
  split_ifs <;> simp

private theorem lifted_field_basis_standard : IntegralDifferentialBasis (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem valuation_restriction_holds : directional_estimate_of_valuation_lifting := by
  intro sizes G frames g k f hg hf K _ _ hK s a t eq_zero_of_rat_mul_integral hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (translated_variable_family f) hcard
    (augmented_equations_bounded sizes hf hg) K hK (augmented_coordinates_2 s a t) (polynomial_fiber_coefficients f s a t) (tangent_augmented_coordinates eq_zero_of_rat_mul_integral hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := augmented_coordinates_2 s a t
  set v := polynomial_fiber_coefficients f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have height_bound_prod : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with h_loc_20177
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs height_bound_prod)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have h_loc_2086 : ∀ I, IntegralDifferentialBasis I → coordinate_minor x v I = P * ∏ j, z I j := by
    intro I hI
    rw [valuation_point_coordinate_bound f s a t hI, h_loc_20177, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, IntegralDifferentialBasis I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (lifted_tangent_component f ha ht hI j)
  have h_ne_zero_968 : ∀ I, IntegralDifferentialBasis I → coordinate_minor x v I ≠ 0 := fun I hI => by
    rw [h_loc_2086 I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => local_coordinate_choice Q a t w.maximalIdeal) (fun _ => h_ne_zero_968 _ lifted_field_basis_standard)
    (fun w => h_ne_zero_968 _ (lifted_field_basis_local_coordinates Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = number_field_tuple_height s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, augmented_coordinates_2, Option.elim, number_field_tuple_height, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : coordinate_minor x v Sum.inl = P := by
    rw [h_loc_2086 _ lifted_field_basis_standard]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, polynomial_fiber_coefficients, augmented_coordinates_2, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (local_coordinate_choice Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (local_coordinate_choice Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (coordinate_minor x v (local_coordinate_choice Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (local_coordinate_choice Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := lifted_field_basis_local_coordinates Q a t w.maximalIdeal
    rw [h_loc_2086 _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have h_subset_111 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have h_loc_20749 : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, mem_base_of_mem_dvr_localizations⟩ := hQ _ h_loc_20749
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (augmented_outside_selected_places f hs htne Q w h_loc_20749 hs1 mem_base_of_mem_dvr_localizations))
  have h_loc_13974 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold w_arith.V.adelic_height
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib h_loc_13974 ((Q.image FinitePlace.mk).finite_toSet.subset h_subset_111),
    ← add_assoc, log_product_formula_2 hP, zero_add, finsum_eq_sum_of_support_subset Y h_subset_111,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := augmented_at_selected_place f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end Corollaries_1.ArithmeticBasis_1
