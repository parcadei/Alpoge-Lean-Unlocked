import P.DerivationMvPolynomialAeval_M38950

noncomputable section

namespace w_arith.SearchHeights_1.valuation_normalization

open MvPolynomial V.SchemeSetting_1

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def indexed_embedding_element (i : ℕ) : embedding_subfield N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem coe_truncated_sequence {i : ℕ} (h : i < N) : (indexed_embedding_element N η i : ℂ) = η i := by simp [indexed_embedding_element, h]

theorem coordinate_eq_zero_of_ge {i : ℕ} (h : N ≤ i) : indexed_embedding_element N η i = 0 := by simp [indexed_embedding_element, not_lt.mpr h]

theorem coe_coordinates_eq_range : (fun i => (indexed_embedding_element N η i : ℂ)) = exists_independent_subfamily_span_eq (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [coe_truncated_sequence N η h, range_restriction_apply N η h]
  · rw [coordinate_eq_zero_of_ge N η h, list_entry_zero_of_length_le _ _ (by simpa using h)]
    simp

theorem adjoin_coordinates_eq_top_3 : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => indexed_embedding_element N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => indexed_embedding_element N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (coe_truncated_sequence N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, coe_truncated_sequence N η hi⟩
  rw [this]
  rfl

def conjugate_field_at (l : Fin T.length) : embedding_subfield N η := indexed_embedding_element N η (T.get l)

def is_term_binary_nat : ℕ → embedding_subfield N η := exists_independent_subfamily_span_eq T (indexed_embedding_element N η)

theorem term_eq_conjugate_field_at {l : ℕ} (h : l < T.length) : is_term_binary_nat N η T l = conjugate_field_at N η T ⟨l, h⟩ := by
  simp [is_term_binary_nat, conjugate_field_at, list_coordinate_of_lt _ _ h]

theorem term_family_eq_conjugate : (fun l : Fin T.length => is_term_binary_nat N η T l) = conjugate_field_at N η T := funext fun l => term_eq_conjugate_field_at N η T l.2

theorem cast_binary_term_eq_eval (hT : ∀ i ∈ T, i < N) (l : ℕ) : (is_term_binary_nat N η T l : ℂ) = exists_independent_subfamily_span_eq T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [is_term_binary_nat, list_coordinate_of_lt _ _ h, list_coordinate_of_lt _ _ h, coe_truncated_sequence N η (hT _ (List.getElem_mem h))]
  · simp [is_term_binary_nat, list_entry_zero_of_length_le _ _ h]

def NaturalScalarFamilyCondition : Subalgebra ℚ (embedding_subfield N η) := Algebra.adjoin ℚ (Set.range (conjugate_field_at N η T))

theorem parameter_mem_base_field (l : ℕ) : is_term_binary_nat N η T l ∈ NaturalScalarFamilyCondition N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [term_eq_conjugate_field_at N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [is_term_binary_nat, list_entry_zero_of_length_le _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem eval_sig_eq_term (a : embedding_subfield N η) (k : ℕ) : aeval (bound_of_adjoint_spectral_condition a (indexed_embedding_element N η)) (sig T k) = is_term_binary_nat N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, is_term_binary_nat, list_coordinate_of_lt _ _ h]
  · simp [sig, not_lt.mpr h, is_term_binary_nat, list_entry_zero_of_length_le _ _ h]

def embedding_polynomial_condition (D : MvPolynomial ℕ ℤ) (y : embedding_subfield N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (bound_of_adjoint_spectral_condition (aeval (is_term_binary_nat N η T) D)⁻¹ (indexed_embedding_element N η)) P = y

def SubmoduleLimitModel (y : embedding_subfield N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (is_term_binary_nat N η T) D ≠ 0 ∧ embedding_polynomial_condition N η T D y

variable {N η T}

theorem embedding_polynomial_condition.add {D : MvPolynomial ℕ ℤ} {y z : embedding_subfield N η} :
    embedding_polynomial_condition N η T D y → embedding_polynomial_condition N η T D z → embedding_polynomial_condition N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem embedding_polynomial_condition.mul {D : MvPolynomial ℕ ℤ} {y z : embedding_subfield N η} :
    embedding_polynomial_condition N η T D y → embedding_polynomial_condition N η T D z → embedding_polynomial_condition N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem embedding_polynomial_condition.exi_106 {D : MvPolynomial ℕ ℤ} {y : embedding_subfield N η} : embedding_polynomial_condition N η T D y → embedding_polynomial_condition N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem polynomial_condition_int (D : MvPolynomial ℕ ℤ) (z : ℤ) : embedding_polynomial_condition N η T D z := ⟨C z, by simp⟩

theorem coordinate_polynomial_condition_6 (D : MvPolynomial ℕ ℤ) (i : ℕ) : embedding_polynomial_condition N η T D (indexed_embedding_element N η i) := ⟨X (i + 1), by simp⟩

theorem polynomial_condition_inv_eval (D : MvPolynomial ℕ ℤ) : embedding_polynomial_condition N η T D (aeval (is_term_binary_nat N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem polynomial_condition_aeval (D E : MvPolynomial ℕ ℤ) : embedding_polynomial_condition N η T D (aeval (is_term_binary_nat N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [eval_sig_eq_term]⟩

theorem embedding_polynomial_condition.weighted_homogeneous_pair_rule {D E : MvPolynomial ℕ ℤ} {y : embedding_subfield N η} (h : embedding_polynomial_condition N η T D y)
    (hE : aeval (is_term_binary_nat N η T) E ≠ 0) : embedding_polynomial_condition N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (bound_of_adjoint_spectral_condition (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (bound_of_adjoint_spectral_condition (aeval (is_term_binary_nat N η T) (D * E))⁻¹ (indexed_embedding_element N η))
      (bound_of_adjoint_spectral_condition (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = bound_of_adjoint_spectral_condition (aeval (is_term_binary_nat N η T) D)⁻¹ (indexed_embedding_element N η) := by
    funext i
    cases i with
    | zero =>
      simp only [prepend_zero_index, map_mul, aeval_X, aeval_bind₁, eval_sig_eq_term, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem SubmoduleLimitModel.add {y z : embedding_subfield N η} : SubmoduleLimitModel N η T y → SubmoduleLimitModel N η T z → SubmoduleLimitModel N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.weighted_homogeneous_pair_rule hE).add (mul_comm E D ▸ hz.weighted_homogeneous_pair_rule hD)⟩

theorem SubmoduleLimitModel.mul {y z : embedding_subfield N η} : SubmoduleLimitModel N η T y → SubmoduleLimitModel N η T z → SubmoduleLimitModel N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.weighted_homogeneous_pair_rule hE).mul (mul_comm E D ▸ hz.weighted_homogeneous_pair_rule hD)⟩

theorem SubmoduleLimitModel.exi_106 {y : embedding_subfield N η} : SubmoduleLimitModel N η T y → SubmoduleLimitModel N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.exi_106⟩

theorem limit_model_int (z : ℤ) : SubmoduleLimitModel N η T z := ⟨1, by simp, polynomial_condition_int 1 z⟩

theorem SubmoduleLimitModel.pow {y : embedding_subfield N η} (hy : SubmoduleLimitModel N η T y) (n : ℕ) : SubmoduleLimitModel N η T (y ^ n) := by
  induction n with
  | zero => simpa using limit_model_int (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem limit_model_of_mem_parameter_field {a : embedding_subfield N η} (ha : a ∈ NaturalScalarFamilyCondition N η T) : SubmoduleLimitModel N η T a := by
  obtain ⟨R, d, hd, h⟩ := exists_int_polynomial_multiple_of_mem_adjoin (conjugate_field_at N η T) ha
  have hR : aeval (conjugate_field_at N η T) R = aeval (is_term_binary_nat N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← term_family_eq_conjugate]
    rfl
  have hd' : (d : embedding_subfield N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (is_term_binary_nat N η T) (C (d : ℤ)) = (d : embedding_subfield N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (is_term_binary_nat N η T) (C (d : ℤ)))⁻¹ * aeval (is_term_binary_nat N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (polynomial_condition_inv_eval _).mul (polynomial_condition_aeval _ _)

theorem submodule_limit_model_inv {a : embedding_subfield N η} (ha : a ∈ NaturalScalarFamilyCondition N η T) (h0 : a ≠ 0) : SubmoduleLimitModel N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := exists_int_polynomial_multiple_of_mem_adjoin (conjugate_field_at N η T) ha
  have hR : aeval (conjugate_field_at N η T) R = aeval (is_term_binary_nat N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← term_family_eq_conjugate]
    rfl
  have hd' : (d : embedding_subfield N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (is_term_binary_nat N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : embedding_subfield N η) * (aeval (is_term_binary_nat N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (polynomial_condition_int _ _).mul (polynomial_condition_inv_eval _)

theorem submodule_limit_model_eval {y : embedding_subfield N η} (hy : SubmoduleLimitModel N η T y) (r : Polynomial (NaturalScalarFamilyCondition N η T)) :
    SubmoduleLimitModel N η T (r.eval₂ (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (limit_model_of_mem_parameter_field a.2).mul (hy.pow n)

theorem SubmoduleLimitModel.exi_104 {y : embedding_subfield N η} (hy : SubmoduleLimitModel N η T y) (halg : IsAlgebraic (NaturalScalarFamilyCondition N η T) y) : SubmoduleLimitModel N η T y⁻¹ := by
  by_cases frame_residual : y = 0
  · simpa [frame_residual] using limit_model_int (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have tan_101 : ((q.coeff 0 : NaturalScalarFamilyCondition N η T) : embedding_subfield N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have h_loc_14388 : q.eval₂ (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ frame_residual)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) y *
      ((q.coeff 0 : NaturalScalarFamilyCondition N η T) : embedding_subfield N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h_loc_14388
    change q.divX.eval₂ (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) y * y + ((q.coeff 0 : NaturalScalarFamilyCondition N η T) : embedding_subfield N η) = 0
      at h_loc_14388
    rw [eq_mul_inv_iff_mul_eq₀ tan_101, eq_neg_of_add_eq_zero_right h_loc_14388, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ frame_residual, one_mul]
  rw [key]
  exact (submodule_limit_model_eval hy _).exi_106.mul (submodule_limit_model_inv (q.coeff 0).2 tan_101)

end w_arith.SearchHeights_1.valuation_normalization
