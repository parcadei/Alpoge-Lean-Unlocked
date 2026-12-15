module
public import P.AdmissibleMultiIndex_M34581
public import P.LogHeightEqSumOfUnitsOutside_M19130
public import P.LogProductFormulaFiniteSupport_M36917
public import P.DetDiagonalAddRankOne_M32015
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section fueter_polya_assertion

variable {R : Type} [CommRing R]

private def valuation_monomial_lt_comparison (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def augmented_coordinate_entry (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem coordinate_monomial_zero (x : Fin n → R) : valuation_monomial_lt_comparison x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem augmented_coordinate_middle (x : Fin n → R) (i : Fin n) :
    valuation_monomial_lt_comparison x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem monomial_coordinate_last (x : Fin n → R) : valuation_monomial_lt_comparison x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem augmented_entry_first (s : Fin n) : augmented_coordinate_entry (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem augmented_entry_middle (s i : Fin n) :
    augmented_coordinate_entry (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem augmented_entry_last (s : Fin n) : augmented_coordinate_entry (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem middle_ne_last (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem zero_ne_last : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem fin_cases_endpoints {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem map_augmented_coordinate {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (valuation_monomial_lt_comparison y j) = valuation_monomial_lt_comparison (f ∘ y) j := by
  induction j using fin_cases_endpoints <;> simp [map_sum]

end fueter_polya_assertion

private def augmented_coordinate_polynomial (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  valuation_monomial_lt_comparison fun i => X (.inl i)

private theorem aeval_valuation_monomial {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (augmented_coordinate_polynomial n j) = valuation_monomial_lt_comparison x j := by
  rw [augmented_coordinate_polynomial, ← AlgHom.coe_toRingHom, map_augmented_coordinate]
  congr 1
  funext i
  simp

private theorem augmented_coordinate_partial_derivative {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (augmented_coordinate_polynomial n j)) =
      augmented_coordinate_entry s j := by
  unfold augmented_coordinate_polynomial
  induction j using fin_cases_endpoints <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def valuation_comparison_of_linear_forms (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def augmented_matrix_entry_1 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  augmented_coordinate_entry s k.1 / valuation_monomial_lt_comparison x k.1 - augmented_coordinate_entry s k.2 / valuation_monomial_lt_comparison x k.2

private theorem signed_coordinate_minor (x : Fin n → F) (hx : ∀ j, valuation_monomial_lt_comparison x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => augmented_matrix_entry_1 x s (valuation_comparison_of_linear_forms o c)).det * ∏ j, valuation_monomial_lt_comparison x j =
      (if o = Fin.last _ then 1 else -1) * valuation_monomial_lt_comparison x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, valuation_monomial_lt_comparison x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have h_le_5311 : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have h_le_5584 : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using fin_cases_endpoints with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false zero_ne_last)]
    have hM : (Matrix.of fun s c => augmented_matrix_entry_1 x s (valuation_comparison_of_linear_forms 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [augmented_matrix_entry_1, valuation_comparison_of_linear_forms, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := PolynomialFieldExtensions.det_diagonal_add_rank_one n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, coordinate_monomial_zero]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => augmented_matrix_entry_1 x s (valuation_comparison_of_linear_forms i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [augmented_matrix_entry_1, valuation_comparison_of_linear_forms, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := PolynomialFieldExtensions.det_diagonal_add_rank_one n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, augmented_coordinate_middle]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (middle_ne_last i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => augmented_matrix_entry_1 x s (valuation_comparison_of_linear_forms (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [augmented_matrix_entry_1, valuation_comparison_of_linear_forms, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := PolynomialFieldExtensions.det_diagonal_add_rank_one n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, monomial_coordinate_last, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem degree_coeff_bound_variable {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded_1 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem bounded_one_add_sum_vars {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : Bounded_1 g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_monomial_le _ _
    change exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height _ ≤ _
    calc exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (1 : MvPolynomial σ ℤ) +
            ∑ i, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (X (f i) : MvPolynomial σ ℤ) :=
          (exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_add_le _ _).trans (Nat.add_le_add_left (exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_sum_le_2 _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_one]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem augmented_polynomial_bounded {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    Bounded_1 g (augmented_coordinate_polynomial n j) := by
  unfold augmented_coordinate_polynomial
  induction j using fin_cases_endpoints with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using degree_coeff_bound_variable (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := bounded_one_add_sum_vars (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [monomial_coordinate_last]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height _ ≤ _
    rw [exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_neg]
    exact hb.2

private theorem exceptional_of_augmented_zero {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : valuation_monomial_lt_comparison x j = 0) : Exceptional_1 e x := by
  revert hj
  induction j using fin_cases_endpoints with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, degree_coeff_bound_variable (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, bounded_one_add_sum_vars id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [monomial_coordinate_last, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem add_two_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem prime_window_dominates_doubling {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b ≤ G b := by
  have := add_two_sq_le_window hG b
  nlinarith

private theorem sq_add_le_window_iterate {G : ℕ → ℕ} (hG : Num_100 G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := lt_prime_power_window hG (g + d)
  have h2 := add_two_sq_le_window hG (G (g + d))
  nlinarith

private theorem iterate_le_lift_1 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (lt_prime_power_window hL.1 b).le) hk) b).trans (hL.2 b)

private theorem height_comparison_of_linear_bounds {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def tangent_minor_cross_identity (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  valuation_monomial_lt_comparison x k.1 / valuation_monomial_lt_comparison x k.2

private def augmented_matrix_entry (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (augmented_coordinate_entry s k.1 - augmented_coordinate_entry s k.2 * tangent_minor_cross_identity x k) / valuation_monomial_lt_comparison x k.2

private theorem coordinate_minor_det (x : Fin n → F) (hx : ∀ j, valuation_monomial_lt_comparison x j ≠ 0) (o : Fin (n + 2)) :
    coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms o) =
      (Matrix.of fun s c => augmented_matrix_entry_1 x s (valuation_comparison_of_linear_forms o c)).det := by
  unfold coordinate_minor
  congr 1
  ext s c
  have h1 := hx (valuation_comparison_of_linear_forms o c).1
  have h2 := hx (valuation_comparison_of_linear_forms o c).2
  simp only [Matrix.of_apply, augmented_matrix_entry, tangent_minor_cross_identity, augmented_matrix_entry_1]
  field_simp

private theorem log_abs_coordinate_minor (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, valuation_monomial_lt_comparison x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms o))) =
      Real.log (abv (valuation_monomial_lt_comparison x o)) - ∑ j, Real.log (abv (valuation_monomial_lt_comparison x j)) := by
  have h := congrArg abv (signed_coordinate_minor x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (valuation_monomial_lt_comparison x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have blo_104 : abv (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms o)) =
      abv (valuation_monomial_lt_comparison x o) / ∏ j, abv (valuation_monomial_lt_comparison x j) := by
    rw [coordinate_minor_det x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [blo_104, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def exists_derivation_value_of_ne_zero (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (valuation_monomial_lt_comparison x j)).choose

private theorem exists_max_augmented_coordinate (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (valuation_monomial_lt_comparison x j)) = f (valuation_monomial_lt_comparison x (exists_derivation_value_of_ne_zero x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (valuation_monomial_lt_comparison x j)).choose_spec)
    (le_ciSup (f := fun j => f (valuation_monomial_lt_comparison x j)) (Finite.bddAbove_range _) (exists_derivation_value_of_ne_zero x f))

end Frames

section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_ne_one_cases (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (valuation_monomial_lt_comparison x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using fin_cases_endpoints with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [monomial_coordinate_last, map_neg_eq_map, h])

private theorem tangent_minor_coordinate_identity (x : Fin n → F) (hx : ∀ j, valuation_monomial_lt_comparison x j ≠ 0) :
    logHeight (valuation_monomial_lt_comparison x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          AffineRatioCover.log_residue_norm w ≤
      adelic_height (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x)) (fun I s => tangent_minor_cross_identity x (I s))
        (fun v => valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x v)) (fun w => valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x w)) := by
  classical
  obtain ⟨T, hT⟩ := ValuationIntegralityCriterion.NumberFieldMatrices.exists_finite_exceptional_places (valuation_monomial_lt_comparison x)
  have hunit : ∀ w ∉ T, ∀ j, w (valuation_monomial_lt_comparison x j) = 1 := fun w hw j => hT w hw j (hx j)
  have h_lt_451 : ∀ (v : InfinitePlace F) o,
      Real.log (v (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms o))) =
        Real.log (v (valuation_monomial_lt_comparison x o)) - ∑ j, Real.log (v (valuation_monomial_lt_comparison x j)) :=
    fun v o => log_abs_coordinate_minor v.1 x hx o
  have h_lt_806 : ∀ (w : FinitePlace F) o,
      Real.log (w (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms o))) =
        Real.log (w (valuation_monomial_lt_comparison x o)) - ∑ j, Real.log (w (valuation_monomial_lt_comparison x j)) :=
    fun w o => log_abs_coordinate_minor w.1 x hx o
  have height_bound_prod : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (valuation_monomial_lt_comparison x j)) +
      ∑ w ∈ T, Real.log (w (valuation_monomial_lt_comparison x j)) = 0 :=
    fun j => has_negligible_height.log_product_formula_finite_support _ (hx j) T fun w hw => hunit w hw j
  have h_loc_1634 : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra h_mem_1890
    rcases hw with h | ⟨i, h⟩
    · have := hunit w h_mem_1890 (Fin.last _)
      rw [monomial_coordinate_last, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w h_mem_1890 i.castSucc.succ)
  have h_loc_24408 : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      AffineRatioCover.log_residue_norm w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then AffineRatioCover.log_residue_norm w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨h_loc_1634 w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (valuation_monomial_lt_comparison x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x v)))) +
      ∑ w ∈ T, Real.log (w (coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (valuation_monomial_lt_comparison x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (valuation_monomial_lt_comparison x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (valuation_monomial_lt_comparison x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (valuation_monomial_lt_comparison x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (valuation_monomial_lt_comparison x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (valuation_monomial_lt_comparison x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => height_bound_prod j
    rw [ValuationIntegralityCriterion.NumberFieldMatrices.log_height_eq_sum_of_units_outside (valuation_monomial_lt_comparison x) 0 (coordinate_monomial_zero x) T hT]
    simp only [h_lt_451, h_lt_806, mul_sub, Finset.sum_sub_distrib, exists_max_augmented_coordinate]
    linarith
  unfold adelic_height
  rw [h_loc_24408, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [tangent_minor_cross_identity, map_div₀] at hs
        by_cases ha : w (valuation_monomial_lt_comparison x (valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x w) s).1) = 1
        · refine absurd (finite_place_ne_one_cases x w (j := (valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (finite_place_ne_one_cases x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra h_mem_1890
    apply hw
    have hnot : ¬∃ s, w (tangent_minor_cross_identity x (valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [tangent_minor_cross_identity, map_div₀, hunit w h_mem_1890, div_one]
    simp only [h_lt_806, hunit w h_mem_1890, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end MarkedSubalgebraFamily

theorem exponent_growth_of_polynomial_lift_1 : exponent_growth_of_polynomial_lift := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := iterate_le_lift_1 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, valuation_monomial_lt_comparison x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := lt_prime_power_window hL.1 g
    have h2 := lt_prime_power_window hL.1 (G g)
    have h3 := lt_prime_power_window hL.1 (G (G g))
    exact Or.inl (exceptional_of_augmented_zero (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have noe_100 : ∀ j, Bounded_1 ((g + 3) ^ 2)
      (augmented_coordinate_polynomial n j) :=
    augmented_polynomial_bounded (by nlinarith)
  have htan : Tangent_1 (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (augmented_coordinate_polynomial n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (augmented_coordinate_polynomial n k.2) * tangent_minor_cross_identity x k =
          aeval (Sum.elim x Empty.elim) (augmented_coordinate_polynomial n k.1) := by
    intro k
    rw [aeval_valuation_monomial, aeval_valuation_monomial]
    have := hz k.2
    exact ⟨this, by rw [tangent_minor_cross_identity]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (augmented_coordinate_polynomial n k.2) *
          augmented_matrix_entry x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (augmented_coordinate_polynomial n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (augmented_coordinate_polynomial n k.2)) * tangent_minor_cross_identity x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, augmented_coordinate_partial_derivative, aeval_valuation_monomial]
    have := hz k.2
    unfold augmented_matrix_entry
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => augmented_coordinate_polynomial n k.1)
      (fun k => augmented_coordinate_polynomial n k.2) hcard
      (fun i => i.elim) (fun k => ⟨noe_100 k.1, noe_100 k.2⟩) F (Sum.elim x Empty.elim) _ (tangent_minor_cross_identity x)
      (augmented_matrix_entry x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using sq_add_le_window_iterate hL.1 g 0
    exact Or.inl (exceptional_mono_1 ((hL.1.1         h1).trans hg3) hE)
  right
  have blo_104 : ∀ o, coordinate_minor (tangent_minor_cross_identity x) (augmented_matrix_entry x) (valuation_comparison_of_linear_forms o) ≠ 0 := fun o h => by
    have := signed_coordinate_minor x hz o
    rw [← coordinate_minor_det x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x v)) (fun w => valuation_comparison_of_linear_forms (exists_derivation_value_of_ne_zero x w)) (fun _ => blo_104 _)
    (fun _ => blo_104 _)
  have h_loc_19150 : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (valuation_monomial_lt_comparison x) := by
    have : valuation_monomial_lt_comparison x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have h_loc_24408 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      AffineRatioCover.log_residue_norm w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := height_comparison_of_linear_bounds
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AffineRatioCover.log_residue_norm w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [tangent_minor_coordinate_identity x hz])
  have differential_eq : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (sq_add_le_window_iterate hL.1 g (finrank ℚ F))
    have h2 := prime_window_dominates_doubling hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      iterate_le_lift_1 hL (k := 4) (by norm_num) _
    omega
  have hle_102 : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast differential_eq
  unfold faltings_coset_bound
  nlinarith [mul_le_mul_of_nonneg_right hle_102 hD]

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
