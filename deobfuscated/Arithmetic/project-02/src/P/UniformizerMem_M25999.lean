import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

section h_arg_9042

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem uniformizer_mem {O : ValuationSubring K} {π : K} (hπ : uniformizer_condition O π) : π ∈ O :=
  (O.valuation_le_one_iff π).mp ((hπ.1.2 π).mpr le_rfl).le

theorem derivation_mul_div_mul_eq_add (D : Derivation L K K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_derivative_zpow (D : Derivation L K K) {a : K} (ha : a ≠ 0) (e : ℤ) :
    D (a ^ e) / a ^ e = e * (D a / a) := by
  have ten_101 : ∀ n : ℕ, D (a ^ n) / a ^ n = n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, derivation_mul_div_mul_eq_add D (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  rcases e with n | n
  · simpa using ten_101 n
  · have hb : a ^ (n + 1) ≠ 0 := pow_ne_zero _ ha
    have hinv : D (a ^ (n + 1))⁻¹ / (a ^ (n + 1))⁻¹ = -(D (a ^ (n + 1)) / a ^ (n + 1)) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    rw [zpow_negSucc, hinv, ten_101, Int.cast_negSucc]
    push_cast
    ring

theorem exists_uniformizer_zpow_mul_unit {O : ValuationSubring K} {π y : K} (hO : uniformizer_condition O π)
    (hy : y ≠ 0) : ∃ (e : ℤ) (u : K), u ≠ 0 ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ y = π ^ e * u := by
  obtain ⟨e, he⟩ := hO.2 y hy
  have hπ : π ≠ 0 := hO.1.1
  have hpe : π ^ e ≠ 0 := zpow_ne_zero e hπ
  have wed_100 : O.valuation (y / π ^ e) = 1 := by
    rw [map_div₀, map_zpow₀, he, div_self]
    exact zpow_ne_zero e ((Valuation.ne_zero_iff _).mpr hπ)
  refine ⟨e, y / π ^ e, div_ne_zero hy hpe, ?_, ?_, ?_⟩
  · exact (O.valuation_le_one_iff _).mp wed_100.le
  · rw [← O.valuation_le_one_iff, map_inv₀, wed_100, inv_one]
  · field_simp

theorem update_derivation_coordinate {O : ValuationSubring K} {n : ℕ} {D : Fin n → Derivation L K K}
    {z : Fin n → K} {i : Fin n} (hD : derivation_coordinate_condition D z) (hO : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hπ : uniformizer_condition O (z i)) {y : K} (hy : y ≠ 0) (a : Fin n) :
    Function.update (1 : Fin n → K) i (z i) a * (y⁻¹ * D a y) ∈ O := by
  obtain ⟨e, u, hu0, h_mem_540, h_arg_11761, rfl⟩ := exists_uniformizer_zpow_mul_unit hπ hy
  have hz : z i ≠ 0 := hπ.1.1
  have key : (z i ^ e * u)⁻¹ * D a (z i ^ e * u) = e * (D a (z i) / z i) + D a u * u⁻¹ := by
    rw [inv_mul_eq_div, derivation_mul_div_mul_eq_add _ (zpow_ne_zero _ hz) hu0,
      log_derivative_zpow _ hz, div_eq_mul_inv (D a u)]
  rw [key, hD.1 a i]
  rcases eq_or_ne a i with rfl | h
  · have h_mem_1253 : z a ∈ O := uniformizer_mem hπ
    simp only [Function.update_self, ↓reduceIte]
    have : z a * (e * (1 / z a) + D a u * u⁻¹) = (e : K) + z a * (D a u * u⁻¹) := by
      rw [mul_add]
      congr 1
      field_simp
    rw [this]
    exact add_mem (intCast_mem O e) (mul_mem h_mem_1253 (mul_mem (hO a u h_mem_540) h_arg_11761))
  · simp only [Function.update_of_ne h, Pi.one_apply, h, ↓reduceIte, zero_div, mul_zero, zero_add,
      one_mul]
    exact mul_mem (hO a u h_mem_540) h_arg_11761

theorem det_mem_valuation_subring {O : ValuationSubring K} {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (h : ∀ a b, M a b ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun a _ => h _ _) _

theorem integral_derivation_coordinate_bound {O : ValuationSubring K} {p : ℕ}
    {D : Fin (p + 1) → Derivation L K K} {z : Fin (p + 1) → K} {i : Fin (p + 1)}
    (hD : derivation_coordinate_condition D z) (hO : ∀ a, ∀ w ∈ O, D a w ∈ O) (hπ : uniformizer_condition O (z i)) (c0 r : K)
    (y : Fin p → K) (hy : ∀ j, y j ≠ 0)
    (h0 : ∀ a, Function.update (1 : Fin (p + 1) → K) i (z i) a * (c0 * D a r) ∈ O) :
    z i * ((c0 * ∏ j, (y j)⁻¹) * row_100 D (Fin.cons r y : Fin (p + 1) → K)) ∈ O := by
  have hs : ∏ a, Function.update (1 : Fin (p + 1) → K) i (z i) a = z i := by
    simp [Finset.prod_update_of_mem]
  have wed_100 : ∏ b, (Fin.cons c0 (fun j => (y j)⁻¹) : Fin (p + 1) → K) b = c0 * ∏ j, (y j)⁻¹ := by
    simp [Fin.prod_cons]
  have dif_105 : Matrix.det (Matrix.of fun a b =>
      Function.update (1 : Fin (p + 1) → K) i (z i) a *
        ((Fin.cons c0 (fun j => (y j)⁻¹) : Fin (p + 1) → K) b *
          D a ((Fin.cons r y : Fin (p + 1) → K) b))) =
      z i * ((c0 * ∏ j, (y j)⁻¹) * row_100 D (Fin.cons r y : Fin (p + 1) → K)) := by
    have h1 := Matrix.det_mul_column (Function.update (1 : Fin (p + 1) → K) i (z i))
      (Matrix.of fun a b => (Fin.cons c0 (fun j => (y j)⁻¹) : Fin (p + 1) → K) b *
        D a ((Fin.cons r y : Fin (p + 1) → K) b))
    have h2 := Matrix.det_mul_row (Fin.cons c0 (fun j => (y j)⁻¹) : Fin (p + 1) → K)
      (Matrix.of fun a b => D a ((Fin.cons r y : Fin (p + 1) → K) b))
    simp only [Matrix.of_apply] at h1 h2
    rw [h1, h2, hs, wed_100]
    rfl
  rw [← dif_105]
  refine det_mem_valuation_subring _ fun a b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa using h0 a
  · simpa using update_derivation_coordinate hD hO hπ (hy j) a

end h_arg_9042

theorem valuation_derivation_field_criterion : model_lifting_field_degree_bound := by
  intro hF L K _ _ _ _ p t O D z c y i hD hO hπ exh_100
  obtain ⟨t', g, y', hg, hω⟩ := exh_100
  have h_loc_346 : ∀ r, derivation_array_expression D c y r = derivation_array_expression D (fun a => g a / ∏ j, y' a j) y' r :=
    fun r => (hF L K p t D c y r).1 t' _ y' hω
  have h_mem_1253 : z i ∈ O := uniformizer_mem hπ
  have hz : z i ≠ 0 := hπ.1.1
  have key : ∀ a (c0 r : K),
      (∀ b, Function.update (1 : Fin (p + 1) → K) i (z i) b * (c0 * D b r) ∈ O) →
      z i * (c0 * ((g a / ∏ j, y' a j) * row_100 D (Fin.cons r (y' a) : Fin (p + 1) → K))) ∈ O := by
    intro a c0 r h0
    by_cases hy : ∀ j, y' a j ≠ 0
    · have hm := integral_derivation_coordinate_bound hD hO hπ c0 r (y' a) hy h0
      have e : g a / ∏ j, y' a j = g a * ∏ j, (y' a j)⁻¹ := by
        rw [div_eq_mul_inv, Finset.prod_inv_distrib]
      rw [e]
      convert mul_mem (hg a) hm using 1
      ring
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, div_zero, zero_mul, mul_zero, mul_zero]
      exact zero_mem O
  have hs : ∀ b, Function.update (1 : Fin (p + 1) → K) i (z i) b ∈ O := by
    intro b
    rcases eq_or_ne b i with rfl | h
    · simpa using h_mem_1253
    · simp [h]
  constructor
  · rw [h_loc_346]
    simp only [derivation_array_expression]
    refine sum_mem fun a _ => ?_
    have h0 : ∀ b, Function.update (1 : Fin (p + 1) → K) i (z i) b * ((z i)⁻¹ * D b (z i)) ∈ O := by
      intro b
      rw [hD.1 b i]
      rcases eq_or_ne b i with rfl | h
      · simp [hz]
      · simp [h]
    have hk := key a (z i)⁻¹ (z i) h0
    rwa [← mul_assoc, mul_inv_cancel₀ hz, one_mul] at hk
  · intro l
    rw [h_loc_346]
    simp only [derivation_array_expression]
    rw [Finset.mul_sum]
    refine sum_mem fun a _ => ?_
    have h0 : ∀ b, Function.update (1 : Fin (p + 1) → K) i (z i) b * (1 * D b (z l)) ∈ O := by
      intro b
      refine mul_mem (hs b) ?_
      rw [one_mul, hD.1 b l]
      split_ifs <;> simp
    simpa using key a 1 (z l) h0

end w_arith.uniform_bombieri_lang
