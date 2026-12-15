import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

theorem exists_integer_polynomial_bound {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, Bounded_1 h c := by
  refine ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, ?_⟩
  unfold Bounded_1
  refine ⟨by omega, le_trans ?_ Nat.lt_two_pow_self.le⟩
  omega

theorem exists_int_polynomial_map_eq_nonzero_int_mul {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ (c : MvPolynomial σ ℤ) (b : ℤ), b ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P := by
  classical
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) (P.support.image P.coeff)
  have h : ∀ a, ∃ z : ℤ, (z : ℚ) = ((b : ℤ) : ℚ) * P.coeff a := fun a => by
    by_cases ha : a ∈ P.support
    · obtain ⟨z, hz⟩ := hb _ (Finset.mem_image_of_mem _ ha)
      exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
    · exact ⟨0, by simp [MvPolynomial.notMem_support_iff.mp ha]⟩
  choose f hf using h
  refine ⟨∑ a ∈ P.support, monomial a (f a), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, hf a]

theorem aeval_int_mem_valuation_subring {K : Type} [Field K] {σ : Type} (O : ValuationSubring K)
    (z : σ → K) (hz : ∀ j, z j ∈ O) (p : MvPolynomial σ ℤ) : aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

theorem derivation_aeval_int_1 {K : Type} [Field K] [CharZero K] {σ : Type} [Fintype σ]
    [DecidableEq σ] (D : Derivation ℚ K K) (z : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval z p) = ∑ j, aeval z (pderiv j p) * D (z j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∀ j, aeval z (pderiv j (p * X i)) * D (z j) =
        aeval z p * (if i = j then D (z j) else 0) + z i * (aeval z (pderiv j p) * D (z j)) := by
      intro j
      by_cases h : i = j
      · subst h
        simp only [Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, map_add,
          map_mul, aeval_X, map_one, ↓reduceIte]
        ring
      · simp only [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne h, smul_eq_mul, map_add,
          map_mul, aeval_X, map_zero, h, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, D.leibniz, hp, smul_eq_mul, smul_eq_mul]

theorem derivation_of_valuation_comparison {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (E : Derivation ℚ K K) (hE : ∀ z ∈ O, E z ∈ O) (x y : K) (hy0 : y ≠ 0)
    (hy : O.valuation y < 1) (hxy : O.valuation x ≤ O.valuation y) (h_loc_14112 : E y = 0)
    (h_loc_4299 : O.valuation (E x) = 1) : False := by
  have wed_100 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hmem : x / y ∈ O := by
    apply O.mem_of_valuation_le_one
    rw [map_div₀]
    exact div_le_one_of_le₀ hxy zero_le
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy0).symm
  have h : E x = y * E (x / y) := by
    conv_lhs => rw [hx]
    rw [E.leibniz, h_loc_14112, smul_zero, zero_add, smul_eq_mul]
  have h1 : O.valuation (E x) ≤ O.valuation y := by
    rw [h, map_mul]
    exact mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (hE _ hmem))
  rw [h_loc_4299] at h1
  exact absurd hy (not_lt.2 h1)

theorem valuation_integrality_criterion_1 : integral_valuation_extension_6 := by
  intro h_mem_130 K _ _ O n u D h_arg_7667 h_loc_16134 hO hD
  classical
  have tangent_size_one_of_height_axioms : ∀ q : ℚ, q ≠ 0 → O.valuation (q : K) = 1 := by
    intro q hq
    have h1 := (O.valuation_le_one_iff (q : K)).2 (hO.1 q)
    have h2 := (O.valuation_le_one_iff ((q⁻¹ : ℚ) : K)).2 (hO.1 q⁻¹)
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = O.valuation ((q : K) * ((q⁻¹ : ℚ) : K)) := by
          rw [← Rat.cast_mul, mul_inv_cancel₀ hq, Rat.cast_one, map_one]
      _ = O.valuation (q : K) * O.valuation ((q⁻¹ : ℚ) : K) := map_mul _ _ _
      _ ≤ O.valuation (q : K) := mul_le_of_le_one_right zero_le h2
  have hconv : ∀ {m : ℕ} (z : Fin m → K) (c : MvPolynomial (Fin m) ℤ) (b : ℤ)
      (P : MvPolynomial (Fin m) ℚ), b ≠ 0 →
      MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P →
      O.valuation (aeval z c) = O.valuation (aeval z P) := by
    intro m z c b P hb hc
    rw [← MvPolynomial.aeval_map_algebraMap ℚ z c, algebraMap_int_eq, hc, map_mul, aeval_C,
      map_mul]
    have : O.valuation (algebraMap ℚ K (b : ℚ)) = 1 := tangent_size_one_of_height_axioms _ (by exact_mod_cast hb)
    rw [this, one_mul]
  have hc0 : ∀ {m : ℕ} (c : MvPolynomial (Fin m) ℤ) (b : ℤ) (P : MvPolynomial (Fin m) ℚ),
      b ≠ 0 → MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P → P ≠ 0 → c ≠ 0 := by
    intro m c b P hb hc hP h0
    rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hc
    rcases hc with hc | hc
    · exact hb (by exact_mod_cast hc)
    · exact hP hc
  by_cases szp_100 : ∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → O.valuation (aeval u c) = 1
  · refine ⟨Fin.castLE (Nat.sub_le n 1), fun P hP => ?_⟩
    obtain ⟨c, b, hb, hc⟩ := exists_int_polynomial_map_eq_nonzero_int_mul P
    have h := szp_100 (rename (Fin.castLE (Nat.sub_le n 1)) c) (by
      rw [Ne, ← map_zero (rename (Fin.castLE (Nat.sub_le n 1)) (R := ℤ)),
        (rename_injective _ (Fin.castLE_injective _)).eq_iff]
      exact hc0 c b P hb hc hP)
    rw [aeval_rename, hconv _ c b P hb hc] at h
    exact h
  push Not at szp_100
  obtain ⟨c, h_loc_1941, hc1⟩ := szp_100
  have h_lt_197 : O.valuation (aeval u c) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_int_mem_valuation_subring O u hO.2 c)) hc1
  obtain ⟨h, hh⟩ := exists_integer_polynomial_bound c
  obtain ⟨p, i, -, -, hp, hpi⟩ := h_mem_130 K O n h u c hO h_loc_1941 hh h_lt_197
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨i.succAbove, fun P hP => ?_⟩
  by_contra eva_108
  set z : Fin m → K := u ∘ i.succAbove with hz
  have h_mem_1253 : rationals_and_tuple_mem_valuation_subring O z := ⟨hO.1, fun j => hO.2 _⟩
  obtain ⟨c', b', hb', hc'⟩ := exists_int_polynomial_map_eq_nonzero_int_mul P
  have hle : O.valuation (aeval z c') ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aeval_int_mem_valuation_subring O z h_mem_1253.2 c')
  have h_lt_430 : O.valuation (aeval z c') < 1 :=
    lt_of_le_of_ne hle (by rw [hconv z c' b' P hb' hc']; exact eva_108)
  obtain ⟨h', hh'⟩ := exists_integer_polynomial_bound c'
  obtain ⟨q, k, -, -, hq, h_ne_zero_1187⟩ := h_mem_130 K O m h' z c' h_mem_1253 (hc0 c' b' P hb' hc' hP) hh' h_lt_430
  have h_loc_2780 : ∀ a b, D a (u b) = if a = b then 1 else 0 := h_loc_16134
  have h_loc_25088 : D i (aeval u p) = aeval u (pderiv i p) := by
    rw [derivation_aeval_int_1]
    simp [h_loc_2780]
  have h_loc_15587 : D i (aeval z q) = 0 := by
    rw [derivation_aeval_int_1]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hz, h_loc_2780, (Fin.succAbove_ne i j).symm]
  have h_loc_9395 : D (i.succAbove k) (aeval z q) = aeval z (pderiv k q) := by
    rw [derivation_aeval_int_1]
    simp [hz, h_loc_2780, Fin.succAbove_right_injective.eq_iff]
  have h_ne_zero_392 : D i (aeval u p) ≠ 0 := by
    intro h0
    rw [← h_loc_25088, h0, map_zero] at hpi
    exact zero_ne_one hpi
  have hx0 : aeval u p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_ne_zero_392
    exact h_ne_zero_392 rfl
  have hy0 : aeval z q ≠ 0 := by
    intro h0
    rw [← h_loc_9395, h0, map_zero, map_zero] at h_ne_zero_1187
    exact zero_ne_one h_ne_zero_1187
  rcases le_total (O.valuation (aeval u p)) (O.valuation (aeval z q)) with hxy | hyx
  · exact derivation_of_valuation_comparison O (D i) (hD i) _ _ hy0 hq hxy h_loc_15587 (by rw [h_loc_25088]; exact hpi)
  · set r := D (i.succAbove k) (aeval u p) / D i (aeval u p) with h_arg_1849
    have hr : r ∈ O := by
      apply O.mem_of_valuation_le_one
      rw [h_arg_1849, map_div₀, h_loc_25088, hpi, div_one]
      exact (O.valuation_le_one_iff _).2 (hD _ _ (aeval_int_mem_valuation_subring O u hO.2 p))
    refine derivation_of_valuation_comparison O (D (i.succAbove k) - r • D i) ?_ _ _ hx0 hp hyx ?_ ?_
    · intro w hw
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      exact sub_mem (hD _ _ hw) (mul_mem hr (hD _ _ hw))
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_arg_1849, div_mul_cancel₀ _ h_ne_zero_392, sub_self]
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_loc_15587, mul_zero, sub_zero, h_loc_9395]
      exact h_ne_zero_1187

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
