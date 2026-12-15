module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.SumLogPlaceBound_M43910

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

omit [IsGalois ℚ L] in
theorem galois_prime_weight_nonneg_2 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ galois_prime_weight L c' P := by
  unfold galois_prime_weight
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem galois_prime_weight_le_one (c' : L ≃ₐ[ℚ] L) (P : ℕ) : galois_prime_weight L c' P ≤ 1 := by
  unfold galois_prime_weight
  split_ifs
  · by_cases hb : Nat.card {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} = 0
    · rw [hb, Nat.cast_zero, div_zero]
      exact zero_le_one
    · have := Nat.finite_of_card_ne_zero hb
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun (y : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c' P'}) =>
          (⟨y.1, y.2.1⟩ : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)}))
        (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
  · exact zero_le_one

theorem galois_log_weight_bound (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) :
    ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.sum_log_place_bound (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', galois_prime_weight L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.base_prime.pos
  have h_le_2254 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', galois_prime_weight L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have h_le_110 : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', galois_prime_weight L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', galois_prime_weight L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (galois_prime_weight_le_one c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have h_loc_544 : 0 ≤ ∑ c', galois_prime_weight L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (galois_prime_weight_nonneg_2 c' P) hinv
        exact mul_le_mul h_le_110 hsum h_loc_544 h_le_2254
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg h_le_2254 (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg h_le_2254 hG)
    _ = _ := by ring

theorem growth_length_estimate (G e x n a₀ exists_uniform_length_of_degree_growth : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ 2 * x) (hlo_200 : 0 ≤ exists_uniform_length_of_degree_growth)
    (hl : exists_uniform_length_of_degree_growth ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have h_loc_2588 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have level_ne_one : 1 + exists_uniform_length_of_degree_growth ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl level_ne_one (by linarith) (by positivity)
    calc G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) = G * (exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have h_ne_zero_861 : 0 ≤ G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) := mul_nonneg (mul_nonneg hG hlo_200) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have hlo_118 : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) hlo_118
  have h_loc_11960 : G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx h_loc_2588.le (mul_nonneg hlo_118 (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have h_le_2389 : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have product_index_transfer : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ h_le_2389 (by positivity)
  have h_loc_6051 : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * exists_uniform_length_of_degree_growth * (1 + exists_uniform_length_of_degree_growth) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right h_loc_11960 hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC h_loc_6051
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := product_index_transfer

theorem local_auxiliary_scale_bound (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (hx : 2 ≤ GeneratedFunctionAlgebra.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (R.L' p).measure_scale_2 ((R.L' p).preserves_product_and_polynomial - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).arithmetic_measure_constant + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos (by linarith [R.number_field_measure_eq]) _) R.scale_pow_le_height
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := mul_pos hh hx0
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have h_lt_117 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have h_le_110 : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have h_loc_2841 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.relation_term_weight
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have h_loc_1212 : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.one_le_initial_index; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) h_loc_1212]
  have h_loc_15030 : E.m₁ = ⌈Real.log (E.P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ := R.prime_scale_eq_ceil p.1 p.2
  have h_loc_23461 : Real.log (E.P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30) ≤ E.m₁ := by
    rw [h_loc_15030]; exact Nat.le_ceil _
  have hxa : 0 < GeneratedFunctionAlgebra.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have h_loc_23057 : (E.N₁ : ℝ) * E.g.η ≤ GeneratedFunctionAlgebra.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff h_loc_1212.ne', ← h_loc_2841]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ h_loc_1212]
    calc Real.log (E.P : ℝ) = (GeneratedFunctionAlgebra.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30)) := by
          field_simp
      _ ≤ (GeneratedFunctionAlgebra.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left h_loc_23461 (inv_nonneg.mpr hxa.le)
  have hlen : E.arithmetic_measure_constant ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.arithmetic_measure_constant := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ GeneratedFunctionAlgebra.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * GeneratedFunctionAlgebra.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ GeneratedFunctionAlgebra.x ^ (a + 3) by linarith)
    linarith
  have height_bound_prod : (((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.arithmetic_measure_constant ≤ 3 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
    calc (((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.arithmetic_measure_constant ≤ (3 * GeneratedFunctionAlgebra.x ^ (a + 3)) * GeneratedFunctionAlgebra.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans h_loc_23057) hlen0 (by positivity)
      _ = 3 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have h_loc_18638 : E.N₁ = ⌈GeneratedFunctionAlgebra.x ^ (2 * (a + 30))⌉₊ := R.local_parameter_eq_ceil_pow p.1 p.2
  have h_le_3462 : GeneratedFunctionAlgebra.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [h_loc_18638]; exact Nat.le_ceil _
  have h_loc_20446 : GeneratedFunctionAlgebra.x ^ (28 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_loc_18955 : GeneratedFunctionAlgebra.x ^ (28 : ℝ) = GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have mem_base_of_mem_dvr_localizations : 1 ≤ GeneratedFunctionAlgebra.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * GeneratedFunctionAlgebra.x ^ (27 : ℝ) ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have h_loc_17989 : GeneratedFunctionAlgebra.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * GeneratedFunctionAlgebra.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * GeneratedFunctionAlgebra.x ^ (27 : ℝ) ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℝ) := h2t
        _ = GeneratedFunctionAlgebra.x ^ (28 : ℝ) := h_loc_18955.symm
        _ ≤ GeneratedFunctionAlgebra.x ^ (2 * (a + 30)) := h_loc_20446
        _ ≤ E.N₁ := h_le_3462
    generalize GeneratedFunctionAlgebra.x ^ (27 : ℝ) = t at h3 mem_base_of_mem_dvr_localizations ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h_loc_17989
  have hF : (((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.arithmetic_measure_constant := mul_nonneg (by positivity) hlen0
    linarith
  have hei_109 : E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) ≤ 3 * GeneratedFunctionAlgebra.a₀ := by
    have h1 : R.β * Real.exp ((((E.preserves_product_and_polynomial : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x :=
      R.prime_exp_bound p.1 p.2
    have h2 : E.g.β = R.β := R.place_beta_eq p.1 p.2
    have h_loc_20176 : E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) = E.g.β * Real.exp (((E.preserves_product_and_polynomial - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (((E.preserves_product_and_polynomial - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.preserves_product_and_polynomial : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.first_index_le]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have h_le_4474 : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.mul_eta_le (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr h_le_4474
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have h_loc_12293 : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
    rw [h_loc_20176, parabolic_lie_automorphism_exp_of_nilpotent_ad, h2, h_loc_12293, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) / E.P *
        ((((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (3 * GeneratedFunctionAlgebra.a₀) / E.P * (4 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) h_lt_117.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hei_109 hK) h_lt_117.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) := by
        ring

theorem sum_log_place_weight_bound (β₀ A a : ℝ) (K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (R.L' p).measure_scale_2 ((R.L' p).preserves_product_and_polynomial - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).arithmetic_measure_constant + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        GeneratedFunctionAlgebra.a₀ / (3 * Real.sqrt GeneratedFunctionAlgebra.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro GeneratedFunctionAlgebra R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with h_arg_13085
  have hx2 : 2 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos (by linarith [R.number_field_measure_eq]) _) R.scale_pow_le_height
  have ha₀ : 0 ≤ GeneratedFunctionAlgebra.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x := by
    have h1 : GeneratedFunctionAlgebra.sc.n = ⌈GeneratedFunctionAlgebra.x⌉₊ := GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_le_7927 : (R.q₀ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ e := by
    refine R.modulus_le_two_mul_pow.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.height_constant_le
    rw [h_arg_13085]
    nlinarith
  have tan_101 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
  have h_loc_3603 : Real.log R.q₀ ≤ (1 + e) * GeneratedFunctionAlgebra.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * GeneratedFunctionAlgebra.x ^ e) := Real.log_le_log (by linarith) h_le_7927
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log GeneratedFunctionAlgebra.x ≤ e * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have h_le_912 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_le_8833 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.base_prime.pos)
  have h_loc_24034 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * GeneratedFunctionAlgebra.x := by
    rw [h_le_912]
    nlinarith
  have h_loc_8971 : GeneratedFunctionAlgebra.x ^ (-27 : ℝ) = (GeneratedFunctionAlgebra.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have analytic_geometry : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
    have : 0 ≤ GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (R.L' p).measure_scale_2 ((R.L' p).preserves_product_and_polynomial - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).arithmetic_measure_constant + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (local_auxiliary_scale_bound R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (galois_log_weight_bound R) analytic_geometry
    _ ≤ GeneratedFunctionAlgebra.a₀ / (3 * Real.sqrt GeneratedFunctionAlgebra.x) := by
        rw [h_loc_8971]
        exact growth_length_estimate _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn h_le_8833 h_loc_24034 ha₀

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
