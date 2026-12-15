import P.IntegralMatrixWitness_M04338
import P.ExistsOfIndependentPowersAndDet_M28379

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)
private theorem pairing_log_height_bound (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      lie_hom_of_commutator y ≤ w_arith.derivation_finset_prod m + (2 * (d : ℝ) * (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + d) * number_field_log_bound
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := height_bound_with_error.is_adapted_family.exists_number_field_presentation_1 F d hd
  have hD : 1 ≤ number_field_log_bound F := height_bound_with_error.is_adapted_family.one_le_number_field_log_bound_1
  have hK : lie_hom_of_commutator θ ≤ (ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F := hT.log_height_le_of_place_bound
  have hΔ : w_arith.derivation_finset_prod Δ ≤ (ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F := hT.bound_trans
  have h_ne_zero_1160 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mul_eq_sum_support_product x, e2, hy]
    ring
  have h_ne_zero_829 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := NumberFieldIdeals_2.translated_norm_rank_bound y _ h_ne_zero_829
  rw [hd, NumberFieldIdeals_2.log_height_int_cast] at h1
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      lie_hom_of_commutator ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ w_arith.derivation_finset_prod Δ + w_arith.derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    intro a _
    have r1 := height_bound_with_error.is_adapted_family.modular_norm_add (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : w_arith.derivation_finset_prod (co x a % (Δ * m)) ≤ w_arith.derivation_finset_prod (Δ * m) := by
      apply height_bound_with_error.is_adapted_family.integer_product_bound_mono
      have hn := Int.emod_nonneg (co x a) h_ne_zero_1160
      have hl := Int.emod_lt (co x a) h_ne_zero_1160
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have add_le_mul_add_div := height_bound_with_error.is_adapted_family.integer_height_mul_le Δ m
    have mul_pow_add_sq_le := NumberFieldIdeals_2.height_pow_le_mul θ a
    have polynomial_comparison : (a : ℝ) * lie_hom_of_commutator θ ≤ d * lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (height_bound_with_error.is_adapted_family.integer_invariant_nonneg θ)
    linarith
  have hB : 0 ≤ w_arith.derivation_finset_prod Δ + w_arith.derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    have := height_bound_with_error.is_adapted_family.arithmetic_product_nonneg Δ; have := height_bound_with_error.is_adapted_family.arithmetic_product_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (height_bound_with_error.is_adapted_family.integer_invariant_nonneg θ)
    linarith
  have h2 := height_bound_with_error.is_adapted_family.height_sum_le_add_card Finset.univ _ hB h_loc_5629
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have exists_normalized_moment_derivative : ((d : ℝ) - 1) * w_arith.derivation_finset_prod Δ ≤ d * w_arith.derivation_finset_prod Δ := by nlinarith [height_bound_with_error.is_adapted_family.arithmetic_product_nonneg Δ]
  have h_loc_1026 : (d : ℝ) * w_arith.derivation_finset_prod Δ ≤ d * ((ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_loc_16294 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * ((ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_loc_20489 : (d : ℝ) ≤ d * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem pairing_degree_linear_bound (d k : ℕ) :
    ((d : ℝ) + 1) * (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d *
        (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + d) 0 + 3 ≤ 81 *
          (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [ArithmeticCoefficients.pairing_degree_bound]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem exists_uniform_number_field_bound_1 (indep : matrix_determinant_condition) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, lie_hom_of_commutator (y i) ≤ Y) → L + Y + C * number_field_log_bound F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * number_field_log_bound F ∧
          lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ lie_hom_of_commutator (v b i) ≤ 2 * Real.log w := by
  classical
  set ValuationPullbackBounds : ℝ := 2 * (d : ℝ) * (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + d with h_arg_6932
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (ArithmeticCoefficients.pairing_degree_bound d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with integral_finset
  set h_loc_2188 : ℝ := max ValuationPullbackBounds 0 with h_arg_885
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_loc_2188 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [integral_finset, hMk]
    exact pairing_degree_linear_bound d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_loc_2188 + 3 with hC
  set D : ℝ := number_field_log_bound F with h_arg_1973
  have hD : 1 ≤ D := height_bound_with_error.is_adapted_family.one_le_number_field_log_bound_1
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_7629 : 0 ≤ h_loc_2188 := le_max_right _ _
  have h_le_2641 : ValuationPullbackBounds ≤ h_loc_2188 := le_max_left _ _
  have h_le_7832 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [integral_finset]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_le_7027 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_loc_6911 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_loc_2188 * D + 3 * D := by
    rw [hC]; ring
  have h_loc_17268 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right first_period_eq hD
  have h_loc_20489 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right has_matrix_derivative_at_ratio hD
  have h_le_1012 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio hK0) (by linarith)
  have h_le_4054 : ValuationPullbackBounds * D ≤ h_loc_2188 * D := mul_le_mul_of_nonneg_right h_le_2641 (by linarith)
  have h_le_2354 : 0 ≤ h_loc_2188 * D := mul_nonneg h_le_7629 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have h_mem_1528 : 0 ≤ Y := (height_bound_with_error.is_adapted_family.integer_invariant_nonneg (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_loc_11357 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h_loc_18312 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_loc_20566 : lie_hom_of_commutator (w : 𝓞 F) = Real.log w := by
    have := NumberFieldIdeals_2.log_height_int_cast (F := F) (w : ℤ)
    rwa [Int.cast_natCast, height_bound_with_error.is_adapted_family.log_int_cast_nat hw1] at this
  have hle_124 : 0 ≤ Real.log w := Real.log_nonneg h_loc_11357
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with h_arg_4920
  rcases Nat.eq_zero_or_pos B with hB0 | h_lt_849
  ·
    have h_loc_6968 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases pri_105 : b = i
        · simp [pri_105]
        · simp [pri_105]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases pri_105 : b = i
        · rw [ite_eq_left pri_105, zero_mul, zero_add, mul_one, h_loc_20566]
          linarith
        · rw [ite_eq_right pri_105, zero_mul, zero_add, mul_zero, height_bound_with_error.is_adapted_family.lie_hom_map_zero]
          linarith
      · rw [height_bound_with_error.is_adapted_family.lie_hom_map_zero]
        linarith
      · by_cases pri_105 : b = i
        · rw [ite_eq_left pri_105, NumberFieldIdeals_2.translated_modular_norm_one]
          linarith
        · rw [ite_eq_right pri_105, height_bound_with_error.is_adapted_family.lie_hom_map_zero]
          linarith
  have hB1 : 1 ≤ B := h_lt_849
  have h_loc_22355 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_loc_22652 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_lt_159 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have h_le_7457 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr h_loc_22652
  obtain ⟨θ, f, Δ, co, hT⟩ := height_bound_with_error.is_adapted_family.exists_number_field_presentation_1 F d hd
  have hθ : lie_hom_of_commutator θ ≤ K * D := hT.log_height_le_of_place_bound
  have h_ne_zero_1249 := height_bound_with_error.is_adapted_family.integer_invariant_nonneg θ
  have hind := NumberFieldNorm_2.linear_independent_powers d θ hT.linearIndependent
  have h_loc_18716 : Real.log B + (d + 1) * ArithmeticCoefficients.pairing_degree_bound d * number_field_log_bound F + 2 * d ≤
      L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
          ArithmeticCoefficients.pairing_degree_bound d * number_field_log_bound F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 h_loc_22652 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
        ArithmeticCoefficients.pairing_degree_bound d * number_field_log_bound F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := h_loc_18312
  have h_loc_16550 := height_bound_with_error.is_adapted_family.integral_coordinate_estimate hT y w B hB1 hY hsize h_loc_18716 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (height_bound_with_error.is_adapted_family.integral_vector_subgroup y w).comap (height_bound_with_error.is_adapted_family.etale_chart_of_vector (d := d)
          θ) := by
    intro m
    rw [AddSubgroup.mem_comap, height_bound_with_error.is_adapted_family.mem_congruence_module_iff]
    refine ⟨0, height_bound_with_error.is_adapted_family.etale_chart_of_vector θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, height_bound_with_error.is_adapted_family.etale_chart_eq_power_sum, height_bound_with_error.is_adapted_family.etale_chart_eq_power_sum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_mem_2482, dif_105, h_loc_3659⟩ :=
    indep (μ × Fin d) ((height_bound_with_error.is_adapted_family.integral_vector_subgroup y w).comap (height_bound_with_error.is_adapted_family.etale_chart_of_vector (d := d)
        θ)) w B
    (by omega) (by omega) hU h_loc_16550
  rw [← hM] at h_loc_3659
  obtain ⟨e, he⟩ := height_bound_with_error.is_adapted_family.exists_of_independent_powers_and_det hind hd v dif_105
  have h_exists_172 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i := by
    intro k
    have := h_mem_2482 (e k)
    rwa [AddSubgroup.mem_comap, height_bound_with_error.is_adapted_family.mem_congruence_module_iff] at this
  choose P U hP using h_exists_172
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ lie_hom_of_commutator t ≤ w_arith.derivation_finset_prod (w : ℤ) + ValuationPullbackBounds * D :=
    fun k => pairing_log_height_bound d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_arg_4961 h_arg_11405 using hres
  choose Q hQ using h_arg_4961
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_le_3177 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_loc_3659 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have spe_100 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have h_le_8005 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_loc_21054 := mul_le_mul_of_nonneg_right h_le_8005 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have abv_100 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right first_period_eq h5
      have h_loc_9582 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right spe_100 h_loc_9582
      have finite_prime_condition_of_max_valuation_diff : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have integral_polynomial_hypothesis_of_aux_conditions : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [integral_polynomial_hypothesis_of_aux_conditions]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [h_loc_18312]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_le_7022 : ∀ k i, lie_hom_of_commutator (height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) *
      D := by
    intro k i
    have h_loc_1940 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := height_bound_with_error.is_adapted_family.chart_height_le θ (v (e k)) i h_loc_1940 (fun a => h_le_3177 k (i, a))
    have h2 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ has_matrix_derivative_at_ratio
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_loc_21243 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_loc_21243]
    exact he
  · intro k i
    have pol_110 : lie_hom_of_commutator (T k) ≤ Real.log w + ValuationPullbackBounds * D := by
      have := h_arg_11405 k
      rwa [height_bound_with_error.is_adapted_family.log_int_cast_nat hw1] at this
    have h_loc_2078 : lie_hom_of_commutator (T k * y i) ≤ Real.log w + ValuationPullbackBounds * D + Y := by
      linarith [NumberFieldIdeals_2.modular_size_mul_le (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_le_7022 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := height_bound_with_error.is_adapted_family.height_le_mul_integral hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i + -(T k *
          y i) := by
        rw [← hentry]
        ring
      have h1 := NumberFieldIdeals_2.modular_norm_bound (height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i) (-(T k * y i))
      rw [NumberFieldIdeals_2.norm_neg_2] at h1
      have h2 := h_le_7022 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (lie_hom_of_commutator (height_bound_with_error.is_adapted_family.etale_chart_of_vector θ (v (e k)) i)) (lie_hom_of_commutator (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ValuationPullbackBounds * D + Y) := max_le_max h2 h_loc_2078
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ValuationPullbackBounds * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ValuationPullbackBounds * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem le_iterate_of_le_of_le {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem generator_step_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have h_le_3110 : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ power_growth_bound a b := by
      unfold power_growth_bound
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have local_valuation_transfer_of_variable_family : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (h_le_3110 x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact le_iterate_of_le_of_le local_valuation_transfer_of_variable_family 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((h_le_3110 n).trans (h3.trans (h.2 n)))

theorem IntegralMatrixEstimates.integral_matrix_witness_number_field_bound : IntegralMatrixWitness ArithmeticPolynomials.bounded_integral_matrix_approximation := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    exists_uniform_number_field_bound_1 (matrix_determinant_condition_2 finite_symplectic_action_condition) d μ
  exact ⟨C, hC.trans (by exact_mod_cast generator_step_lower_bound h _), hP⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
