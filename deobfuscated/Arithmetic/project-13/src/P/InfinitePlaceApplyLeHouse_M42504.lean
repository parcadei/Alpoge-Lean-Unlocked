import P.AuxiliaryPolynomialRelations_M09725
import P.BinaryFormShearLaws_M99866
import P.PadicInvNormLeOfDvd_M01568

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def number_field_height_constant_1 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * degree_exponential_bound F)

def number_field_rank_parameter (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + log_discriminant F

def integral_polynomial_value {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : polynomial_parameter_space_1 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (binary_polynomial_component j G)

def shifted_polynomial_field_degree_condition : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ log_discriminant F ∧ 2 ≤
    degree_exponential_bound F ∧
  number_field_height_constant_1 F ≤ 2 * number_field_rank_parameter F ∧ 1 ≤ number_field_rank_parameter F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def shifted_number_field_polynomial_relation : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ lie_hom_of_commutator x ∧ log_residue_norm (x * y) = log_residue_norm x + log_residue_norm y ∧
  (∀ k : ℕ, log_residue_norm (x ^ k) = k * log_residue_norm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * log_residue_norm x

def log_degree_sum_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ number_field_height_bound_3 q r F H

def exists_small_integral_coordinates : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, degree_exponential_bound F * Real.exp (AbcStatement_1.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * degree_exponential_bound F * Real.exp (AbcStatement_1.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F

def shifted_relation_arithmetic_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ lie_hom_of_commutator s₀ ≤ 2 * number_field_height_constant_1 F ∧
    r * lie_hom_of_commutator β ≤ lie_hom_of_commutator y - log_residue_norm y + r * number_field_height_constant_1 F ∧ lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y + 2 * r * number_field_height_constant_1 F

def arithmetic_polynomial_bound_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    lie_hom_of_commutator n₀ ≤ (r ^ 4 + 1) * number_field_height_constant_1 F ∧ lie_hom_of_commutator y' ≤ lie_hom_of_commutator y + (r ^ 4 + 1) * number_field_height_constant_1 F ∧
    (∀ j, lie_hom_of_commutator (u j) ≤ log_residue_norm y + number_field_height_constant_1 F) ∧ lie_hom_of_commutator (∏ j, u j ^ (ex r j - 1)) ≤
        log_residue_norm y + r ^ 4 * number_field_height_constant_1 F ∧
    (1 - 2 / (r : ℝ)) * log_residue_norm y - w_arith.F.log_ideal_norm (Ideal.span {y}) / finrank ℚ F ≤
      log_residue_norm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def small_bezout_coefficients : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    lie_hom_of_commutator ζ' ≤ lie_hom_of_commutator φ + number_field_height_constant_1 F ∧ lie_hom_of_commutator ρ' ≤ lie_hom_of_commutator β + lie_hom_of_commutator s₀ + number_field_height_constant_1 F

def bounded_bezout_relation : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ lie_hom_of_commutator M ≤ 2 * number_field_height_constant_1 F ∧ lie_hom_of_commutator t' ≤ lie_hom_of_commutator x + number_field_height_constant_1 F ∧
    lie_hom_of_commutator s' ≤ lie_hom_of_commutator y + 3 * number_field_height_constant_1 F

def arithmetic_degree_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement_1.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (binary_polynomial_component j G) ≠ 0 ∧ eval ![x, y] (binary_polynomial_component j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement_1.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    lie_hom_of_commutator x ≤ AbcStatement_1.ht ((a : F) / b) + number_field_height_constant_1 F + Real.log (finrank ℚ F + q + 1) ∧
    lie_hom_of_commutator y ≤ AbcStatement_1.ht ((a : F) / b) + number_field_height_constant_1 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (eval ![x, y] (binary_polynomial_component j G)) ≤ H + Real.log (q + 1) + q *
             (AbcStatement_1.ht ((a : F) / b) + number_field_height_constant_1 F) ∧
    w_arith.F.log_ideal_norm (Ideal.span {eval ![x, y] (binary_polynomial_component j G)}) / finrank ℚ F ≤
        local_polynomial_height_1 q G a b + number_field_height_constant_1 F ∧
    ∀ i, lie_hom_of_commutator ((binary_polynomial_component j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure ShiftedPolynomialRelations {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (witt_lift_of_bivariate_polynomial r K (binary_polynomial_component j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (binary_polynomial_component j G) ≠ 0
  value_ne_zero_iff_is_unit_at : integral_polynomial_value j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, lie_hom_of_commutator ((binary_polynomial_component j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : lie_hom_of_commutator s₀ ≤ 2 * number_field_height_constant_1 F ∧ lie_hom_of_commutator n₀ ≤ (r ^ 4 + 1) * number_field_height_constant_1 F ∧ lie_hom_of_commutator M ≤ 2 * number_field_height_constant_1 F
  value : lie_hom_of_commutator (integral_polynomial_value j G z) ≤ H + Real.log (q + 1) + q * (h + number_field_height_constant_1 F)
  point : lie_hom_of_commutator (z (.inl 0)) ≤ h + number_field_height_constant_1 F + Real.log (finrank ℚ F + q + 1) ∧ lie_hom_of_commutator (z (.inl 1)) ≤
      h + number_field_height_constant_1 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ log_residue_norm (z (.inl 0))
  unit : r * lie_hom_of_commutator (z (.inl 2)) ≤ lie_hom_of_commutator (integral_polynomial_value j G z) - log_residue_norm (integral_polynomial_value j G z) + r * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (z (.inl 3)) ≤ log_residue_norm (integral_polynomial_value j G z) + 2 * r * number_field_height_constant_1 F
  local_exponent_sum_sub_correction : K * log_residue_norm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * log_residue_norm
      (integral_polynomial_value j G z) - N - number_field_height_constant_1 F) ≤
    log_residue_norm (z (.inl 7))
  arithmetic_polynomial_spec : lie_hom_of_commutator (z (.inl 7)) ≤ K * lie_hom_of_commutator (z (.inl 0)) + log_residue_norm
      (integral_polynomial_value j G z) + r ^ 4 * number_field_height_constant_1 F
  sizes : lie_hom_of_commutator (z (.inl 4)) ≤ lie_hom_of_commutator (z (.inl 7)) + number_field_height_constant_1 F ∧ lie_hom_of_commutator (z (.inl 5)) ≤
      lie_hom_of_commutator (z (.inl 2)) + 3 * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (z (.inl 6)) ≤ lie_hom_of_commutator (integral_polynomial_value j G z) + (r ^ 4 + 1) * number_field_height_constant_1 F ∧
    lie_hom_of_commutator (z (.inl 8)) ≤ lie_hom_of_commutator (z (.inl 1)) + 3 * number_field_height_constant_1 F ∧ lie_hom_of_commutator (z (.inl 9)) ≤
             lie_hom_of_commutator (z (.inl 0)) + number_field_height_constant_1 F ∧
    ∀ i, lie_hom_of_commutator (z (.inr i)) ≤ log_residue_norm (integral_polynomial_value j G z) + number_field_height_constant_1 F

def arithmetic_height_condition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement_1.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    ShiftedPolynomialRelations q r K G H (AbcStatement_1.ht ((a : F) / b)) (local_polynomial_height_1 q G a b) j z s₀ n₀ M

def number_field_poly_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      number_field_height_bound_3 q r F H ≤ h →
  ShiftedPolynomialRelations q r K G H h N j z s₀ n₀ M →
  AuxiliaryPolynomialRelations_1 q r K (binary_polynomial_component j G) h N (log_residue_norm (integral_polynomial_value j G z)) (number_field_height_bound_3 q r F H) z s₀ n₀ M

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open w_arith.AllDegreesForm_1

theorem number_field_polynomial_condition_of_bounds_1 (hE : log_degree_sum_bound) (hR : arithmetic_height_condition_7) (hF : number_field_poly_condition) :
    auxiliary_number_field_polynomial_condition := by
  intro F _ _ q r K G H a b hr hG hH hc hb wed_100 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb wed_100 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.AllDegreesForm_1

private lemma six_lt_exp_two : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_six_lt_two : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr six_lt_exp_two

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [six_lt_exp_two])

private lemma degree_pos_of_tuple_ne_zero (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma log_discriminant_nonneg_3 (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma field_height_constant_eq (F : Type) [Field F] [NumberField F] :
    number_field_height_constant_1 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [degree_pos_of_tuple_ne_zero F]
  unfold number_field_height_constant_1 degree_exponential_bound
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem number_field_degree_condition_holds_2 : shifted_polynomial_field_degree_condition := by
  intro F _ _
  have hd := degree_pos_of_tuple_ne_zero F
  have hL := log_discriminant_nonneg_3 F
  have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have height_bound_prod : 0 ≤ Real.log (finrank ℚ F) * log_discriminant F := mul_nonneg h_le_6383 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold degree_exponential_bound
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp hL
    nlinarith
  · rw [field_height_constant_eq]
    unfold number_field_rank_parameter
    nlinarith [log_six_lt_two]
  · unfold number_field_rank_parameter
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have tangent_size_one_of_height_axioms : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) tangent_size_one_of_height_axioms.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_four_lt_two, mul_nonneg h_le_6383 hlq]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace shifted_number_field_polynomial_relation

variable {F : Type} [Field F] [NumberField F]

theorem norm_factor_sum_over_places (x : 𝓞 F) (hx : x ≠ 0) :
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := w_arith.F.NumberFieldIntegers_1.one_le_abs_norm x hx
  unfold w_arith.derivation_finset_prod
  rw [max_eq_right h1]

theorem log_norm_eq_finrank_mul_log_residue_norm (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * log_residue_norm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm
  rw [norm_factor_sum_over_places x hx, mul_div_cancel₀ _ hd.ne']

theorem log_residue_norm_eq_log_abs_norm (x : 𝓞 F) (hx : x ≠ 0) :
    log_residue_norm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold log_residue_norm
  rw [norm_factor_sum_over_places x hx]

end shifted_number_field_polynomial_relation

open shifted_number_field_polynomial_relation in
theorem number_field_polynomial_relation_holds : shifted_number_field_polynomial_relation := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (w_arith.F.integral_extension_condition_holds_2 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_norm_eq_finrank_mul_log_residue_norm x hx⟩
  · rw [log_residue_norm_eq_log_abs_norm x hx]
    exact div_nonneg hlo hd.le
  · rw [log_residue_norm_eq_log_abs_norm x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [log_residue_norm_eq_log_abs_norm x hx, log_residue_norm_eq_log_abs_norm y hy, log_residue_norm_eq_log_abs_norm (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [log_residue_norm_eq_log_abs_norm x hx, log_residue_norm_eq_log_abs_norm (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.AllDegreesForm_1

namespace log_degree_sum_bound

private lemma log_succ_le_fifth_power (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have exh_100 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end log_degree_sum_bound

theorem log_degree_sum_of_bound (hC : shifted_polynomial_field_degree_condition) : log_degree_sum_bound := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, exh_100⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_diff_61 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := log_degree_sum_bound.log_succ_le_fifth_power q r hr
  have rational_function_derivation_identity : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      number_field_rank_parameter F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold number_field_rank_parameter
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have rat_func_derivation_identity : number_field_rank_parameter F * (2 + Real.log ((q : ℝ) + 1)) ≤
      number_field_rank_parameter F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : number_field_rank_parameter F * (100 * ((q : ℝ) + r) ^ 5) ≤ number_field_height_bound_3 q r F H := by
    unfold number_field_height_bound_3
    rw [show (1 + Real.log (finrank ℚ F) + log_discriminant F) = number_field_rank_parameter F from rfl]
    nlinarith
  exact (exh_100 q).trans (rational_function_derivation_identity.trans (rat_func_derivation_identity.trans step3))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace small_bezout_coefficients
variable {F : Type} [Field F] [NumberField F]

theorem infinite_place_apply_le_house_1 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_le_of_forall_le (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem log_height_le_log_add_log {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : lie_hom_of_commutator x ≤ Real.log C + Real.log K := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_le_of_forall_le _ (by positivity) h))

theorem log_degree_bound_le_height_constant (hμ : 2 ≤ degree_exponential_bound F) : Real.log (degree_exponential_bound F) ≤ number_field_height_constant_1 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem infinite_place_mul (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem finite_place_sub_le_max_2 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end small_bezout_coefficients

open small_bezout_coefficients in
theorem small_bezout_coefficients_of_independence (hR : integral_basis_independence_condition) (hC : shifted_polynomial_field_degree_condition) : small_bezout_coefficients := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ degree_exponential_bound F := (hC F).2.1
  have exh_100 := log_degree_bound_le_height_constant hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := log_height_le_log_add_log (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((infinite_place_apply_le_house_1 _ w).trans (le_max_right _ _))
          (by linarith))
    have e : lie_hom_of_commutator φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * degree_exponential_bound F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (infinite_place_apply_le_house_1 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (infinite_place_apply_le_house_1 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have height_bound_prod := infinite_place_mul w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at height_bound_prod
      have hsub := finite_place_sub_le_max_2 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [infinite_place_mul] at hsub
      have hr := hc w
      have h_ne_zero_1056 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_lt_505 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have h_le_170 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + degree_exponential_bound F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr h_ne_zero_1056]
      have grading_compatibility_of_conjugation : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + degree_exponential_bound F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have dot_product_singleton_words : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have ad_cube_apply_eq_ad_apply : degree_exponential_bound F * w (β : F) ≤
          degree_exponential_bound F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans dot_product_singleton_words) (by linarith)
      have number_field_polynomial_data_2 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := log_height_le_log_add_log (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : lie_hom_of_commutator β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : lie_hom_of_commutator s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have spe_100 : number_field_height_constant_1 F = Real.log (3 * degree_exponential_bound F) := rfl
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end
