module
public import P.EvalWeightedHomogeneousScale_M68388

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

open AbcStatement_1 Real Module Matrix Complex
open scoped Classical

def weierstrass_arithmetic_hypothesis_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W), 5 ≤ p → torsion_basis_condition_1 W p e → ¬ mod_prime_surjectivity W p →
      ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ matrix_subset_condition A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galois_action_on_points W σ (e a) = e (a ᵥ* g)

def exists_galois_stable_torsion_basis : Prop := serre_uniformity_question_2 → prime_to_char_gl_two_subgroup_dichotomy → weierstrass_arithmetic_hypothesis_1

def elliptic_number_field_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    weierstrass_curve_condition_1 W → 5 ≤ p → ¬ mod_prime_surjectivity W p →
      ∃ (L : IntermediateField ℚ Algebraic_1) (_ : NumberField L) (j : L) (Λ : PeriodPair)
        (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), finrank ℚ L ≤ 4320 * finrank ℚ F ∧
        ht j = ht (jInv_1 W) ∧ WeightedLatticeBasis Λ ∧ period_pair_condition_2 Λ ∧ matrix_subset_condition A ∧
        period_pair_residue_matrix_condition L j Λ A

def elliptic_field_condition_of_szpiro_and_serre : Prop :=
  sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → torsion_basis_product_formula → weierstrass_arithmetic_hypothesis_1 → elliptic_number_field_condition_2

def exceptional_prime_excludes_full_sl_image : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), p.Prime → 5 ≤ p →
    weierstrass_reduction_condition_at_nat W p → ¬ mod_prime_surjectivity W p

def prime_bound_of_weierstrass_height : Prop := elliptic_number_field_condition_2 → prime_le_weighted_scale_pow → exceptional_prime_excludes_full_sl_image → explicit_weierstrass_prime_bounds

def elliptic_height_condition : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (m : ℕ) (x y : K) (h),
    IsNonarchimedean v → v W.a₁ ≤ 1 → v W.a₂ ≤ 1 → v W.a₃ ≤ 1 → v W.a₄ ≤ 1 → v W.a₆ ≤ 1 →
    m • (.some x y h : W.toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ 1

def weierstrass_root_translation_condition : Prop :=
  ∀ Λ : PeriodPair, WeightedLatticeBasis Λ →
    (∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) →
      ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4)

def weierstrass_field_condition_1 : Prop :=
  ∀ Λ : PeriodPair, 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 ≠ 0 ∧ (1 ≤ |(Λ.ω₂ / Λ.ω₁).im| →
    ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ ≤
      10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * Real.exp (-π * |(Λ.ω₂ / Λ.ω₁).im|))

def elliptic_number_field_condition_1 : Prop :=
  ∀ (c₄ c₆ x y : ℂ) (m : ℕ) (h), c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ : WeierstrassCurve ℂ).toAffine.Point) = 0 →
      ‖x‖ ≤ 10 ^ 9 * m ^ 2 * max 1 ‖c₄‖

def elliptic_height_bound_1 : Prop :=
  sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → sharp_szpiro_conjecture → weierstrass_root_translation_condition → weierstrass_field_condition_1 → elliptic_number_field_condition_1

def weierstrass_height_condition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (l : ℝ), 3 ≤ p → WeightedLatticeBasis Λ →
    period_pair_residue_matrix_condition L j Λ A → l = eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p →
      ‖Λ.ω₂ / Λ.ω₁‖ ≤ l ∧ ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) ∧
      ∀ (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L), (∀ i, val i = Λ.g₂ / 2 ∨
        ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), val i = Λ.weierstrassP (torsion_period_value Λ h a) ∨
          val i = Λ.derivWeierstrassP (torsion_period_value Λ h a)) →
        ((γ : Algebraic_1) : ℂ) = MvPolynomial.aeval val P → γ ≠ 0 →
          -(finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) + l / 10 * P.totalDegree) ≤
            Real.log ‖((γ : Algebraic_1) : ℂ)‖

def elliptic_degree_bound : Prop :=
  serre_uniformity_question_1 → sharp_szpiro_conjecture → weierstrass_field_condition_1 → elliptic_height_condition → elliptic_number_field_condition_1 →
    weierstrass_height_condition_3

def prime_lt_residue_vector_norm_pow_four : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ℤ), WeightedLatticeBasis Λ → (fun i => (ν i : ZMod p)) ≠ 0 →
    period_pair_residue_matrix_condition L j Λ (residue_matrix_fiber fun i => (ν i : ZMod p)) →
    eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p ^ 30 < p → p < max (ν 0).natAbs (ν 1).natAbs ^ 4

def elliptic_torsion_bound : Prop := weierstrass_field_condition_1 → weierstrass_height_condition_3 → prime_lt_residue_vector_norm_pow_four

def root_translation_condition : Prop :=
  ∀ (n : Type) [Fintype n] (M : Matrix n n ℂ), ‖M.trace‖ ^ 2 ≤ M.rank * ∑ i, ∑ k, ‖M i k‖ ^ 2

noncomputable def torsion_subset_value {p : ℕ} (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) : ℂ :=
  ∑ a ∈ s, (6 * Λ.weierstrassP (scaled_period_vector Λ a) ^ 2 - Λ.g₂ / 2)

def elliptic_uniformity_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 10 ^ 8 ≤ p →
    WeightedLatticeBasis Λ → matrix_subset_condition A → (∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 →
      A = residue_matrix_fiber (fun i => (ν i : ZMod p)) → p < max (ν 0).natAbs (ν 1).natAbs ^ 4) →
      ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
        p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
        (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
        LinearIndependent ℂ fun i m => torsion_subset_value Λ (S i m)

def elliptic_uniformity_of_root_translation : Prop := root_translation_condition → weierstrass_root_translation_condition → elliptic_uniformity_condition

def weierstrass_derivative_polynomial : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ k + 1 ∧
    ∑ m ∈ P.support, (P.coeff m).natAbs ≤ 7 ^ k * k.factorial ∧ ∀ (Λ : PeriodPair), ∀ z ∉ Λ.lattice,
      iteratedDeriv k Λ.weierstrassP z =
        MvPolynomial.aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] P

def period_matrix_sum_norm_gap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → WeightedLatticeBasis Λ → period_pair_residue_matrix_condition L j Λ A → N ≤ p ^ 4 → T ≤ p ^ 2 →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) → (∀ i, |b i| ≤ 2 ^ T) → a ≤ T →
    k < T → period_matrix_sum_1 Λ (∑ i, (b i : ℂ) • fun m => torsion_subset_value Λ (S i m)) ![1, (a : ℕ)] k = 0 ∨
      Real.exp (-(eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p ^ 2 * T / 10)) ≤
        ‖period_matrix_sum_1 Λ (∑ i, (b i : ℂ) • fun m => torsion_subset_value Λ (S i m)) ![1, (a : ℕ)] k‖

def weierstrass_arithmetic_principle : Prop := weierstrass_derivative_polynomial → weierstrass_height_condition_3 → period_matrix_sum_norm_gap

def prime_bound_of_period_data : Prop :=
  weierstrass_root_translation_condition → sharp_szpiro_conjecture → weierstrass_height_condition_3 → prime_lt_residue_vector_norm_pow_four → elliptic_uniformity_condition → period_matrix_sum_norm_gap →
    exists_int_relation_period_matrix_sums → reduction_elimination_condition → prime_le_weighted_scale_pow

def analytic_strip_sampling_bound : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 ≤ Y → AnalyticOnNhd ℂ φ {t | |t.im| ≤ Y} →
    (∀ t, |t.im| ≤ Y → φ (t + 1) = φ t ∧ ‖φ t‖ ≤ M) → (∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) →
    ∀ t : ℂ, |t.im| ≤ 1 / n → ‖φ t‖ ≤ 60 * n * ε + 30 * M * Real.exp (-π * n * Y)

def analytic_pointwise_lower_bound : Prop :=
  ∀ (φ : ℂ → ℂ) (r M ε : ℝ) (n : ℕ), 1 ≤ n → 0 < r → r ≤ 1 / 2 →
    AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) → (∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ i < n, ‖φ (r * cexp (2 * π * I * (i : ℕ) / n))‖ ≤ ε) →
    ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def weierstrass_arithmetic_criterion : Prop :=
  ∀ (p : ℕ) (Λ : PeriodPair) (l Y : ℝ) (ω : ℂ), Odd p → WeightedLatticeBasis Λ → 10 ≤ l → l ≤ Y →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ω = Λ.ω₁ ∨ ω = Λ.ω₂ → ∃ (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ),
      (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
        AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
          ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
          (ω / 2 + t * ω / p + scaled_period_vector Λ a ∉ Λ.lattice →
            G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + scaled_period_vector Λ a))

def exists_weierstrass_factorization : Prop := weierstrass_root_translation_condition → weierstrass_arithmetic_criterion

def small_integer_linear_forms : Prop :=
  ∀ (N H : ℕ) (ι : Type) [Fintype ι] (u : ι → Fin N → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
    (∀ i, H * ∑ k, ‖u i k‖ ≤ M) → (5 * M / ε) ^ (2 * Fintype.card ι) < (H + 1 : ℝ) ^ N →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ k, |b k| ≤ H) ∧ ∀ i, ‖∑ k, (b k : ℂ) * u i k‖ ≤ ε

def weierstrass_point_condition : Prop := analytic_strip_sampling_bound → analytic_pointwise_lower_bound → weierstrass_arithmetic_criterion → small_integer_linear_forms → exists_int_relation_period_matrix_sums

end Corollaries_1.zilber_pink_conjecture_1
