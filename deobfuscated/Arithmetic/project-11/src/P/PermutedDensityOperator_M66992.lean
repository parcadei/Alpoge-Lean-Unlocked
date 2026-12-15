import P.Value_M76491
import P.IntegralPolynomialNormCondition_M86531

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open NumberField IsDedekindDomain

def dedekind_field_condition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : number_field_prime_space L) (q : ℕ),
    height_one_prime_extension_condition w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, place_automorphism_condition w γ

def automorphism_pow_fixes_embedding : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : number_field_prime_space L) (P : number_field_prime_space F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), height_one_prime_extension_condition w q →
        place_automorphism_condition w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (submodule_exponent P (q : F)).toNat) (σ y) = σ y

def dedekind_norm_property : Prop :=
  IntegralCoordinates_2.integral_polynomial_norm_condition →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : number_field_prime_space L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      DifferentialCoordinateSystem ζ x g → height_one_prime_extension_condition w q → d < q → place_automorphism_condition w γ → ContinuousAutomorphismLift ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → TensorDensityOperator d, (∀ a, (H a).perm = π ∧ (H a).valuation_weight_bound) ∧ complement_jacobian ζ x g H ≠ 0 ∧
        ∑ a, (local_value (local_valuation_weight w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ local_valuation_weight w q (Matrix.of
              fun a => g (A a)).det - local_valuation_weight w q (complement_jacobian ζ x g H) -
            local_tensor_height ζ x w H

def integral_ideal_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (norm_bound_operator_action : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → TensorDensityOperator d, (∀ a, (H a).perm = 1 ∧ (H a).valuation_weight_bound) ∧ complement_jacobian ζ x g H ≠ 0 ∧
      ∑ a, local_value (fun y => -Real.log (norm_bound_operator_action y)) (x (A a)) -
          s * (Real.log 2 - Real.log (norm_bound_operator_action ((d.factorial : ℕ) : L)))
        ≤ -Real.log (norm_bound_operator_action (Matrix.of fun a => g (A a)).det) + Real.log (norm_bound_operator_action (complement_jacobian ζ x g H))

def weighted_place_sum {L : Type} [Field L] [NumberField L] (w : Nat.Primes → number_field_prime_space L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (local_valuation_weight (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def ideal_norm_condition_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → number_field_prime_space L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, height_one_prime_extension_condition (w q) q) → y ≠ 0 → weighted_place_sum w τ id y = 0

def galois_prime_log_norm_condition : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : number_field_prime_space L) (q : ℕ) (P : number_field_prime_space F), height_one_prime_extension_condition w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (submodule_exponent P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def prime_ideal_factorization_condition : Prop :=
  galois_prime_log_norm_condition →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → number_field_prime_space L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, height_one_prime_extension_condition (w q) q) → x ≠ 0 →
      AbcStatement_1.ht x ≤ weighted_place_sum w τ (fun v => max v 0) (σ x)

def averaged_log_sum_le_radical_add_discr : Prop :=
  galois_prime_log_norm_condition →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → number_field_prime_space L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → number_field_prime_space F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, height_one_prime_extension_condition (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (submodule_exponent (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def dedekind_ideal_condition_of_norm_bounds : Prop :=
  dedekind_field_condition_3 → IntegralCoordinates_2.integral_polynomial_norm_condition → automorphism_pow_fixes_embedding → dedekind_norm_property → integral_ideal_bound →
    ideal_norm_condition_6 → galois_prime_log_norm_condition → prime_ideal_factorization_condition → averaged_log_sum_le_radical_add_discr → complement_jacobian_log_estimate

def permuted_density_operator {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : TensorDensityOperator d :=
  ⟨π, u, i, k, false⟩

def dedekind_extension_condition_44 : Prop :=
  IntegralCoordinates_2.integral_polynomial_norm_condition →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : number_field_prime_space L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → ContinuousAutomorphismLift ζ x γ π →
      ζ ^ (k : ℕ) * γ ((permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x) = (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x ∧
      (height_one_prime_extension_condition w q → d < q → place_automorphism_condition w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (coordinate_transform_triple u (x ((π ^ j) i))) ≤ 1) →
        (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x ≠ 0 →
        1 / (e : ℝ) ≤ local_valuation_weight w q ((permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x))

end ExplicitBounds_1.IntegralPolynomialModel
