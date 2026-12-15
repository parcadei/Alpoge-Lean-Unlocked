module
public import P.ExistsValuationAdaptedCoordinates_M25699
public import P.GaloisDescentCondition_M59555

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

def dedekind_field_condition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : IntegralFieldRealization L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, place_automorphism_condition w γ

def automorphism_pow_fixes_embedding : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : IntegralFieldRealization L)
    (P : IntegralFieldRealization F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → place_automorphism_condition w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (valuation_pow_degree_le_of_total_degree_le P (q : F)).toNat) (σ y) = σ y

def dedekind_norm_property : Prop :=
  DifferentialExactness.galois_descent_condition_2 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : IntegralFieldRealization L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), DifferentialCoordinateSystem ζ x g → Over w q → d < q → place_automorphism_condition w γ → ContinuousAutomorphismLift ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → TensorDensityOperator d, (∀ a, (H a).perm = π ∧ (H a).valuation_weight_bound) ∧ complement_jacobian ζ x g H ≠ 0 ∧
      ∑ a, (local_value (exists_invariant_of_bounded_degree w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ exists_invariant_of_bounded_degree w q (Matrix.of fun a => g (A a)).det - exists_invariant_of_bounded_degree w q (complement_jacobian ζ x g H) - local_tensor_height ζ x w H

def integral_ideal_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (norm_bound_operator_action : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → TensorDensityOperator d, (∀ a, (H a).perm = 1 ∧ (H a).valuation_weight_bound) ∧ complement_jacobian ζ x g H ≠ 0 ∧
      ∑ a, local_value (fun y => -Real.log (norm_bound_operator_action y)) (x (A a)) - s * (Real.log 2 - Real.log (norm_bound_operator_action ((d.factorial : ℕ) : L)))
        ≤ -Real.log (norm_bound_operator_action (Matrix.of fun a => g (A a)).det) + Real.log (norm_bound_operator_action (complement_jacobian ζ x g H))

def weighted_place_sum {L : Type} [Field L] [NumberField L] (w : Nat.Primes → IntegralFieldRealization L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (exists_invariant_of_bounded_degree (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def ideal_norm_condition_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → IntegralFieldRealization L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → weighted_place_sum w τ id y = 0

def galois_prime_log_norm_condition : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : IntegralFieldRealization L)
    (q : ℕ) (P : IntegralFieldRealization F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (valuation_pow_degree_le_of_total_degree_le P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def prime_ideal_factorization_condition : Prop :=
  galois_prime_log_norm_condition → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → IntegralFieldRealization L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → AbcStatement_1.ht x ≤ weighted_place_sum w τ (fun v => max v 0) (σ x)

def averaged_log_sum_le_radical_add_discr : Prop :=
  galois_prime_log_norm_condition → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → IntegralFieldRealization L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → IntegralFieldRealization F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (valuation_pow_degree_le_of_total_degree_le (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def dedekind_ideal_condition_of_norm_bounds : Prop :=
  dedekind_field_condition_3 → DifferentialExactness.galois_descent_condition_2 → automorphism_pow_fixes_embedding → dedekind_norm_property → integral_ideal_bound → ideal_norm_condition_6 → galois_prime_log_norm_condition → prime_ideal_factorization_condition →
    averaged_log_sum_le_radical_add_discr → complement_jacobian_log_estimate

def valuation_invariant_under_automorphism_1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (γ : L ≃ₐ[ℚ] L), preserves_valuation_subring w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def permuted_density_operator {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : TensorDensityOperator d :=
  ⟨π, u, i, k, false⟩

def primitive_root_factorial_sum_identities : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x = (d.factorial : L) * coordinate_transform_triple u (x i) ∧
    ∑ k, (permuted_density_operator π u i k).prime_factors_at_chart ζ x g = (d.factorial : L) • (triple_transform u (x i) • g i)

def dedekind_extension_condition_44 : Prop :=
  DifferentialExactness.galois_descent_condition_2 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : IntegralFieldRealization L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → ContinuousAutomorphismLift ζ x γ π →
    ζ ^ (k : ℕ) * γ ((permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x) = (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x ∧
    (Over w q → d < q → place_automorphism_condition w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (coordinate_transform_triple u (x ((π ^ j) i))) ≤ 1) → (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x ≠ 0 →
      1 / (e : ℝ) ≤ exists_invariant_of_bounded_degree w q ((permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x))

def exists_row_selection_det_valuation_ge : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def exists_transform_with_valuation_le_one : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (coordinate_transform_triple u y) ≤ 1 ∧
      local_value (exists_invariant_of_bounded_degree w q) y = exists_invariant_of_bounded_degree w q (coordinate_transform_triple u y) - exists_invariant_of_bounded_degree w q (triple_transform u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → exists_invariant_of_bounded_degree w q (coordinate_transform_triple u y) = 0)

def number_field_place_condition_20 : Prop := valuation_invariant_under_automorphism_1 → primitive_root_factorial_sum_identities → dedekind_extension_condition_44 → exists_row_selection_det_valuation_ge → exists_transform_with_valuation_le_one → dedekind_norm_property

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
