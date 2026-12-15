import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def log_residue_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def log_ideal_norm {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def arithmetic_point_stability : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y ∧ lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 ∧ lie_hom_of_commutator (-x) = lie_hom_of_commutator x ∧ 0 ≤ lie_hom_of_commutator x ∧
  (y ≠ 0 → lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y) ∧
  (x ≠ 0 → 0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ finrank ℚ F * lie_hom_of_commutator x) ∧
      (x ≠ 0 → y ≠ 0 → log_residue_norm (x * y) = log_residue_norm x + log_residue_norm y) ∧
  ∀ n : ℤ, lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n ∧ log_residue_norm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def ideal_norm_condition_42 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement_1.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    log_residue_norm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def place_mv_polynomial_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - log_ideal_norm I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def UniformBoxBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement_1.ht (y + 1) ≤ AbcStatement_1.ht y + Real.log 2 ∧ AbcStatement_1.ht (2 * y) ≤ AbcStatement_1.ht y + Real.log 2 ∧
  AbcStatement_1.ht y⁻¹ = AbcStatement_1.ht y ∧ AbcStatement_1.ht (y ^ 2) = 2 * AbcStatement_1.ht y ∧ AbcStatement_1.ht (-y) = AbcStatement_1.ht y

end w_arith.F
