import P.ReductionOfCanonicalHeightHypotheses_M55608

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module NumberField Polynomial

def Pair.pair_height_bound {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.monic_regularity_divisor_and_generator u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      vector_height α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.prime_matrix_condition_of_siegel_geometry → is_local_expansion P.x j → P.regular_ideal_condition j I → sharp_mordell_bound_for_ideal_height P.C.prime_matrix_condition_of_siegel_geometry I (finrank ℚ F * h)

def uniform_pair_bound (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : EtaleMarkedSchemeFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord → 0 < k → BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.prime_matrix_condition_of_siegel_geometry = g → Φ.pair_weight_condition s r k n P w → Q P w c

def pair_height_sharp_mordell_conjecture : Prop := ∀ g n, 2 < 2 * g + n → uniform_pair_bound g n fun P w c => ∀ h, P.pair_height_bound h → w ≤ h + c

def sharp_mordell_reduction_1 : Prop := ∀ g n, 2 < 2 * g + n → uniform_pair_bound g n fun P w c => P.pair_height_bound (w + c)

def sharp_mordell_bound_condition (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.prime_matrix_condition_of_siegel_geometry + P.residue_degree_eq_finrank_of_surjective ≤ s → P.pair_height_bound ((1 + 1 / (s + 1)) * P.conductor_1 + G s)

def iterate_bound_condition (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, sharp_mordell_condition_at_parameter γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.prime_matrix_condition_of_siegel_geometry = γ →
    P.residue_degree_eq_finrank_of_surjective = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor_1 + G s + c

end w_arith.SmoothCurve_1
