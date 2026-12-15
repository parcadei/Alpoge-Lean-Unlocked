import P.CharacterExpansionCondition_M14599
import P.WeightedOrderBound_M03171
import P.WeightedLevelRepresentation_M43151

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.uniform_mordell_bound_1 (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.prime_field_compatibility (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def mordell_bound (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint)
  j S, finrank ℚ F ≤ r → C.prime_matrix_condition_of_siegel_geometry = g → is_local_expansion x j → C.uniform_mordell_bound_1 S →
    HeightLe_1 g (regular_away_from_pole_algebra j) (bound S (1 + ε) (1 + ε) B)

def uniform_height_estimate (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.prime_matrix_condition_of_siegel_geometry = g → P.residue_degree_eq_finrank_of_surjective = n → is_local_expansion P.x j → P.regular_ideal_condition j I → P.uniform_mordell_bound_1 S →
    sharp_mordell_bound_for_ideal_height g I (bound S (1 + ε) (1 + ε) B)

def uniform_error_estimate (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.FieldValuedPoint) (χ : Fin n → regular_away_from_pole_algebra j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.prime_matrix_condition_of_siegel_geometry = g → is_local_expansion P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).exists_balanced_affine_rescaling) →
  (∀ i, BoundedPowerSeriesSum j (y i) (χ i)) → P.uniform_mordell_bound_1 S → ∃ χ' : Fin n → exists_countable_compatible_extension (regular_away_from_pole_algebra j) E →ₐ[E] E, compatible_character_extensions χ χ' ∧
    ∀ m : ℕ, 0 < m → character_family_height_bound m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def sharp_mordell_rank_bound (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.monic_regularity_divisor_and_generator u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.uniform_mordell_bound_1 S → vector_height α / finrank F E ≤ bound S a b B

def differential_exactness_dedekind_prime_condition : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ sharp_mordell_rank_bound n 1 c c' B ∧ ¬ sharp_mordell_rank_bound n n c' c B

def uniform_mordell_bound : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.prime_matrix_condition_of_siegel_geometry = g ∧ P.residue_degree_eq_finrank_of_surjective = 2) ∧ ∀ P : Pair F, 0 < P.C.prime_matrix_condition_of_siegel_geometry → ∃ S, P.uniform_mordell_bound_1 S

end w_arith.SmoothCurve_1
