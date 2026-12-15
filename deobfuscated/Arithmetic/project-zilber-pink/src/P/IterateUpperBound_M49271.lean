import P.CutOutInWeight_M70309
import P.AdmissibleMultiIndex_M34581
import P.DegreeCoefficientBounds_M02142
import P.PlaceSelectionHeightInequality_M39165

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Height MvPolynomial Module w_arith.V
open AbcStatement_1 (ht)
open w_arith.V.EffectiveForm_1 (Num_100 jump_1 Lift theta_locus_at StableLiftFamily Bounded_1 Exceptional_1 Alg_102 Quo_100 Specialises_1 Tangent_1 coordinate_minor
  height_index_condition invariant_family_height_bound RationalShadowApproximation effective_faltings_coset_bound_candidate quot_of_size_height_bound effective_growth_condition_2)
open w_arith.V.EffectiveForm_1.Field (Sized_1 subgroup_growth_condition)
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses (admissible_multi_index)
open w_arith.V.ValuationIntegralityCriterion (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def iterate_bound_intermediate_field_condition : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized_1 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, Alg_102 g y (ξ β i)) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → recursive_complexity_bound (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          bounded_field_coordinates (G g₁) (r * J) fun i => z.val (X.T i)

def number_field_extension_condition_74 : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized_1 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, Alg_102 g y (ι (u a i))) → (∀ a, der_108 aev_100 (u a) ≠ 0 ∧ Alg_102 g y (ι (der_108 aev_100 (u a)))) →
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        recursive_complexity_bound (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          adelic_height (fun β => z.val (ι (der_108 aev_100 (u β)))) (fun β i => z.val (ι (u β i))) a b →
          bounded_field_coordinates (G g) (r * J) fun i => z.val (X.T i)

def coset_growth_condition : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : RationalShadowApproximation σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → S.Pol_100 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent_1 ρ x v → S.EtaleSolution c (x ∘ .inl) → EffectiveForm_1.coset_condition_genus g x v →
        recursive_complexity_bound (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional_1 (G g) (x ∘ .inl) ∨ Exceptional_1 (G g) (S.exists_embedding_transcendental_image c (x ∘ .inl)) ∨
          bounded_field_coordinates (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def IterateUpperBound : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : RationalShadowApproximation σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → S.Pol_100 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent_1 ρ x v → S.EtaleSolution c (x ∘ .inl) → EffectiveForm_1.coset_condition_genus g x v →
        recursive_complexity_bound (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional_1 (G g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def exceptional_of_large_coset_height_sum : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent_1 ρ x v → EffectiveForm_1.coset_condition_genus g x v →
      recursive_complexity_bound (G g) F ≤ ∑ l, ht (x l) → Exceptional_1 (G g) (x ∘ .inl)

def multi_index_number_field_polynomial_condition : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded_1 g (ρ i)) → (∀ k, Bounded_1 g (p k) ∧ Bounded_1 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent_1 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional_1 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, coordinate_minor u v' (a w) ≠ 0) → (∀ w, coordinate_minor u v' (b w) ≠ 0) →
        adelic_height (coordinate_minor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * recursive_complexity_bound (G g) F

def arithmetic_mv_polynomial_condition_2 : Prop := ∀ (g : ℕ) (P : AbcStatement_1.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), height_index_condition g P T → admissible_multi_index P T → card B ≤ g → (∀ β i, Quo_100 g P.x (u β i)) →
  (∀ β, P.der_117 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional_1 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * recursive_complexity_bound (G g) F

def multivariate_height_bound_1 : Prop :=
  ∀ (g : ℕ) (P : AbcStatement_1.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), admissible_multi_index P T → height_index_condition g P T → invariant_family_height_bound g 𝒞 →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + recursive_complexity_bound (G g) F

def has_local_solution : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.valid_leading_assignment lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, NumberFieldPolynomials_2.projective_point_field_condition S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → S.Exceptional_1 (G n) x ∨
      logHeight (S.min_115 v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * recursive_complexity_bound (G n) F
end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 jump_1 Lift theta_locus_at effective_faltings_coset_bound_candidate quot_of_size_height_bound effective_growth_condition_2)

def baseBound_1 (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def vojtaBound_1 (B : ℕ → ℕ) : ℕ → ℕ := jump_1^[7] (baseBound_1 B)

def iterate_field_degree_condition : Prop := dedekind_factorial_bound_context_condition → ∀ B, polynomial_height_bound_5 B → Num_100 (baseBound_1 B) ∧ polynomial_height_bound_5 (baseBound_1 B)
def differential_product_condition : Prop := number_field_extension_condition_5 → ∀ G G', Lift G G' → EffectiveForm_1.Pol_100.EquivariantRadialContraction G → EffectiveForm_1.Field.exists_frame_cover_with_inverse_jacobians G →
  field_coordinate_bound_for_projective_data G → iterate_bound_intermediate_field_condition G'
def uniform_point_condition_1 : Prop := dedekind_factorial_bound_context_condition → has_negligible_height.weighted_eval_absolute_value_condition → ∀ G G', Lift G G' → EffectiveForm_1.Pol_100.EquivariantRadialContraction G →
  EffectiveForm_1.Field.sized_number_field_absolute_value_condition G → EffectiveForm_1.Field.number_field_condition_22 G → iterate_bound_intermediate_field_condition G → number_field_extension_condition_74 G'
def coset_growth_of_vojta_and_lift : Prop := dedekind_factorial_bound_context_condition → EffectiveForm_1.Field.uniform_polynomial_condition → ∀ G G', Lift G G' → EffectiveForm_1.Pol_100.EquivariantRadialContraction G → effective_growth_condition_2 G →
  EffectiveForm_1.Field.local_absolute_value_condition_2 G → EffectiveForm_1.Field.log_height_bound_of_nonvanishing G → number_field_extension_condition_74 G → coset_growth_condition G'
def finite_log_condition_2 : Prop := dedekind_factorial_bound_context_condition → ∀ G G', theta_locus_at 1 G G' → effective_faltings_coset_bound_candidate G → coset_growth_condition G → IterateUpperBound G'
def intermediate_field_degree_condition_8 : Prop := dedekind_factorial_bound_context_condition → ∀ G G', theta_locus_at 1 G G' → IterateUpperBound G → exceptional_of_large_coset_height_sum G'
def size_function_condition : Prop := dedekind_factorial_bound_context_condition → has_negligible_height.height_approximation_condition_1 → ∀ G G', Lift G G' → quot_of_size_height_bound G → effective_growth_condition_2 G →
  exceptional_of_large_coset_height_sum G → uniform_arithmetic_bounds_1 G'
def polynomial_condition_of_lift_and_coset_bounds : Prop := dedekind_factorial_bound_context_condition → ∀ G G', Lift G G' → quot_of_size_height_bound G → uniform_arithmetic_bounds_1 G → multi_index_number_field_polynomial_condition G'
def local_solution_of_lift_and_polynomial_data : Prop := dedekind_factorial_bound_context_condition → ValuationIntegralityCriterion.projective_number_field_polynomial_condition → ∀ G G', Lift G G' → multi_index_number_field_polynomial_condition G →
  EffectiveForm_1.GeometricAuxiliaryHypotheses.number_field_polynomial_condition_1 G → EffectiveForm_1.GeometricAuxiliaryHypotheses.number_field_polynomial_hypothesis_2 G → has_local_solution G'
def degree_coeff_bounds_of_lift_local_solution : Prop := dedekind_factorial_bound_context_condition → ∀ G G', Lift G G' → has_local_solution G → degree_coefficient_bounds G'
def exponent_growth_of_polynomial_lift : Prop := dedekind_factorial_bound_context_condition → ∀ G G', Lift G G' → multi_index_number_field_polynomial_condition G → exponent_growth_condition_1 G'
def lift_absolute_value_bounds : Prop := dedekind_factorial_bound_context_condition → ∀ G G', Lift G G' → EffectiveForm_1.GeometricAuxiliaryHypotheses.polynomial_integrality_condition_3 G → degree_coefficient_bounds G →
  bombieri_lang_height_bounds_1 G'
def lift_radial_polynomial_bound : Prop := dedekind_factorial_bound_context_condition → ∀ G G', Lift G G' → EffectiveForm_1.Pol_100.EquivariantRadialContraction G → EffectiveForm_1.Field.sized_number_field_absolute_value_condition G →
  uniform_arithmetic_bounds_1 G → arithmetic_mv_polynomial_condition_2 G'
def lift_equivariant_estimates : Prop := dedekind_factorial_bound_context_condition → AffineRatioCover.number_field_polynomial_bound_10 → AffineRatioCover.arithmetic_mv_polynomial_condition_1 → ∀ G G', Lift G G' →
  EffectiveForm_1.Pol_100.EquivariantRadialContraction G → EffectiveForm_1.Field.log_height_bound_of_nonvanishing G → EffectiveForm_1.GeometricAuxiliaryHypotheses.algebraic_point_condition_1 G → arithmetic_mv_polynomial_condition_2 G → multivariate_height_bound_1 G'
def faltings_coset_height_reduction : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → ∀ G, multivariate_height_bound_1 G → bombieri_lang_height_bound_4 G
def subextension_condition_1 : Prop := EffectiveForm_1.bombieri_lang_height_conjecture → ∀ B, Computable B → Computable (vojtaBound_1 B)
def number_field_extension_condition_116 : Prop := ∀ G, bombieri_lang_height_bound_4 G → real_log_bound_condition_1

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
