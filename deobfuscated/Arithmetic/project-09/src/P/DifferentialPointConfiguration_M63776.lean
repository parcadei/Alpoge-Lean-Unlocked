module
public import P.PairedIntegralsEqDiagonal_M72369
public import P.TowerConstants_M84017

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.bombieri_lang_height_hypothesis w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.Moc_101
open Fintype (card)
variable (G : ℕ → ℕ)

def adapted_basis_valuation_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ), card E.τ ≤ g →
  {f | Alg_102 g E.y f}.Finite ∧ {f | Alg_102 g E.y f}.ncard ≤ G g

def alg_size_bound_of_polynomial_root : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, Alg_102 g E.y (P.coeff k)) → P.eval x = 0 → Alg_102 (G g) E.y x

def minpoly_degree_and_coeff_size_bounds : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.Inv_100 g c →
  Alg_102 g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, Alg_102 (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def derivation_size_condition (E : FinitelyIndexedField) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, Alg_102 g E.y f → log_derivative_valuation_condition O strict D f

def differential_point_height_condition : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.Inv_100 g c → ∀ strict D, derivation_size_condition E O strict D (gen c) (G g) →
    derivation_size_condition E O strict D {x | IsAlgebraic (gen c) x} g

def bounded_factorization_over_generated_field : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.Inv_100 g c → f ∈ gen c → f ≠ 0 → Alg_102 g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ subgroup_growth_condition (G g) E.y R ∧
      Alg_102 (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def derivation_extension_with_size_bound : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.Inv_100 g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    derivation_size_condition E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ derivation_size_condition E O strict D' (gen c) g

def exists_bounded_derivation_agreeing_on_generators : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.Inv_100 g c → ∀ strict D, derivation_size_condition E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ derivation_size_condition E O strict D' Set.univ g

def arithmetic_period_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.Inv_100 g a → E.Inv_100 g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint E.K F) (w : AbsoluteValue F ℝ), point_complexity_bound (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ etale_solution_of_coarsening w (G g) * w (z.val (b k))

def jacobian_norm_or_unit_coordinates : Prop := ∀ (X : AnalyticLocalSection) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.ArithmeticScaleConditions g (G g) J → derivation_coordinates_over_intermediate_field X.κ D ξ → X.SeparatedBasisData g D → (∀ i, Alg_102 g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, Alg_102 g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ adjoin_coordinates X.κ t ∧ Alg_102 (G g) X.y (τ k)) ∧ 1 ≤ G g * rational_place_norm w (X.z.val (der_108 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ rational_place_norm w (X.z.val (der_108 (D ∘ B) τ)) ∧
      ((∀ i, rational_place_norm w (X.z.val (ξ i)) = 1) →
        1 < rational_place_norm w (X.z.val (der_108 (D ∘ B) τ)) ∨ ∀ k, rational_place_norm w (X.z.val (τ k)) = 1)

def DifferentialPointConfiguration (X : AnalyticLocalSection) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : Tow_100 X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def number_field_norm_property : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : Tow_100 X.K K₁ X.s), X.Pol_100 g → DifferentialPointConfiguration X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ subgroup_growth_condition (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K₁ F),
      point_complexity_bound (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, Alg_102 g (algebraMap X.K K₁ ∘ X.y) x →
      weighted_moment_condition N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def number_field_absolute_bound_9 : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def arithmetic_field_condition_3 : Prop := ∀ G G', Lift G G' → adapted_basis_valuation_condition G'
def number_field_absolute_value_comparison_1 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → alg_size_bound_of_polynomial_root G'
def archimedean_bound_2 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → minpoly_degree_and_coeff_size_bounds G'
def absolute_height_of_theta_locus_and_contraction : Prop := is_search_approximation → absolute_value_valuation_condition_14 → absolute_valuation_condition_15 → ∀ G G', theta_locus_at 1 G G' → Pol_100.EquivariantRadialContraction G →
  alg_size_bound_of_polynomial_root G → minpoly_degree_and_coeff_size_bounds G → differential_point_height_condition G'
def local_absolute_value_condition_3 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → alg_size_bound_of_polynomial_root G → bounded_factorization_over_generated_field G'
def absolute_value_bound_of_lift_and_contraction : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → alg_size_bound_of_polynomial_root G →
  bounded_factorization_over_generated_field G → derivation_extension_with_size_bound G'
def absolute_value_condition_of_theta_locus : Prop := ∀ G G', theta_locus_at 1 G G' → differential_point_height_condition G → derivation_extension_with_size_bound G → exists_bounded_derivation_agreeing_on_generators G'
def field_absolute_bound : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → absolute_height_condition_37 G → arithmetic_period_condition G'
def product_formula_condition_2 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → derivation_extends_to_algebraic_closure → number_field_absolute_bound_9 →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → exists_bounded_derivation_agreeing_on_generators G → arithmetic_period_condition G → jacobian_norm_or_unit_coordinates G'
def global_absolute_value_condition_1 : Prop := FieldExtensionData.absolute_value_valuation_condition_1 → derivation_extends_to_algebraic_closure → number_field_absolute_bound_9 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  adapted_basis_valuation_condition G → differential_point_height_condition G → arithmetic_period_condition G → number_field_norm_property G'

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
