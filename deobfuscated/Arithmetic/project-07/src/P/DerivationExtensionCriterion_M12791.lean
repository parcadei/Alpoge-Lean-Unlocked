module
public import P.PairedIntegralsEqDiagonal_M72369

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension AbsoluteValueExtensionLaws)
open Fintype (card)
variable (G : ℕ → ℕ)

def prime_absolute_value_condition_8 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < hilbert_growth_and_card_bound w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ etale_solution_of_coarsening w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ hilbert_growth_and_card_bound w A * (w P.det * w R.det)

def hilbert_growth_bound_inl_restriction : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < hilbert_growth_and_card_bound w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ≤
      etale_solution_of_coarsening w (G (card ι + card κ + card μ + card τ)) * hilbert_growth_and_card_bound w A

def sq_hilbert_growth_bound_inl_restriction : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < hilbert_growth_and_card_bound w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2 ≤
      etale_solution_of_coarsening w (G (card ι + card κ + card μ + card τ)) * hilbert_growth_and_card_bound w A ^ 2

def prime_absolute_value_compatibility : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < hilbert_growth_and_card_bound w A → 0 < hilbert_growth_and_card_bound w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    hilbert_growth_and_card_bound w A * hilbert_growth_and_card_bound w (fun α => A' α ∘ .inl) ≤
      etale_solution_of_coarsening w (G (card ι + card ι' + card κ + card κ' + card μ)) * (hilbert_growth_and_card_bound w A' * hilbert_growth_and_card_bound w fun α => A α ∘ .inl)

def prime_abs_condition : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ rational_place_norm w y * a w ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def prime_absolute_value_condition_4 : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.Pol_100 g →
  X.SeparatedBasisData g v → card κ ≤ X.s ∧ (∀ a f, Alg_102 g X.y f → Alg_102 (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, Alg_102 g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, Alg_102 (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, Alg_102 g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.SeparatedBasisData (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def prime_absolute_value_condition_2 : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g v →
    (∀ w, 0 < X.local_derivation_bound_1 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) ∧ der_108 v f ≠ 0 ∧
        X.local_derivation_bound_1 E Φ v w = rational_place_norm w (X.z.val (der_108 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) → rational_place_norm w (X.z.val (der_108 v f)) ≤ X.local_derivation_bound_1 E Φ v w) ∧
    (Function.support fun w => Real.log (X.local_derivation_bound_1 E Φ v w)).Finite ∧ |X.compact_chart_density_gluing E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.SeparatedBasisData g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.compact_chart_density_gluing E Φ v' = X.compact_chart_density_gluing E Φ v

def DerivationExtensionCriterion {X X' : AnalyticLocalSection} (ε : AnalyticLocalSection.GermEmbedding X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def span_base_change : Prop := ∀ (X X' : AnalyticLocalSection) (ε : AnalyticLocalSection.GermEmbedding X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.SeparatedBasisData g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.SeparatedBasisData (g + 1) v' ∧ DerivationExtensionCriterion ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.rational_derivation_family_condition g v → derivation_subspace_condition (Submodule.span X'.K (Set.range v')))

def absolute_value_poly_condition : Prop := ∀ (X X' : AnalyticLocalSection) (ε : AnalyticLocalSection.GermEmbedding X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.ArithmeticScaleConditions g (G g) J → X'.ArithmeticScaleConditions g' (G g') J → X.PrimePowerFiberScaling g Φ → X'.PrimePowerFiberScaling g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.SeparatedBasisData g v → X'.SeparatedBasisData g' v' → DerivationExtensionCriterion ε v v' → X.exists_large_parameter_threshold E Φ v ≤ X'.exists_large_parameter_threshold E Φ' v' + G g'

def prime_absolute_value_condition_3 : Prop := ∀ (X : AnalyticLocalSection) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.Pol_100 g → X.SeparatedBasisData g v → n ≤ g → (∀ i, Alg_102 g X.y (f i) ∧ Alg_102 g X.y (γ i)) →
  derivation_subspace_condition (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.SeparatedBasisData (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    derivation_subspace_condition (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, reflected_polynomial_derivation_bound f γ (b (.inl x)) = 0) ∧
    reflected_polynomial_derivation_bound f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, reflected_polynomial_derivation_bound f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => reflected_polynomial_derivation_bound f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def chart_density_inequality_of_place_bounds : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.ArithmeticScaleConditions g (G g) J →
  X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g b → n ≤ g → (∀ i, Alg_102 g X.y (f₀ i) ∧ Alg_102 g X.y (γ₀ i)) → t ≠ 0 →
  derivation_subspace_condition (Submodule.span X.K (Set.range b)) → (∀ x, reflected_polynomial_derivation_bound f₀ γ₀ (b (.inl x)) = 0) →
  reflected_polynomial_derivation_bound f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, reflected_polynomial_derivation_bound f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, reflected_polynomial_derivation_bound f γ (b x) = reflected_polynomial_derivation_bound f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k) ∧ Alg_102 g X.y (γ k) ∧ rational_place_norm w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.compact_chart_density_gluing E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.compact_chart_density_gluing E Φ b + G g

def prime_norm_condition : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, rational_place_norm w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def logarithmic_sum_condition : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (S : Finset X.K), X.Pol_100 g → subgroup_growth_condition g X.y S →
  ∃ Φ, X.PrimePowerFiberScaling (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def block_normalization_of_lift : Prop := ∀ G G', Lift G G' → prime_absolute_value_condition_8 G'
def determinant_bounds_of_block_normalization : Prop := ∀ G G', Lift G G' → prime_absolute_value_condition_8 G →
  hilbert_growth_bound_inl_restriction G' ∧ sq_hilbert_growth_bound_inl_restriction G' ∧ prime_absolute_value_compatibility G'
def prime_abs_of_extension_laws : Prop := AbsoluteValueExtensionLaws → prime_abs_condition
def local_prime_condition_2 : Prop := arithmetic_field_extension_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Pol_100.linear_system_solution_quot_size_bound G → prime_absolute_value_condition_4 G'
def local_jacobian_bounds_of_derivation_data : Prop := AbsoluteValueExtensionLaws → arithmetic_field_extension_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G →
  prime_absolute_value_condition_4 G → prime_absolute_value_condition_2 G'
def is_prime_absolute_value : Prop := arithmetic_field_extension_condition → FieldExtensionData.absolute_value_valuation_condition_1 → span_base_change
def absolute_value_poly_condition_of_lift : Prop := arithmetic_field_extension_condition → FieldExtensionData.absolute_value_valuation_condition_1 → prime_abs_condition → ∀ G G', Lift G G' →
  Pol_100.EquivariantRadialContraction G → prime_absolute_value_condition_4 G → prime_absolute_value_condition_2 G → prime_absolute_value_compatibility G → absolute_value_poly_condition G'
def adapted_basis_of_log_derivative_data : Prop := arithmetic_field_extension_condition → absolute_value_independence_condition → absolute_value_linear_condition → ∀ G G', Lift G G' →
  Pol_100.EquivariantRadialContraction G → prime_absolute_value_condition_4 G → prime_absolute_value_condition_3 G'
def prime_abs_value_condition_2 : Prop := AbsoluteValueExtensionLaws → prime_abs_condition → absolute_value_independence_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  ded_100 G → prime_absolute_value_condition_4 G → prime_absolute_value_condition_2 G → hilbert_growth_bound_inl_restriction G → sq_hilbert_growth_bound_inl_restriction G → chart_density_inequality_of_place_bounds G'
def rational_height_bound_of_extension_laws : Prop := AbsoluteValueExtensionLaws → prime_norm_condition
def local_prime_absolute_condition : Prop := ∀ G, absolute_value_poly_condition G → field_tower_condition_4 G
def prime_absolute_value_condition_15 : Prop := AbsoluteValueExtensionLaws → small_dual_vector_or_bounded_matrix → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → prime_absolute_value_condition_4 G →
  prime_absolute_value_condition_2 G → polynomial_system_elimination_condition G'
def arithmetic_polynomial_of_padic_section : Prop := wronskian_product_bounds_transfer → span_base_change → prime_norm_condition → logarithmic_sum_condition → ∀ G G₁ H G',
  PadicSectionData G G₁ H G' → Pol_100.EquivariantRadialContraction G → quot_of_size_height_bound G → ded_100 G → prime_absolute_value_condition_4 G → prime_absolute_value_condition_2 G →
  prime_absolute_value_condition_3 G → absolute_value_poly_condition G → chart_density_inequality_of_place_bounds G → arithmetic_polynomial_condition G₁ H → derivation_family_rank_reduction G G'

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
