module
public import P.EncardGeOfShortVector_M38007

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

structure Der_100 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  span_condition_1 : derivation_subspace_condition (Submodule.span K (Set.range b))
  left_span_condition : derivation_subspace_condition (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, reflected_polynomial_derivation_bound f g (b (.inl x)) = 0
  ne_zero : reflected_polynomial_derivation_bound f g (b (.inr ())) ≠ 0
  radical : ∀ a x, reflected_polynomial_derivation_bound f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  interpolation_bound_of_height : (Matrix.of fun a a' => reflected_polynomial_derivation_bound f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def field_family_pair_condition (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def span_base_change : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.GermEmbedding 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.derivation_family_bound X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.derivation_family_bound X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (derivation_subspace_condition (Submodule.span 𝒢.K (Set.range v)) → derivation_subspace_condition (Submodule.span 𝒢'.K (Set.range v')))

def exists_spanning_derivations_with_rank_conditions : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.ArithmeticScaleConditions a X L 4 → 𝒢.ScaleSeparationBounds a X L f → (∀ i, 𝒢.EquivariantDomainMap X L (g i)) → 𝒢.IndependentTriple X L v → derivation_subspace_condition W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IndependentTriple X (L + submodule_dimension_bound_of_span a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ Der_100 f g b

def prime_independence_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → filtered_witt_bound w 1 x u → filtered_witt_bound w 1 x u' → (∀ i, rational_place_norm w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    rational_place_norm w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def chart_density_inequality_of_place_bounds : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.ArithmeticScaleConditions a X L 4 → 𝒢.ScaleSeparationBounds a X L f → 𝒢.ScaleSeparationBounds a X L f₀ → (∀ i, 𝒢.EquivariantDomainMap X L (g₀ i)) → 𝒢.IndependentTriple X L b →
  LinearIndependent ℚ (𝒢.exists_complementary_rank_minor b f).row → Der_100 f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  ContractingGradedExpansion (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (reflected_polynomial_derivation_bound f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, reflected_polynomial_derivation_bound (f ∘ I) γ (b x) = reflected_polynomial_derivation_bound f₀ g₀ (b x)) ∧ field_family_pair_condition R f γ ∧
    ∀ i, 𝒢.EquivariantDomainMap X L (γ i) ∧ (rational_place_norm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    rational_matrix_bound_3 (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor (b ∘ .inl ∘ .inl) f) (𝒢.exists_complementary_rank_minor (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def prime_rank_condition : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.exists_complementary_rank_minor v f
  𝒢.ArithmeticScaleConditions a X L 4 → R ≤ a → 𝒢.ScaleSeparationBounds a X L f → 𝒢.IndependentTriple X L v → (∀ i, 𝒢.EquivariantDomainMap X L (g i)) →
  (∀ I, (jacobian_minor x V I).det ≠ 0 → logHeight ((jacobian_minor x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.ScaleSeparationBounds (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + submodule_dimension_bound_of_span a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (jacobian_minor x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (jacobian_minor x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, reflected_polynomial_derivation_bound (f ∘ I) γ (v i) = g i) ∧ field_family_pair_condition R f' γ

def is_prime_absolute_value : Prop := absolute_value_integral_condition → integral_absolute_value_condition_4 → span_base_change
def finite_span_reduction : Prop := absolute_value_independence_condition → absolute_value_linear_condition → absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_spanning_derivations_with_rank_conditions
def prime_independence_of_absolute_value_independence : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → graded_expansion_absolute_value_independence → prime_independence_condition
def prime_abs_value_condition_2 : Prop := absolute_value_independence_condition → is_surjective_mod_prime.AbsoluteValueExtensionLaws → independence_bound_2 → absolute_independence_bound → absolute_value_integral_condition → polynomial_family_hypothesis_2 →
  prime_independence_condition → chart_density_inequality_of_place_bounds
def prime_linear_independence_condition_1 : Prop := absolute_value_integral_condition → exists_diagonal_derivations → prime_rank_condition
def is_independent_mod_prime : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → graded_expansion_absolute_value_independence → valuation_comparison_hypothesis → rational_matrix_bound_transfer_and_empty_rows → independence_bound_2 → absolute_value_independence_condition_2 → padic_valuation_exceptional_prime_bound →
  absolute_value_integral_condition → polynomial_family_hypothesis_2 → integral_absolute_value_condition_4 → arithmetic_polynomial_condition → FiniteIndexData → exists_diagonal_derivations → span_base_change → exists_spanning_derivations_with_rank_conditions →
  chart_density_inequality_of_place_bounds → prime_rank_condition → matrix_independence_condition_2

end w_arith.V.number_field_polynomial_2
