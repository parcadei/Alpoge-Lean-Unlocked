import P.QuadraticGrowthSequence_M47429

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open MvPolynomial NumberField Module Matrix Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2
open Fintype (card)

def germ_size_and_index_card_sq_bounds : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2

def has_height_bound : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.exists_complementary_rank_minor (𝒢.D ∘ e) y).row

def germ_derivation_bound_of_embedding : Prop := absolute_value_integral_condition → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.GermEmbedding 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.derivation_family_bound X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def has_bounded_height : Prop := absolute_value_integral_condition → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.GermEmbedding 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 2 →
  (∀ l, 𝒢.EquivariantDomainMap X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.exists_complementary_rank_minor (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.exists_complementary_rank_minor 𝒢.D g).map (algebraMap F₀ F)

def germ_aeval_mem_and_map : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P

def evaluation_log_height_sum : Prop := hypersurface_condition → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, Bounded_1 g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J

def wronskian_and_arithmetic_scale_step : Prop := absolute_value_integral_condition → matrix_independence_hypothesis → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.Wro_100 (quadratic_growth_sequence a β) X L (depth a β * L) J →
    𝒢.ArithmeticScaleConditions (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) 6 ∧ 𝒢.ArithmeticScaleConditions (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) 2

def arithmetic_reconstruction_condition : Prop := exists_independent_minor_and_residue_lifts → arithmetic_scale_of_surjective_germ_embedding → absolute_value_integral_condition → integral_absolute_value_condition_4 → has_height_bound → germ_derivation_bound_of_embedding →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.GermEmbedding 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.ArithmeticScaleConditions (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.EquivariantDomainMap X L (c k)) → Function.Surjective ε.e →
  𝒢'.ScaleSeparationBounds (polynomial_size_bound_4 a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) ξ →
  bounded_algebraic_relation_1 (polynomial_size_bound_4 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, Bounded_1 (valuation_exponent_bound 0 (polynomial_size_bound_4 a β)) (τ l)) ∧
      𝒢'.ScaleSeparationBounds (2 * valuation_exponent_bound 0 (polynomial_size_bound_4 a β)) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) f ∧
      LinearIndependent F (𝒢'.exists_complementary_rank_minor (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.ResidueBasisLifts (quadratic_growth_sequence a β) (X ^ size (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def complementary_minor_base_change_condition : Prop := absolute_value_integral_condition → evaluation_log_height_sum → has_bounded_height → germ_aeval_mem_and_map →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.GermEmbedding 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  hypersurface_condition → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → quadratic_growth_sequence a β ≤ L →
  𝒢.ArithmeticScaleConditions (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) 2 →
  (∀ k, 𝒢.EquivariantDomainMap X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, Bounded_1 (valuation_exponent_bound 0 (polynomial_size_bound_4 a β)) (τ l)) →
  𝒢'.ScaleSeparationBounds (2 * valuation_exponent_bound 0 (polynomial_size_bound_4 a β)) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.exists_complementary_rank_minor (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.IterateUpperBound (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.exists_complementary_rank_minor (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.exists_complementary_rank_minor 𝒢.D f₀).map Rat.cast

def independent_lattice_frame_of_minor_bounds : Prop := absolute_value_integral_condition → independent_lattice_frame_bound → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.Wro_100 (quadratic_growth_sequence a β) X L (depth a β * L) J →
  𝒢.IterateUpperBound (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f₀).row →
    IndependentLatticeFrame (𝒢.z.val ∘ f₀) (𝒢.exists_complementary_rank_minor 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))

def arithmetic_polynomial_transfer : Prop := complementary_minor_place_bound → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.ResidueBasisLifts n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.exists_complementary_rank_minor u f = U.map Rat.cast → (∀ w i, filtered_witt_bound w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      place_element_condition N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.exists_complementary_rank_minor u ξ)

def field_polynomial_system_condition : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id

def place_element_condition_mono : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → place_element_condition N Λ x Z → place_element_condition N Λ' x Z

def quadratic_growth_log_budget : Prop := matrix_independence_hypothesis → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → quadratic_growth_sequence a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6)
    1 ≤ J ∧ 4 * (quadratic_growth_sequence a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
