import P.BihomogeneousComplexityBounds_M40798
import P.EffectiveFormBoundMono_M87527

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht)
open w_arith.V.is_adapted_family (specialize witt_homogeneous_certificate TwistedHolomorphicRepresentation IndependentTriple pol_104 CompatiblePolynomialPresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open Fintype (card)

def polynomial_height_condition_64 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), SiegelGeneratorStep a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (EffectiveForm_1.FiniteIndexData.polynomial_specialization_condition_4.polynomial_complexity_bound_3 G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def factorization_condition : Prop := number_field_extension_condition_5 → logarithmic_height_finite_place_condition →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ IndependentTriple (σ ⊕ ν) φ) ℤ)
    (num : pol_104 ζ φ → MvPolynomial (Option γ ⊕ IndependentTriple (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, graded_configuration_bound I c → witt_family_condition 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), (∀ g, c' (some g) = c' none * c g) → witt_family_condition 𝒜 p n k e c →
    ∀ (τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, witt_homogeneous_certificate p _ n (specialize c' den) (fun l => specialize c' (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logarithmic_field_height F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (finset_spec ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ lie_hom_of_commutator (n' f s) ≤ finset_spec ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ finset_spec) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν₁ ∧ lie_hom_of_commutator (g f) ≤ N * J) ∧ finset_spec ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ lie_hom_of_commutator U ≤ N * J ∧ M ≠ 0 ∧
      lie_hom_of_commutator M ≤ N * logarithmic_field_height F ∧ lie_hom_of_commutator μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * finset_spec + place_selection_height β a b / finrank ℚ F ≤ log_residue_norm U + N * logarithmic_field_height F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ log_residue_norm (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k' < p → IsUnit (s M) →
      witt_homogeneous_certificate p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0))
        τ γ' e k') →
    TwistedHolomorphicRepresentation e (r * J) fun i => z (.inl (IndependentTriple.exists_torsion_scalar_translate i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  ExplicitInequalities_1.invariant_family_estimate_1 𝒜 I e B' δ C r ρ

def polynomial_generation_condition : Prop := polynomial_height_condition_64 → factorization_condition → bihomogeneous_height_condition

theorem arithmetic_polynomial_condition_of_parts (levels : polynomial_height_condition_64) (conclusion : factorization_condition)
    (parts : polynomial_generation_condition) : bihomogeneous_height_condition :=
  parts levels conclusion

end w_arith.RelativeForm_1
