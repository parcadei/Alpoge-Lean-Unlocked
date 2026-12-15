module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound
open NumberField IsDedekindDomain Module
open scoped Nat

def derivation_rank_field_extension_bound {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (evaluation_field hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → Der_100 g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    specialized_rank_value hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) /
      specialized_rank_value hM ρ (a 0) ∈ O) ∧
    AnalyticGroupCoordinatesAtOne w' O fun i => (specialized_rank_value hM ρ (a i.succ) / specialized_rank_value hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def dedekind_ideal_condition_13 : Prop := base_change_volume_forms_proportional →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : Der_100 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (m m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → affine_model_bound_condition hM ρ y m₀ N₁ →
    m.gram_form_eq_quadratic_of_sum = algebraMap L (evaluation_field hM ρ) a • m₀.gram_form_eq_quadratic_of_sum →
    (∀ x : evaluation_field hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (evaluation_field hM ρ) K'] (j : L →+* L'),
      IsCompositum_1 j (algebraMap L (evaluation_field hM ρ)) (algebraMap L' K')
        (algebraMap (evaluation_field hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), derivation_rank_field_extension_bound hM ρ δ K' w' →
      ∀ c ∈ smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def arithmetic_dedekind_extension_condition : Prop := number_field_integrality_condition_3 → number_field_integral_extension_condition → exists_smooth_local_coordinates →
  number_ring_factorization → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (standard_derivation_conditions hM)) ≠ 0 → rank_evaluation_degree_condition hM ρ δ →
    (∀ x : evaluation_field hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → evaluation_field hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      Eventually_1 L (evaluation_field hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (evaluation_field hM ρ) K').comp (algebraMap L (evaluation_field hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace_1 L L' _ _ _ _ j.toAlgebra w w') →
          derivation_rank_field_extension_bound hM ρ δ K' w'

def place_bound_under_extension : Prop := number_field_integral_extension_condition → number_ring_factorization → strict_power_series_frobenius_lift → dedekind_prime_extension_condition → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (standard_derivation_conditions hM)) ≠ 0 → rank_evaluation_degree_condition hM ρ δ →
    (∀ x : evaluation_field hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → evaluation_field hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      Eventually_1 L (evaluation_field hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (evaluation_field hM ρ) K').comp (algebraMap L (evaluation_field hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace_1 L L' _ _ _ _ j.toAlgebra w w' →
          derivation_rank_field_extension_bound hM ρ δ K' w'

def conductor_condition : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  Eventually_1 L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace_1 L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, Eventually_1 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace_1 L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  Eventually_1 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound
