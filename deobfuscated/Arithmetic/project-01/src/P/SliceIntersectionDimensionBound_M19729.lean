module
public import P.ReconstructionMatrixData_M46326
public import P.PolynomialFactorizationOfPrimeRing_M29338

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

variable {k E Θ : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k}

abbrev DiscreteScaleBounds (𝒮 : SmoothHomogeneousPresentation k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.CommonFormallyEtaleHypersurfaceChart)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T)

def slice_intersection_dimension_bound (l : DiscreteScaleBounds 𝒮) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.binary_polynomial_map_1.form (l.2 i) (j.elim ω fun b => M.approximate_translations_of_small_range.translation_linear_map (M.binary_polynomial_map_1.func (l.1 b)))).det

def filtered_coordinate_map_1 (p : ℕ) (l : DiscreteScaleBounds 𝒮) (η : Fin 𝒮.dim → M.polynomial_ring_eq) (ϖ : Fin 𝒮.dim → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : T :=
  ∑ a, M.approximate_translations_of_small_range.base (η a) ^ p * slice_intersection_dimension_bound M l (ϖ a)

def frame_coordinate_compatibility (p : ℕ) (η : E → Fin 𝒮.dim → M.polynomial_ring_eq) (P₀ : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → T)
    (P : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.polynomial_ring_eq → T) (h_arg_4253 : 𝒮.Frame → Fin 𝒮.dim → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image), FrobeniusDerivation p M.approximate_translations_of_small_range.base 1 δ ∧
    (∀ f, M.approximate_translations_of_small_range.scaled_translation_derivation p (M.univariate_coordinate_grading f) δ (h_arg_4253 f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = filtered_coordinate_map_1 M p l (η e) (h_arg_4253 f) ∧ ∀ i, P l f e i = filtered_coordinate_map_1 M p l (η e) (ϖ f i)
end Model

def prime_matrix_condition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : SmoothHomogeneousPresentation k) (M : ProjectiveImageCriterion 𝒮 T) (M' : ProjectiveImageCriterion 𝒮 T')
  (φ : M.approximate_translations_of_small_range.RootTranslationMorphism_1 M'.approximate_translations_of_small_range) (η : E → _) (η' : E → Fin 𝒮.dim → M'.polynomial_ring_eq) (u v s : T') P₀ P δ' h_loc_19683,
  frame_coordinate_compatibility M p η P₀ P → M.binary_polynomial_map_1.derivation_compatible_at M'.binary_polynomial_map_1 φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.map_additive_coeffs (M.approximate_translations_of_small_range.base (η e i))) = fun i => s * M'.approximate_translations_of_small_range.base (η' e i)) →
  FrobeniusDerivation p (φ.map_additive_coeffs.comp M.approximate_translations_of_small_range.base) 1 δ' → φ.lift_compatibility p 1 δ' h_loc_19683 → ∀ l f e,
    φ.map_additive_coeffs (P₀ l f e) + ∑ i, φ.map_additive_coeffs (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.map_additive_coeffs (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * filtered_coordinate_map_1 M' p l (η' e) h_loc_19683

def frobenius_lift_compatibility_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.filtered_piece_le_homogeneous_image,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.local_ideal_lift c, d c z ∈ 𝒟.local_ideal_lift c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.coordinate_derivations_1 a z)) →
        𝒟.lift_compatibility p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : PolynomialReconstructionConditions 𝒮} {Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim}

def frame_reduction_condition (η : ReconstructionMatrixData 𝒜 Λ) (p : ℕ) (P₀ : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  frame_coordinate_compatibility 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, frame_coordinate_compatibility (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def reconstruction_condition (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : SmoothHomogeneousPresentation k}
    {𝒜 : PolynomialReconstructionConditions 𝒮} {Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim}, ReconstructionMatrixData 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : SmoothHomogeneousPresentation k) (𝒜 : PolynomialReconstructionConditions 𝒮) (Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim) (η : ReconstructionMatrixData 𝒜 Λ), p ≠ 2 → Q p η

def frame_reduction_existence : Prop := reconstruction_condition fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, frame_reduction_condition η p P₀ P
def prime_bound : Prop := reconstruction_condition fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, frame_reduction_condition η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.constant_zero + (𝒮.rank + 1) * 𝒮.degree_growth_parameter_bound = b → polynomial_order_condition_1 p b P₀ P
def has_prime_rank_condition : Prop := reconstruction_condition fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, frame_reduction_condition η p P₀ P →
  polynomial_scaling_condition Λ p P₀ P ∧ polynomial_prime_condition_8 𝒜 p P₀ P
def prime_hypothesis : Prop := reconstruction_condition fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, frame_reduction_condition η p P₀ P → ring_element_condition_1 𝒜 Λ p P
def has_full_rank_mod_prime : Prop := reconstruction_condition fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, frame_reduction_condition η p P₀ P → algebraic_degree_condition 𝒜 Λ P₀ P

def is_invertible_mod_prime : Prop := prime_matrix_condition_10 → frame_reduction_existence
def prime_bound_of_prime_matrix_condition : Prop := prime_matrix_condition_10 → prime_bound
def prime_hypothesis_of_matrix_property : Prop := frobenius_lift_compatibility_1 → prime_hypothesis

theorem finite_prime_condition_of_full_rank (h₁ : frame_reduction_existence) (h₂ : prime_bound) (h₃ : has_prime_rank_condition) (h₄ : prime_hypothesis)
    (h₅ : has_full_rank_mod_prime) : polynomial_growth_bound_12 := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion
