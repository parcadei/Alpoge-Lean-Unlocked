module
public import P.LocalizedPolynomialAdjoinRoot_M80466
public import P.ExistsBoundAfterMatrixMap_M08993

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

def exists_independent_minor_and_residue_lifts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R)
    (δ : B → R), FrobeniusDerivation p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, FrobeniusDerivation p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.local_ideal_lift c, δ' v ∈ 𝒟.exists_chart_for_parameter_fiber c

def valuation_absolute_value_property : Prop := polynomial_filtration_hypothesis → exists_independent_minor_and_residue_lifts

def coordinate_derivation_frobenius_decomposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (π : S →+* A) (h : S → A), FrobeniusDerivation p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.coordinate_derivations_1 a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.coordinate_derivations_1 b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def polynomial_system_condition_11 : Prop := polynomial_degree_condition_89 → coordinate_derivation_frobenius_decomposition

def exists_frobenius_derivation_reduction_lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R)
    (δ : B → R), FrobeniusDerivation p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.CompatibleReductionLift p ε δ δ'

def theta_embedding_condition : Prop := exists_independent_minor_and_residue_lifts → coordinate_derivation_frobenius_decomposition → exists_frobenius_derivation_reduction_lift

def lift_compatibility_of_reduction_lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.CompatibleReductionLift p ε δ δ' → ∃ ϖ : Fin g → 𝒟.filtered_piece_le_homogeneous_image, 𝒟.lift_compatibility p ε δ ϖ

def auxiliary_polynomial_condition_1 : Prop := derivation_compare_local_sections_1 → coordinate_derivation_frobenius_decomposition → lift_compatibility_of_reduction_lift

def matrix_family_continuity_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K') (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ε' : R') (δ' : B → R')
    (h_loc_19683 : Fin g → h_arg_11444.filtered_piece_le_homogeneous_image) (t : I → R') (w : R'),
    (∀ i, 𝒟.lift_compatibility p (ε i) (δ i) (ϖ i)) → φ.lift_compatibility p ε' δ' h_loc_19683 →
    w * ε' = ∑ i, t i * φ.map_additive_coeffs (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.map_additive_coeffs (δ i b)) →
      ∀ a, ∃ z : h_arg_11444.exists_polynomial_of_independent_ratios n, w • ∑ c, φ.matrix c a ^ p • h_loc_19683 c =
        ∑ i, t i • φ.push (ϖ i a) + h_arg_11444.translation_linear_map z

def prime_congruence_condition_2 : Prop := coordinate_derivation_frobenius_decomposition → matrix_family_continuity_condition

def field_expansion_with_fiber_coefficients : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.exists_chart_for_parameter_fiber c, E z ∈ 𝒟.exists_chart_for_parameter_fiber c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.exists_chart_for_parameter_fiber c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def exists_translation_annihilating_lift_coordinates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.filtered_piece_le_homogeneous_image →ₗ[R] 𝒟.exists_chart_for_parameter_fiber 𝒟.origin, (∀ b z, Ψ b (𝒟.translation_linear_map z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.lift_compatibility p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def polynomial_evaluation_condition_3 : Prop := polynomial_evaluation_condition_37 → polynomial_relation_condition_29 → field_expansion_with_fiber_coefficients → exists_translation_annihilating_lift_coordinates

def polynomial_transfer_principle : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (μ : 𝒟.TranslationTestFamily J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.principal_minor_matrix y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.principal_minor_matrix y β γ u

def principal_minor_invariant_under_translation : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)
    (μ : 𝒟.TranslationTestFamily J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.exists_polynomial_of_independent_ratios n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.specialization_at_marked_point y (𝒟.translation_linear_map z))) →
      μ.principal_minor_matrix y β γ u = μ.principal_minor_matrix y β γ u'

def polynomial_degree_condition_91 : Prop := wronskian_condition → principal_minor_invariant_under_translation

def exists_nonvanishing_translation_polynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (μ : 𝒟.TranslationTestFamily J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (h_arg_4253 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) (y : R →+* A) (t : σ → A)
    (e : 𝒟.exists_chart_for_parameter_fiber 𝒟.origin →+* A) (β : Fin r → J), μ.MatrixSplittingConditions → 𝒟.lift_compatibility p ε δ₀ h_arg_4253 →
    (∀ s, 𝒟.lift_compatibility p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.specialization_at_marked_point y (𝒟.translation_linear_map (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ h_arg_4253 ϖ) ≠ 0

def polynomial_support_condition_12 : Prop := exists_translation_annihilating_lift_coordinates → polynomial_embedding_condition_2 → exists_nonvanishing_translation_polynomial

def scaled_derivation_expansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : ScaledCoordinateDerivations ℤ f W) (π : B →+* R) (δ : B → R),
    FrobeniusDerivation p π 1 δ →
      FrobeniusDerivation p π (π W ^ p) (F.scaled_derivation_value_1 p π δ) ∧ (∀ i, FrobeniusDerivation p π 0 (F.scaled_derivation_value p π i)) ∧
      (∀ j, F.scaled_derivation_value_1 p π δ (f j) = 0) ∧
      (∀ i j, F.scaled_derivation_value p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        FrobeniusDerivation p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.scaled_derivation_value_1 p π δ b) + ∑ i, δ' (f i) * x (F.scaled_derivation_value p π i b)

def polynomial_derivation_condition_6 : Prop := polynomial_degree_condition_89 → scaled_derivation_expansion

def exists_adjusted_frobenius_lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)
    (Γ : 𝒟.CompatibleDegreeFamilies) (φ : 𝒟.RootTranslationMorphism_1 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.filtered_piece_le_homogeneous_image),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.lift_compatibility p 1 δ ϖ → ∃ δ' : B → R, FrobeniusDerivation p (φ.map_additive_coeffs.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.graded_pieces 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.lift_compatibility p 1 δ' ϖ

def polynomial_relation_condition_50 : Prop := localized_polynomial_adjoin_root → derivation_compare_local_sections_1 → exists_adjusted_frobenius_lift

def is_etale_polynomial_presentation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)
    (h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K') (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (μ : 𝒟.TranslationTestFamily J L)
    (μ' : h_arg_11444.TranslationTestFamily J L) (u v : R') (f : σ → B) (W : B) (F : ScaledCoordinateDerivations ℤ f W) (δ : B → R)
    (h_arg_4253 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) (δ' : B → R') (h_loc_19683 : Fin g → h_arg_11444.filtered_piece_le_homogeneous_image)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (h_arg_11444.exists_polynomial_of_independent_ratios n) ≤ r + 1 →
    μ.derivation_compatible_at μ' φ u v → FrobeniusDerivation p 𝒟.base 1 δ → 𝒟.scaled_translation_derivation p F δ h_arg_4253 ϖ →
    FrobeniusDerivation p (φ.map_additive_coeffs.comp 𝒟.base) 1 δ' → φ.lift_compatibility p 1 δ' h_loc_19683 →
      MvPolynomial.eval₂ φ.map_additive_coeffs (fun i => δ' (f i)) (μ.polynomial β γ h_arg_4253 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.map_additive_coeffs (𝒟.base W) ^ (p * g) *
          μ'.principal_minor_matrix (RingHom.id R') β γ fun a => μ'.specialization_at_marked_point (RingHom.id R') (h_loc_19683 a)

def polynomial_coefficient_condition_54 : Prop := scaled_derivation_expansion → matrix_family_continuity_condition → polynomial_transfer_principle → principal_minor_invariant_under_translation → is_etale_polynomial_presentation

def multivariate_degree_condition_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (μ : 𝒟.TranslationTestFamily J L)
    (f f' : σ → B) (W W' : B) (F : ScaledCoordinateDerivations ℤ f W) (F' : ScaledCoordinateDerivations ℤ f' W') (δ : B → R)
    (h_arg_4253 h_arg_3325 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ h_loc_19683 : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.exists_polynomial_of_independent_ratios n) ≤ r + 1 →
    FrobeniusDerivation p 𝒟.base 1 δ → 𝒟.scaled_translation_derivation p F δ h_arg_4253 ϖ → 𝒟.scaled_translation_derivation p F' δ h_arg_3325 h_loc_19683 →
    FrobeniusDerivation p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ h_arg_4253 ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ h_arg_3325 h_loc_19683)

def polynomial_support_condition_35 : Prop := scaled_derivation_expansion → matrix_family_continuity_condition → polynomial_transfer_principle → principal_minor_invariant_under_translation → multivariate_degree_condition_28

end w_arith.AbelianHeights_1.valuation_level_condition
