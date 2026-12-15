module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

def ApproximateRootTranslations.TranslationTestFamily.root_translation_condition {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : ApproximateRootTranslations g n n' ι B S R K}
    (μ : 𝒟.TranslationTestFamily J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.exists_polynomial_of_independent_ratios n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.translation_linear_map (z j))).det = 0

def det_eq_zero_of_fixed_column_minors_eq_zero : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def polynomial_coefficient_condition_12 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)
    (μ : 𝒟.TranslationTestFamily J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.root_translation_condition r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.specialization_at_marked_point y (𝒟.translation_linear_map z))) →
      μ.principal_minor_matrix y β γ u = μ.principal_minor_matrix y β γ u'

def polynomial_family_hypothesis_3 : Prop := det_eq_zero_of_fixed_column_minors_eq_zero → polynomial_coefficient_condition_12

def polynomial_degree_condition_29 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (μ : 𝒟.TranslationTestFamily J L),
    Module.rank R (𝒟.exists_polynomial_of_independent_ratios n) ≤ r + 1 → μ.root_translation_condition r

def polynomial_bound_hypothesis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)
    (h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K') (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (μ : 𝒟.TranslationTestFamily J L)
    (μ' : h_arg_11444.TranslationTestFamily J L) (u v : R') (f : σ → B) (W : B) (F : ScaledCoordinateDerivations ℤ f W) (δ : B → R)
    (h_arg_4253 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) (δ' : B → R') (h_loc_19683 : Fin g → h_arg_11444.filtered_piece_le_homogeneous_image)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.root_translation_condition r →
    μ.derivation_compatible_at μ' φ u v → FrobeniusDerivation p 𝒟.base 1 δ → 𝒟.scaled_translation_derivation p F δ h_arg_4253 ϖ →
    FrobeniusDerivation p (φ.map_additive_coeffs.comp 𝒟.base) 1 δ' → φ.lift_compatibility p 1 δ' h_loc_19683 →
      eval₂ φ.map_additive_coeffs (fun i => δ' (f i)) (μ.polynomial β γ h_arg_4253 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.map_additive_coeffs (𝒟.base W) ^ (p * g) *
          μ'.principal_minor_matrix (RingHom.id R') β γ fun a => μ'.specialization_at_marked_point (RingHom.id R') (h_loc_19683 a)

def root_translation_polynomial_degree_condition : Prop := scaled_derivation_expansion → matrix_family_continuity_condition → polynomial_transfer_principle → polynomial_coefficient_condition_12 → polynomial_bound_hypothesis

def residue_power_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (μ : 𝒟.TranslationTestFamily J L)
    (f f' : σ → B) (W W' : B) (F : ScaledCoordinateDerivations ℤ f W) (F' : ScaledCoordinateDerivations ℤ f' W') (δ : B → R)
    (h_arg_4253 h_arg_3325 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ h_loc_19683 : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.root_translation_condition r →
    FrobeniusDerivation p 𝒟.base 1 δ → 𝒟.scaled_translation_derivation p F δ h_arg_4253 ϖ → 𝒟.scaled_translation_derivation p F' δ h_arg_3325 h_loc_19683 →
    FrobeniusDerivation p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ h_arg_4253 ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ h_arg_3325 h_loc_19683)

def polynomial_coefficient_condition_43 : Prop :=
  scaled_derivation_expansion → matrix_family_continuity_condition → polynomial_transfer_principle → polynomial_coefficient_condition_12 → residue_power_condition

def mv_polynomial_ext_of_eval_on_infinite_field : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def mixed_polynomial_condition : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def analytic_polynomial_reduction_1 : Prop := mv_polynomial_ext_of_eval_on_infinite_field → mixed_polynomial_condition

end w_arith.AbelianHeights_1.valuation_level_condition
