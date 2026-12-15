module
public import P.PolynomialRingCondition_M34247

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

def residue_evaluation_condition : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    UltrafilterBoxFamily P b → UltrafilterBoxFamily P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → UltrafilterBoxFamily P b → UltrafilterBoxFamily Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, UltrafilterBoxFamily (P j) b) → UltrafilterBoxFamily (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def residue_polynomial_degree_condition : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def bounded_equations_for_universal_vanishing : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → height_polynomial_bound b W → height_polynomial_bound b D →
  height_polynomial_bound b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, Bounded_1 ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        eval_polynomial_mv_polynomial (algebraMap S S' ∘ c) t ϑ W = 0 → eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def polynomial_relation_of_degree_condition : Prop := residue_polynomial_degree_condition → bounded_equations_for_universal_vanishing

def polynomial_growth_condition : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), is_monotone_majorant a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Pol_100 ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ), height_polynomial_bound (G g) D ∧
      height_polynomial_bound (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : polynomial_family_index γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let eventually_one_le_weighted_norm_sq := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular_1 c' t ϑ → ∑ l, aeval (𝒮.exists_geometric_bound_of_generators c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.exists_geometric_bound_of_generators c' t ϑ l * 𝒮.extended_substitution c' t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0) l) = 0) ↔
          (eval_polynomial_mv_polynomial c' t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial eventually_one_le_weighted_norm_sq t ϑ D ≠ 0 → eval_polynomial_mv_polynomial eventually_one_le_weighted_norm_sq t ϑ P = 0))

def residue_polynomial_coefficient_condition : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), is_monotone_majorant a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Pol_100 ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ), height_polynomial_bound (G g) D ∧
      height_polynomial_bound (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : polynomial_family_index γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let eventually_one_le_weighted_norm_sq := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular_1 c' t ϑ → ∀ y, 𝒮.row_100 c' t ϑ I ≠ 0 →
            let v := 𝒮.extended_substitution c' t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.row_100 c' t ϑ I' / 𝒮.row_100 c' t ϑ I) (indexed_coordinate_mv_polynomial u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (eval_polynomial_mv_polynomial c' t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial eventually_one_le_weighted_norm_sq t ϑ D ≠ 0 → eval_polynomial_mv_polynomial eventually_one_le_weighted_norm_sq t ϑ P = 0))

def monic_substitution_filter_box_condition : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), is_monotone_majorant a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Pol_100 ρ g →
    UltrafilterBoxFamily (fun S _ _ c (u : polynomial_family_index γ σ s r n → S) => monic_system_substitution 𝒮 ρ c n (indexed_coordinate_family u) (indexed_coordinate_mv_polynomial u)) (G^[3] g)

def degree_condition_of_residue_evaluation : Prop := residue_evaluation_condition → bounded_equations_for_universal_vanishing → polynomial_growth_condition → residue_polynomial_coefficient_condition → monic_substitution_filter_box_condition

def polynomial_extension_condition_18 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), is_monotone_majorant a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Pol_100 ρ g →
    UltrafilterBoxFamily (fun S _ _ c (u : polynomial_family_index γ σ s r n → S) =>
      𝒮.Regular_1 c (filtered_witt_construction u) (polynomial_ring_condition_1 u) ∧ 𝒮.IntegralSubsetMonomials c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (indexed_coordinate_family u)) (G g)

def polynomial_relation_condition_9 : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : polynomial_family_index γ σ s r n → S) b I l k, (indexed_coordinate_mv_polynomial u b I l k).totalDegree ≤ n ∧
    ∀ α, (indexed_coordinate_mv_polynomial u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_loc_18741 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : polynomial_family_index γ σ s r n → S, indexed_coordinate_family u = z ∧ indexed_coordinate_mv_polynomial u = q ∧ filtered_witt_construction u = t₀ ∧ polynomial_ring_condition_1 u = h_loc_18741

def triangular_series_condition : Prop := residue_evaluation_condition → polynomial_relation_condition_9 → polynomial_extension_condition_18 → monic_substitution_filter_box_condition →
  ∀ a G G', SiegelGeneratorStep a G G' → number_field_integral_bound_2 a G'

def residue_specialization_condition : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), is_monotone_majorant a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.Pol_100 ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, height_polynomial_bound (G g) (D j) ∧ height_polynomial_bound (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular_1 c t ϑ → (∀ i, aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.exists_geometric_bound_of_generators c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          eval_polynomial_mv_polynomial (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def integral_extension_of_siegel_generator_step : Prop := bounded_equations_for_universal_vanishing → residue_specialization_condition → ∀ a G G', SiegelGeneratorStep a G G' → monic_system_regular_locus_equations a G'

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
