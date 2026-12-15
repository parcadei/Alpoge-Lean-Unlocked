import P.DisjointAverageNormDistBounds_M97399
import P.InvariantSiegelFamily_M99437
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation
open IntermediateField Filter ValuedFieldExtensions_6 Submodule
open DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
noncomputable section
variable (k : Type) [Field k]
class BoundedProductRing (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev CompatibleLieCongruences := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure CompatibleValuationFamily (W : CompatibleLieCongruences k) : Prop where
  exists_galois_equivariant_injection : ∀ᶠ p in InseparableResidueComparison, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [BoundedProductRing k K] (a : K), ∀ᶠ p in InseparableResidueComparison, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [BoundedProductRing k K] [Algebra k K'] [BoundedProductRing k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in InseparableResidueComparison, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [BoundedProductRing k K] [Algebra k K'] [BoundedProductRing k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], LinearIndependent (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) ∘ g)
  exists_bounded_specializations : ∀ (K ι : Type) [Field K] [Algebra k K] [BoundedProductRing k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W k p) (W K p)], AlgebraicIndependent (RationalSymplecticTransport (W k p)) (derivation_residue_set (W K p) ∘ z)
def uniform_valuative_condition : Prop := ∃ W : CompatibleLieCongruences k, CompatibleValuationFamily W
def holds_in_bounded_towers (P : ∀ (_ : CompatibleLieCongruences k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [BoundedProductRing k K] [Algebra k K'] [BoundedProductRing k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : CompatibleLieCongruences k, CompatibleValuationFamily W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [BoundedProductRing k K] [Algebra k K'] [BoundedProductRing k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def prime_power_window_extension_condition : Prop := holds_in_bounded_towers k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in InseparableResidueComparison, Nonempty (LocalAutomorphismCompatibility (W K p) (W K' p)) ∧ CharP (RationalSymplecticTransport (W K p)) p ∧ PerfectField (RationalSymplecticTransport (W k p))) ∧
  (∀ p [LocalAutomorphismCompatibility (W K p) (W K' p)] U a, a ∈ disjoint_average_norm_dist_bounds (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ derivation_residue_set _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (span K s) = span _ (derivation_residue_set _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (U * U') = disjoint_average_norm_dist_bounds _ _ U * disjoint_average_norm_dist_bounds _ _ U' ∧
    disjoint_average_norm_dist_bounds (W K p) (W K' p) (U ⊔ U') = disjoint_average_norm_dist_bounds _ _ U ⊔ disjoint_average_norm_dist_bounds _ _ U' ∧ (disjoint_average_norm_dist_bounds (W K p) (W K' p) U ≤ disjoint_average_norm_dist_bounds _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in InseparableResidueComparison, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (derivation_residue_set (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ derivation_residue_set (W K' p) g' = derivation_residue_set _ g)
def valuation_lifting_condition_15 : Prop := holds_in_bounded_towers k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)],
    Module.finrank (RationalSymplecticTransport (W K p)) (RationalSymplecticTransport (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (RationalSymplecticTransport (W K p)) _ (derivation_residue_set (W K' p) a) = derivation_residue_set _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, DifferentialGeneratingSystem (k := k) z D → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W k p) (W K p)],
    ∃ D', DifferentialGeneratingSystem (k := RationalSymplecticTransport (W k p)) (derivation_residue_set (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (derivation_residue_set _ a) = derivation_residue_set _ (D i a)
def local_coordinate_bound_of_large_subset : Prop := ∀ W : CompatibleLieCongruences k, CompatibleValuationFamily W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [BoundedProductRing k Ω] [Algebra k Y] [BoundedProductRing k Y] [Algebra k R] [BoundedProductRing k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : HeightGrowthBounds ν Ω Y R), S.AffineRelationSystem k → S.Full_1 a n e → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Ω p) (W Y p)] [LocalAutomorphismCompatibility (W Y p) (W R p)]
    [LocalAutomorphismCompatibility (W k p) (W Ω p)] [LocalAutomorphismCompatibility (W k p) (W Y p)] [LocalAutomorphismCompatibility (W k p) (W R p)], ∃ S' : HeightGrowthBounds ν (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W Y p)) (RationalSymplecticTransport (W R p)),
      S'.AffineRelationSystem (RationalSymplecticTransport (W k p)) ∧ S'.Full_1 a n e ∧ S'.t = derivation_residue_set _ ∘ S.t ∧ S'.y = derivation_residue_set _ ∘ S.y ∧ S'.x = derivation_residue_set _ ∘ S.x ∧ S'.E n a = disjoint_average_norm_dist_bounds _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [BoundedProductRing k L] [Fintype σ] [DecidableEq σ]
def Num_100 (W : CompatibleLieCongruences k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W k p) (W L p)] C, CartierOperatorData p (derivation_residue_set (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ disjoint_average_norm_dist_bounds (W k p) (W L p) G ^ j * disjoint_average_norm_dist_bounds _ _ (H r), C g ∈ derivation_residue_set (W L p) '' U
variable (k) in
def Isr_100 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def bounded_product_principle (P : ∀ {L σ : Type} [Field L] [Algebra k L] [BoundedProductRing k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : CompatibleLieCongruences k, CompatibleValuationFamily W → ∀ (L σ : Type) [Field L] [Algebra k L] [BoundedProductRing k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  DifferentialGeneratingSystem (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (Num_100 W z s G I H)
def period_tuple_condition : Prop := bounded_product_principle k fun {L _ _ _ _ _ _} _ _ _ _ _ PairedRepresentationBounds => ∃ M : Submodule k L, M.FG ∧ PairedRepresentationBounds M
def prime_field_principle : Prop := bounded_product_principle k fun {L _ _ _ _ _ _} z s G I H PairedRepresentationBounds => ∀ (M : Submodule k L) O u i D (w : L), M.FG → PairedRepresentationBounds M → DifferentialGeneratingSystem (k := k) u D → Isr_100 k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * exists_section_derivative_matrix D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * exists_section_derivative_matrix D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, PairedRepresentationBounds M'
def polynomial_degree_condition_11 : Prop := bounded_product_principle k fun {L _ _ _ _ _ _} _ _ _ _ _ PairedRepresentationBounds => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [BoundedProductRing k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → PairedRepresentationBounds M → PairedRepresentationBounds U → PairedRepresentationBounds (M ∩ U)
def projection_growth_bound : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, DifferentialGeneratingSystem (k := k) u D → Isr_100 k O u i →
  O.valuation (exists_section_derivative_matrix D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (exists_section_derivative_matrix D z * u i) < 1)
def valuation_controlled_spanning_set : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [BoundedProductRing k Ω] [Algebra k Y] [BoundedProductRing k Y] [Algebra k R] [BoundedProductRing k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : HeightGrowthBounds ν Ω Y R), S.AffineRelationSystem k → S.Full_1 a n e → ∀ (L : Type) [Field L] [Algebra k L] [BoundedProductRing k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, DifferentialGeneratingSystem (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → sup_coordinate_valuation O S.x ^ s ≤ sup_coordinate_valuation O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, DifferentialGeneratingSystem (k := k) u D → Isr_100 k O u i →
    O.valuation (g * exists_section_derivative_matrix D (S.Z ι) * u i) ^ s < max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, sup_coordinate_valuation O (ι j ∘ X) ^ a
def valuation_subextension_condition : Prop := cartier_operator_data_existence → theta_valuation_condition → polynomial_atlas_analytic_regularity → uniform_valuative_condition k → prime_power_window_extension_condition k → valuation_lifting_condition_15 k → local_coordinate_bound_of_large_subset k → period_tuple_condition k → prime_field_principle k → polynomial_degree_condition_11 k → projection_growth_bound k → valuation_controlled_spanning_set k
def BoundedProjectionData (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def strict_coordinate_valuation_product_bound : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : HeightGrowthBounds ν Ω Y R), BoundedProjectionData Ω Y → BoundedProjectionData Ω R → S.AffineRelationSystem ℚ → S.Full_1 a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), BoundedProjectionData Ω L → (∃ D, DifferentialGeneratingSystem (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → sup_coordinate_valuation O S.x ^ s ≤ sup_coordinate_valuation O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, DifferentialGeneratingSystem (k := ℚ) u D → DifferentialGeneratingSystem.Isr_100 O u i →
    O.valuation (g * exists_section_derivative_matrix D (S.Z ι) * u i) ^ s < max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, sup_coordinate_valuation O (ι j ∘ X) ^ a
def intermediate_field_valuation_condition_23 : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], valuation_controlled_spanning_set k) → strict_coordinate_valuation_product_bound
def valuation_tower_condition_2 : Prop := complex_family_condition → strict_coordinate_valuation_product_bound → S.affine_relation_valuation_condition

end
end ValuedFieldExtensions_3.valuation_tuple_relation
