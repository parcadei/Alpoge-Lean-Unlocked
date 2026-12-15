import P.DifferentialWeierstrassCoordinates_M32608

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Algebra Ω L] [Algebra base_field L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : CompatibleLieCongruences base_field)
def IntegralMatrixHypotheses (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [LocalAutomorphismCompatibility (W Ω p) (W R p)], (RationalSymplecticTransport (W R p) →+ RationalSymplecticTransport (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] C j J, CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def exists_finite_iterate_representatives (V : Submodule Ω R) (p : ℕ) (F : Set (RationalSymplecticTransport (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ derivation_residue_set _ g ∈ F}
def finite_index_span_condition (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [LocalAutomorphismCompatibility (W Ω p) (W L p)] (T : Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = derivation_residue_set _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ derivation_residue_set (W L p) '' M}
def filtered_span_condition (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  IntegralMatrixHypotheses W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V ^ (J - i) * disjoint_average_norm_dist_bounds _ _ (K i), C g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V
def LocalMatrixAlgebraData (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  IntegralMatrixHypotheses W t y m N fun p _ C J => polynomial_variable_condition_1 p (derivation_residue_set _ ∘ y) C (disjoint_average_norm_dist_bounds (W Ω p) (W R p) E ^ J * disjoint_average_norm_dist_bounds _ _ K) (disjoint_average_norm_dist_bounds _ _ E)
end
def submodule_descent_condition : Prop := derivation_tower_condition base_field fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, CompatibleValuationFamily W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), PadicComplexRealization Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ map_aeval_eq_zero_of_ker_le Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → LocalMatrixAlgebraData W t y m (e * l) (GermExpressionBound Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def intermediate_field_span_condition_1 : Prop := derivation_tower_condition base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, CompatibleValuationFamily W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ PairedRepresentationBounds D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, PairedRepresentationBounds D (m * (N + i)) (fun _ => 1) g) → filtered_span_condition W t y m N ρ V K
def submodule_rank_condition : Prop := derivation_tower_condition base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, CompatibleValuationFamily W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → ProjectiveKobayashiChain (D' <| .inl ·) V K ρ → filtered_span_condition W t y m N ρ V K → LocalMatrixAlgebraData W t y m N E (K 0) →
  IntegralMatrixHypotheses W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p))) (n : ℕ → ℕ), F 0 = disjoint_average_norm_dist_bounds _ _ E ∧ ∀ a, n a ≤ ρ ∧ disjoint_average_norm_dist_bounds _ _ E ≤ F a ∧ F a ≤ disjoint_average_norm_dist_bounds _ _ V ∧
    matrix_row_condition p (derivation_residue_set _ ∘ y) C (F a ^ (J - n a) * disjoint_average_norm_dist_bounds _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def submodule_extension_condition : Prop := derivation_tower_condition base_field fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, CompatibleValuationFamily W → ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule base_field L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)], finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p (disjoint_average_norm_dist_bounds (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule base_field L), range t ⊆ range b → filtered_span_condition W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, Num_100 base_field t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, Num_100 base_field t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule base_field L, M'.FG ∧
      (∀ g ∈ M', Num_100 base_field t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      IntegralMatrixHypotheses W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, ∀ F' ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, matrix_row_condition p (derivation_residue_set _ ∘ y) C (F ^ (J - i) * disjoint_average_norm_dist_bounds _ _ (K i)) F' →
        finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F) M → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F') M'
def intermediate_field_span_condition_2 : Prop := dehomogenization_coeff_spec_1 → etale_solution_closure_laws → differential_span_height_comparison → intermediate_field_valuation_extension_condition_2 → prime_power_window_valuation_extension_condition → uniform_valuation_condition → complex_family_condition → absolute_value_bound_statement → submodule_descent_condition → intermediate_field_span_condition_1 → submodule_rank_condition → submodule_extension_condition → number_field_valuation_criterion
end UniformBounds_1
