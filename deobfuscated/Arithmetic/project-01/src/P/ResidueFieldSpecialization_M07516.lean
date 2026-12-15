import P.PrimeFamilyEstimates_M83752
import P.WeightedResidueSubobject_M74154

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)
open w_arith.E.RationalUltrascale (is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

def place_system_condition_under_eval : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel A n) (dep : ι → ℕ),
  (∀ z (s t : FilteredNilpotentGenerators dep → ℝ≥0) b, place_system_condition (specializes_of_normalized_monomials K z s t b)) ∧
  ∀ {α : Type} (U : α → place_system_index K dep) (x : BoundedLatticePairs α), (∀ i, place_system_condition (U i)) → place_system_condition (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def arithmetic_matrix_rank_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.eval_append_rename_right 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) - 3 * K.eval_append_rename_right 9 * K.lam * K.J) ≤ A.D y
def arithmetic_matrix_lifting_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (w : NormalizedWeightCoordinates dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) w x (K.eval_append_rename_right 60) 100 1 →
  isi_100 x.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam → A.prime_local_weight_1 a.q a.Λ x ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.eval_append_rename_right 4 ∧ -(K.eval_append_rename_right 4 * K.J) ≤ A.projective_residue_value a.q a.Λ (x.step l)
def arithmetic_matrix_periodicity : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.Std → ValuativeRankOneBounds K dep τ → Nonempty a.WeightedRepresentativeFamily

def arithmetic_matrix_condition_7 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  is_profile_comparison s t → K.LieRepresentationData a.F (normalized_weight_polynomial K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.eval_append_rename_right 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.weighted_residue_bound (y.step l) (specializes_of_normalized_monomials K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def number_field_matrix_specialization_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : place_system_index K dep) (ϱ h_loc_11591 : ℝ) (c c' : ℕ), a.weighted_residue_bound T U ϱ c →
  (ϱ ≤ h_loc_11591 → c ≤ c' → a.weighted_residue_bound T U h_loc_11591 c') ∧ (a.weighted_residue_bound T' U' h_loc_11591 c' → c + c' ≤ K.Q ^ 9 →
    a.weighted_residue_bound (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.weighted_residue_bound (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def specialization_number_field_matrix_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → place_system_index K dep) (ϱ : ℝ) (c : ℕ) (x : BoundedLatticePairs α),
    x.box_parametrization_principle (fun i => a.weighted_residue_bound (f i) (U i) ϱ c) → matrix_list_prod_bound x * (c + 1) ≤ K.Q ^ 9 →
    a.weighted_residue_bound (x.eval f) (fun P E => x.eval fun i => U i P E) (matrix_list_prod_bound x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (matrix_list_prod_bound x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : place_system_index K dep) (ϱ h_loc_11591 : ℝ) (c c' : ℕ), a.weighted_residue_bound T U ϱ c → a.weighted_residue_bound T' U h_loc_11591 c' → c + c' ≤ K.Q ^ 9 →
    Con_101.is_term_conditional_prod T T' ≤ 2 * (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60)
def arithmetic_matrix_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, (∀ (g : configuration_permutation_subgroup) z s t (l : ℤ), is_profile_comparison s t → uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) K.π →
    a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.AffineRelationSystem x → a.weighted_residue_bound (V.val x) (V.exists_integral_tuple_of_valuation_bound x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.weighted_residue_bound (V.val x) (specializes_of_normalized_monomials K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def arithmetic_matrix_condition_1 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, ∀ x : BoundedLatticePairs (G.WeightedResidueData dep (ι → K.C → ℤ)), x.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x ≤ K.Q →
  A.GeneratedSublattice (x.eval V.val) ∧ -A.finrank_adjoin_le_card_of_galois_labels (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.algebraic_coordinate_polynomial_condition a.F ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def arithmetic_matrix_reduction : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.exi_101 a.q).compact_chart_density_gluing p = 0 → weighted_point_condition K a.q a.Λ a.F ω p → x.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x ≤ K.Q →
  A.projective_residue_value a.q p (x.eval V.val) ≤ K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)).exists_maximal_ideal_of_valuation (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).exists_maximal_ideal_of_valuation + K.eval_append_rename_right 3 * K.J
def residue_specialization_field_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, ∀ t : FilteredNilpotentGenerators dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.eval_append_rename_right 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : PrimeTestData K dep τ} (V : a.WeightedRepresentativeFamily)
def relation_witness_row_upper_bound : Prop := ∀ z (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → K.C → ℤ))), a.SmallRangeSequence z → x.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x ≤ K.Q → a.relation_witness_row z (x.eval V.val) ≤ K.eval_append_rename_right 2 * K.J
def relation_witness_row_lower_bound : Prop := ∀ z (x : G.WeightedResidueData dep (ι → K.C → ℤ)), a.SmallRangeSequence z → a.AffineRelationSystem x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ norm_condition_at K a.q a.InvolutionPreservingRepresentation x.y) → -(K.eval_append_rename_right 2 * K.J) ≤ a.relation_witness_row z (V.val x)
def prime_pair_weight_upper_bound : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.Pol_101) (G : ℕ) (g b : ℝ) (s : FilteredNilpotentGenerators dep → ℝ≥0), a.SmallRangeSequence z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → log_residue_norm (u ^ G) = G * log_residue_norm u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l then 1 else 0) →
  A.B.prime_pair_weight_2 a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.eval_append_rename_right 2 * K.J
def number_field_matrix_condition_8 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : BoundedLatticePairs (G.WeightedResidueData dep (ι → K.C → ℤ))), a.SmallRangeSequence z → a.admissible_prime_weights ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.box_parametrization_principle a.AffineRelationSystem → x'.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), γ⟩ ≤ x'.eval V.val →
  A.B.prime_local_pairing a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * Con_101.rel (x.eval V.val) (x'.eval V.val) -
    a.relation_witness_row z (x.eval V.val) - a.relation_witness_row 0 (x'.eval V.val) + K.eval_append_rename_right 2 * K.J
def local_prime_weight_3 : Prop := ∀ (𝒲 : List (BoundedLatticePairs (G.WeightedResidueData dep (ι → K.C → ℤ)))) (M : A.Pol_101), (∀ x ∈ 𝒲, x.box_parametrization_principle a.AffineRelationSystem) → (𝒲.map matrix_list_prod_bound).sum ≤ K.Q → M ≠ 0 →
  log_residue_norm M ≤ K.Q * K.J → ∀ M' : A.Pol_101, M' ≠ 0 → lie_hom_of_commutator M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : prime_power_residue_family_condition A n P (NormalizedWeightCoordinates dep × K.C), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |Con_101.val (x.eval V.val) -
      Con_101.val (x.eval fun i => specializes_of_normalized_monomials K i.y i.s i.t (i.β * K.sig) P E)| ≤ matrix_list_prod_bound x * (6 / (K.Q : ℝ) ^ 4)
end

def arithmetic_matrix_bound_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, relation_witness_row_upper_bound V
def arithmetic_matrix_comparison : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, relation_witness_row_lower_bound V
def matrix_subgroup_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, prime_pair_weight_upper_bound V
def Liouville : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, number_field_matrix_condition_8 V
def ResidueFieldSpecialization : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, local_prime_weight_3 V

def number_field_matrix_condition_9 : Prop := ∀ {A : MaskedCoefficientBounds} (T : FiniteVariableData) (K : BlockMatrixModel A T.n) (s : Pri_101.RationalUltrascale) (m : ℕ),
  E.PrimeListAlgorithms.CubicSplittingHeightData T s m → K.Q = 100 * m ^ 3 → ValuativeRankOneBounds K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ select_player_value : List T.V, select_player_value.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ select_player_value) ∧
      ∀ x ∈ E.PrimeListAlgorithms.differential_membership_iff T s, x.box_parametrization_principle fun i => i.y.1 ∈ select_player_value
structure PrimeTestNondegeneracy {A : MaskedCoefficientBounds} {T : FiniteVariableData} {K : BlockMatrixModel A T.n} (a : PrimeTestData K T.dep T.τ) (select_player_value : List T.V) (y : T.V → T.ι → A.Pol_101)
    (e : T.V → T.ι → ℕ) (m₀ : A.Pol_101) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ lie_hom_of_commutator m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.InvolutionPreservingRepresentation l
  adm : ∀ v, a.SmallRangeSequence (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, norm_condition_at K a.q a.InvolutionPreservingRepresentation (c v)
  val : ∀ v ∈ select_player_value, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.Pol_101) ^ (a.InvolutionPreservingRepresentation l - e v l) * y v l
def masked_coefficient_condition : Prop := ∀ {A : MaskedCoefficientBounds} (T : FiniteVariableData) {K : BlockMatrixModel A T.n} (a : PrimeTestData K T.dep T.τ) (Q' : ℕ) (M : A.Pol_101)
  (select_player_value : List T.V) (y : T.V → T.ι → A.Pol_101) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → select_player_value.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → AdmissibleVertexLabels T Q' K.J a.q M y e → ∃ m₀ c, PrimeTestNondegeneracy a select_player_value y e m₀ c
def prime_bound_of_matrix_estimate : Prop := ∀ {A : MaskedCoefficientBounds} (T : FiniteVariableData) {K : BlockMatrixModel A T.n} (a : PrimeTestData K T.dep T.τ) (V : a.WeightedRepresentativeFamily)
  (s : Pri_101.RationalUltrascale) (m Q' : ℕ) (M m₀ : A.Pol_101) (select_player_value : List T.V) (y : T.V → T.ι → A.Pol_101) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.ScaleSeparationBounds_1 → E.PrimeListAlgorithms.CubicSplittingHeightData T s m → finite_variable_condition T → K.Q = 100 * m ^ 3 → M ≠ 0 → prime_atlas_condition K a.q M →
  AdmissibleVertexLabels T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ select_player_value ∧ a.admissible_prime_weights r.ω) → PrimeTestNondegeneracy a select_player_value y e m₀ c → relation_witness_row_upper_bound V → relation_witness_row_lower_bound V →
  prime_pair_weight_upper_bound V → number_field_matrix_condition_8 V → ∃ L : E.PrimeListAlgorithms.ValuedLatticeRealization T s m (fun v l => log_residue_norm (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T), Con_101.val (x.eval L.val) =
      Con_101.val ((x.map (G.WeightedResidueData.map fun v : E.PrimeListAlgorithms.WittCoordinateLift T => c v.1)).eval V.val)
def arithmetic_matrix_specialization_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel A n) (dep : ι → ℕ) (P : A.IntegralFieldRealization)
  (E : prime_power_residue_family_condition A n P (NormalizedWeightCoordinates dep × K.C)) (u : ι → witt_vector_ring P.1), P ∈ K.S.W → siegel_uniformization_1 (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : NormalizedWeightCoordinates dep → NormalizedWeightCoordinates dep × K.C → witt_vector_ring P.1, IntegralDifferentialBasis (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → witt_vector_ring P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → weighted_residue_subobject (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = specializes_of_normalized_monomials K z s t (b * K.sig) P E
def matrix_scale_transfer : Prop := ∀ {A : MaskedCoefficientBounds} (T : FiniteVariableData) (K : BlockMatrixModel A T.n) (s : Pri_101.RationalUltrascale) (m Q' : ℕ), K.Std →
  E.PrimeListAlgorithms.CubicSplittingHeightData T s m → finite_variable_condition T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → rational_scale_height_condition A.F T s m Q' K.J

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
