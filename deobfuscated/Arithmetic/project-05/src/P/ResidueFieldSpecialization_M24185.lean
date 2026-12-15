import P.PrimeFamilyEstimates_M08375
import P.WittCoordinateLift_M64596

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

def nonempty_weighted_representative_family : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : ThresholdIndexedPath d n) {dep : ι → ℕ}
  (F : NormalizedWeightCoordinates dep → augmented_index_sum) (z : ι → ℤ) (g : configuration_permutation_subgroup) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → uniform_polynomial_criterion (permute_configuration g F) (G.exists_fraction_of_adjoin_eq dep z F) p' →
  IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition S F y e (p + p') m → IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition S F (g⁻¹ • y) e p m
def arithmetic_matrix_specialization_condition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ)
  (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N), IsUnit (q : ZMod N) →
  (siegel_uniformization_1 (fun ω α => E α ω) → siegel_uniformization_1 fun ω α => shear_residue_pair q InvolutionPreservingRepresentation z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ InvolutionPreservingRepresentation l * y l = z l) → G.exists_fraction_of_adjoin_eq dep y (shear_residue_pair q InvolutionPreservingRepresentation 0 E) = shear_residue_pair q InvolutionPreservingRepresentation z E
def place_system_condition_under_eval : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), (∀ z s t b, a.place_system_condition (a.specializes_of_normalized_monomials z s t b)) ∧
  ∀ {α : Type} (U : α → place_system_index A n (NormalizedWeightCoordinates dep)) (x : BoundedLatticePairs α), (∀ i, a.place_system_condition (U i)) → a.place_system_condition fun P E => x.eval fun i => U i P E
def arithmetic_matrix_rank_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.LieRepresentationData a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.eval_append_rename_right 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) - 3 * K.eval_append_rename_right 9 * K.lam * K.J) ≤ d.D y
def arithmetic_matrix_lifting_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (w : NormalizedWeightCoordinates dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.LieRepresentationData a.F w x (K.eval_append_rename_right 60) 100 1 →
  isi_100 x.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam → prime_local_weight_1 d a.q a.Λ x ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.eval_append_rename_right 4 ∧ -(K.eval_append_rename_right 4 * K.J) ≤ projective_residue_value d a.q a.Λ (x.step l)
def arithmetic_matrix_periodicity : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.Std → ValuativeRankOneBounds K dep τ → Nonempty a.WeightedRepresentativeFamily

def arithmetic_matrix_condition_7 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  is_profile_comparison s t → K.LieRepresentationData (G.exists_fraction_of_adjoin_eq dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.eval_append_rename_right 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.weighted_residue_bound (y.step l) (a.specializes_of_normalized_monomials z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def number_field_matrix_specialization_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : place_system_index A n (NormalizedWeightCoordinates dep)) (ϱ h_loc_11591 : ℝ) (c c' : ℕ), a.weighted_residue_bound T U ϱ c →
  (ϱ ≤ h_loc_11591 → c ≤ c' → a.weighted_residue_bound T U h_loc_11591 c') ∧ (a.weighted_residue_bound T' U' h_loc_11591 c' → c + c' ≤ K.Q ^ 9 →
    a.weighted_residue_bound (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.weighted_residue_bound (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def specialization_number_field_matrix_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → place_system_index A n (NormalizedWeightCoordinates dep)) (ϱ : ℝ) (c : ℕ) (x : BoundedLatticePairs α),
    x.box_parametrization_principle (fun i => a.weighted_residue_bound (f i) (U i) ϱ c) → matrix_list_prod_bound x * (c + 1) ≤ K.Q ^ 9 →
    a.weighted_residue_bound (x.eval f) (fun P E => x.eval fun i => U i P E) (matrix_list_prod_bound x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (matrix_list_prod_bound x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : place_system_index A n (NormalizedWeightCoordinates dep)) (ϱ h_loc_11591 : ℝ) (c c' : ℕ), a.weighted_residue_bound T U ϱ c → a.weighted_residue_bound T' U h_loc_11591 c' → c + c' ≤ K.Q ^ 9 →
    Con_101.is_term_conditional_prod T T' ≤ 2 * (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60)
def arithmetic_matrix_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, (∀ (g : configuration_permutation_subgroup) z s t (l : ℤ), is_profile_comparison s t → uniform_polynomial_criterion (permute_configuration g a.F) (G.exists_fraction_of_adjoin_eq dep z a.F) K.π →
    a.weighted_residue_bound (exists_bounded_metric_extension A g ((V.x s t).step l)) (a.specializes_of_normalized_monomials z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.weighted_residue_bound (exists_bounded_metric_extension A g ((V.x s t).step l)) (a.specializes_of_normalized_monomials 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.AffineRelationSystem x → a.weighted_residue_bound (V.val x) (V.exists_integral_tuple_of_valuation_bound x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.weighted_residue_bound (V.val x) (a.specializes_of_normalized_monomials x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def arithmetic_matrix_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, ∀ x : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ)), x.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x ≤ K.Q →
  A.GeneratedSublattice (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition K.S a.F ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def arithmetic_matrix_reduction : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).compact_chart_density_gluing p = 0 → weighted_point_condition K a.q a.Λ a.F ω p → x.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x ≤ K.Q →
  projective_residue_value d a.q p (x.eval V.val) ≤ K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)).exists_maximal_ideal_of_valuation (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).exists_maximal_ideal_of_valuation + K.eval_append_rename_right 3 * K.J
def residue_specialization_field_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, ∀ t : FilteredNilpotentGenerators dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.eval_append_rename_right 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : PrimeTestData K dep τ} (V : a.WeightedRepresentativeFamily)
def relation_witness_row_upper_bound : Prop := ∀ z (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ))), a.SmallRangeSequence z → x.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x ≤ K.Q → a.relation_witness_row z (x.eval V.val) ≤ K.eval_append_rename_right 2 * K.J
def relation_witness_row_lower_bound : Prop := ∀ z (x : G.WeightedResidueData dep (ι → ℤ)), a.SmallRangeSequence z → a.AffineRelationSystem x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ norm_condition_at K a.q a.InvolutionPreservingRepresentation x.y) → -(K.eval_append_rename_right 2 * K.J) ≤ a.relation_witness_row z (V.val x)
def prime_pair_weight_upper_bound : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : FilteredNilpotentGenerators dep → ℝ≥0), a.SmallRangeSequence z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l then 1 else 0) →
  ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.eval_append_rename_right 2 * K.J
def number_field_matrix_condition_8 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ))), a.SmallRangeSequence z → a.admissible_prime_weights ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.box_parametrization_principle a.AffineRelationSystem → x'.box_parametrization_principle a.AffineRelationSystem → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), γ⟩ ≤ x'.eval V.val →
  prime_local_pairing A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * Con_101.rel (x.eval V.val) (x'.eval V.val) -
    a.relation_witness_row z (x.eval V.val) - a.relation_witness_row 0 (x'.eval V.val) + K.eval_append_rename_right 2 * K.J
def local_prime_weight_3 : Prop := ∀ (𝒲 : List (BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.box_parametrization_principle a.AffineRelationSystem) → (𝒲.map matrix_list_prod_bound).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |Con_101.val (x.eval V.val) -
      Con_101.val (x.eval fun i => a.specializes_of_normalized_monomials i.y i.s i.t (i.β * K.sig) P E)| ≤ matrix_list_prod_bound x * (6 / (K.Q : ℝ) ^ 4)
end

def arithmetic_matrix_bound_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, relation_witness_row_upper_bound V
def arithmetic_matrix_comparison : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, relation_witness_row_lower_bound V
def matrix_subgroup_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.Std → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, prime_pair_weight_upper_bound V
def Liouville : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, number_field_matrix_condition_8 V
def ResidueFieldSpecialization : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : PrimeTestData K dep τ), K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ V : a.WeightedRepresentativeFamily, local_prime_weight_3 V

def auxiliary_variable_polynomial_transform {ι V : Type} (q : ℕ) (InvolutionPreservingRepresentation : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (InvolutionPreservingRepresentation l - e v l)
def number_field_matrix_condition_9 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : FiniteVariableData) (K : BlockMatrixModel d T.n) (s : Pri_101.RationalUltrascale) (m : ℕ),
  PrimeListAlgorithms.CubicSplittingHeightData T s m → K.Q = 100 * m ^ 3 → ValuativeRankOneBounds K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def masked_coefficient_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : FiniteVariableData) {K : BlockMatrixModel d T.n} (a : PrimeTestData K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.ScaleSeparationBounds_1 → K.Q ^ 12 ≤ Q' → AdmissibleExponentData T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.InvolutionPreservingRepresentation l) ∧ (∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)) ∧ auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0 ∧
    ∀ v ∈ T.small, norm_condition_at K a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)
def prime_bound_of_matrix_estimate : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : FiniteVariableData) {K : BlockMatrixModel d T.n} (a : PrimeTestData K T.dep T.τ) (V : a.WeightedRepresentativeFamily)
  (s : Pri_101.RationalUltrascale) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.ScaleSeparationBounds_1 → PrimeListAlgorithms.CubicSplittingHeightData T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → AdmissibleExponentData T Q' K.J a.q y e → (∀ r ∈ T.rules, a.admissible_prime_weights r.ω) → relation_witness_row_upper_bound V → relation_witness_row_lower_bound V → prime_pair_weight_upper_bound V → number_field_matrix_condition_8 V →
  ∃ L : PrimeListAlgorithms.ValuedLatticeRealization T s m (fun v l => derivation_finset_prod (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T), Con_101.val (x.eval L.val) =
      Con_101.val ((x.map (G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T => auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v.1)).eval V.val)
def matrix_scale_transfer : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : FiniteVariableData) (K : BlockMatrixModel d T.n) (s : Pri_101.RationalUltrascale) (m Q' : ℕ), K.Std →
  PrimeListAlgorithms.CubicSplittingHeightData T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → PrimeListAlgorithms.ultrascale_prime_bound T s m Q' K.J

end w_arith.E.RationalUltrascale
