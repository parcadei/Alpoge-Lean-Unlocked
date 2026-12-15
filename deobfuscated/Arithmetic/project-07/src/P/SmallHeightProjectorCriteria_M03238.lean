import P.EvalAppendRenameRight_M89267

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

def block_model_weight_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FermionicVacuumRelations S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def scale_separation_for_quotient_block : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FermionicVacuumRelations S b C J t Q → (block_model_of_quotient S b J t Q).ScaleSeparationBounds_1
def block_model_prime_distribution_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FermionicVacuumRelations S b C J t Q → (block_model_of_quotient S b J t Q).prime_distribution_condition_13
def block_model_finite_weight_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FermionicVacuumRelations S b C J t Q → (block_model_of_quotient S b J t Q).weighted_minor_prime_power_step
def block_model_nonnegative_weight_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FermionicVacuumRelations S b C J t Q → (block_model_of_quotient S b J t Q).nonnegative_weight_bound

structure SmallHeightProjectorCriteria {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n) : Prop where
  low : ∀ c y, K.sequence_level_condition c y → c ≤ K.Q ^ 60 → K.S.wit_100 y
  mid : ∀ c y, K.sequence_level_condition c y → c ≤ K.Q ^ 10 → K.AdjointInvariantProjector y
  polynomial_subspace_of_projector : ∀ y, K.AdjointInvariantProjector y → K.S.wit_100 y
  mono : ∀ c c' y, K.sequence_level_condition c y → c ≤ c' → K.sequence_level_condition c' y
  mv : ∀ (g : configuration_permutation_subgroup) y, A.type_a_weight_parity_condition y → d.D (g • y) = d.D y ∧ isi_100 (g • y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation ∧ (∀ c, K.sequence_level_condition c y → K.sequence_level_condition c (g • y)) ∧
    (K.is_scale_bounded_sequence y → K.is_scale_bounded_sequence (g • y)) ∧ (K.AdjointInvariantProjector y → K.AdjointInvariantProjector (g • y))
  box : ∀ c c' y y', K.sequence_level_condition c y → K.sequence_level_condition c' y' → c + c' ≤ K.Q ^ 60 → K.sequence_level_condition (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.sequence_level_condition c y → K.sequence_level_condition (N * c) ((N : ℝ≥0) • y)
  dist_segment_le_max : ∀ y, A.type_a_weight_parity_condition y → K.is_scale_bounded_sequence y → K.sequence_level_condition 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.sequence_level_condition c y → A.GeneratedSublattice (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.GeneratedSublattice T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.sequence_level_condition 1 x →
    K.AdjointInvariantProjector ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ∧ K.AdjointInvariantProjector (x ⊞₂ (N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T)
  zero : K.sequence_level_condition 0 0
def prime_index_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n), K.ScaleSeparationBounds_1 → SmallHeightProjectorCriteria K

structure RepresentationMonotonicity {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → augmented_index_sum) a y e e' i i' c c', K.LieRepresentationData Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.LieRepresentationData Z a y e' i' c'
  mv : ∀ (Z : σ → augmented_index_sum) a y e i c (g : configuration_permutation_subgroup), (∀ α, Loc (Z α)) → K.LieRepresentationData Z a y e i c → K.LieRepresentationData (permute_configuration g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → augmented_index_sum) a y e i c, uniform_polynomial_criterion Z Z' K.π → K.LieRepresentationData Z a y e (i + 1) c → K.LieRepresentationData Z' a y e i c
  box : ∀ (Z : σ → augmented_index_sum) a b y y' e e' i c c', K.LieRepresentationData Z a y e i c → K.LieRepresentationData Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.LieRepresentationData Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → augmented_index_sum) a y e i c (N : ℕ), K.LieRepresentationData Z a y e i c → K.LieRepresentationData Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  dist_segment_le_max : ∀ (Z : σ → augmented_index_sum) a y e i, K.is_scale_bounded_sequence y → K.LieRepresentationData Z a y e i 1 → K.LieRepresentationData Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → augmented_index_sum) i, K.LieRepresentationData Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.LieRepresentationData (Z ∘ f) b y e i c → K.LieRepresentationData Z a y e i c
  rescaled_level_condition : ∀ (Z : σ → augmented_index_sum) a y e i c, K.LieRepresentationData Z a y e i c → IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition K.S Z y e (i * K.π) (c * K.μ)
def finite_prime_condition_6 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n), K.ScaleSeparationBounds_1 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], RepresentationMonotonicity K σ

def prime_finite_family_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n), K.ScaleSeparationBounds_1 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → augmented_index_sum) (z : σ → ℝ) (g : configuration_permutation_subgroup),
  CharZeroCoordinateData Z z 0 → (∀ α, K.prime_parameter_2 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  Inv_100 K.S Z K.π 0 ∧ Inv_100 K.S Z (10 * K.π) 0 ∧ (uniform_polynomial_criterion (permute_configuration g Z) Z' K.π → Inv_100 K.S Z' (10 * K.π) 0)
def lie_representation_approximation_bounds : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n), K.ScaleSeparationBounds_1 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), Inv_100 K.S Z (10 * K.π) 0 → K.LieRepresentationData Z a y e i c → K.LieRepresentationData Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - g_of_lefschetz_and_symmetric_operators K.S a b| ≤ e + e' + 1 ∧
  |matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation - map_111 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * g_of_lefschetz_and_symmetric_operators K.S b 0 + e' * (g_of_lefschetz_and_symmetric_operators K.S a 0 + 2 * e) + 1 ∧
  |isi_100 y.exists_maximal_ideal_of_valuation - g_of_lefschetz_and_symmetric_operators K.S a 0| ≤ e ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e ∧ g_of_lefschetz_and_symmetric_operators K.S a a = 0

def finite_prime_family_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n), K.ScaleSeparationBounds_1 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → augmented_index_sum) (z : σ → ℝ), FilteredValuationUnit top bot → Fintype.card B ≤ K.Q → CharZeroCoordinateData Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.prime_parameter_2) ≤ Real.exp (z (top β))) →
  ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (incidence_update top bot c) Z) (K.π / 4)
def finite_prime_index_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), FilteredValuationUnit top bot →
  (∀ β, c β = 0 ∨ ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤ norm_kronecker_eq_mul (fun j => a (bot β, j)) l) →
  (K.LieRepresentationData (cont_diff_at_complex_linear_apply (incidence_update top bot c) Z) a y e i m ↔ K.LieRepresentationData Z a y e i m)
def finite_prime_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : NormalizedWeightCoordinates dep → augmented_index_sum)
  (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = 0) →
  (K.LieRepresentationData (G.exists_fraction_of_adjoin_eq dep z F) (ξ • G.wt dep s t) y e i m ↔ K.LieRepresentationData F (ξ • G.wt dep s t) y e i m)
def finite_prime_projector_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (pt : A.X q), (∀ α, Loc (Z α)) →
  orbit_approximation Z pt id 0 0 ∧ (∀ φ p δ p' δ', orbit_approximation Z pt φ p δ → p ≤ p' → δ ≤ δ' → orbit_approximation Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', orbit_approximation Z pt φ p δ → orbit_approximation Z pt φ' p' δ' → orbit_approximation Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (exists_specialization_aeval_ne_zero : A.X q), orbit_approximation Z pt φ p δ → orbit_approximation Z exists_specialization_aeval_ne_zero φ p (δ + 2 * dist pt exists_specialization_aeval_ne_zero)
def finite_type_prime_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.WeightedCoordinateMinorBounds Z z α γ a y → K.S.hol_101 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.prime_parameter_2 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → orbit_approximation (A := A) (q := q) Z ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59)

def polynomial_parameter_bound : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.measure_bound_condition C → 1 ≤ R → k ≤ R → A.type_a_weight_parity_condition x → weighted_atlas_transform.is_bounded_integral_filtration x R → A.GeneratedSublattice T → (A.pl q).compact_chart_density_gluing Λ = 0 →
  (A.pl q).compact_chart_density_gluing p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (isi_100 x.exists_maximal_ideal_of_valuation + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - δ * J * isi_100 x.exists_maximal_ideal_of_valuation ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -prime_local_weight_1 d q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X → prime_local_weight_1 d q Λ x ≤ Y →
  k * projective_residue_value d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + (k : ℝ) ^ 2 / 2 + δ * (2 * isi_100 x.exists_maximal_ideal_of_valuation + k))
def projector_finite_prime_condition : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (J c log_104 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : configuration_permutation_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice K → (A.pl q).compact_chart_density_gluing p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → projective_residue_value d q p T ≤ J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + log_104) →
  (∀ T, projective_residue_value d q Λ T + J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - eL ≤ projective_residue_value d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  prime_local_pairing A q S K ≤ J * c * Con_101.rel S K - projective_residue_value d q (g • Λ) S - projective_residue_value d q Λ K + 4 + 2 * log_104 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end w_arith.E.RationalUltrascale
