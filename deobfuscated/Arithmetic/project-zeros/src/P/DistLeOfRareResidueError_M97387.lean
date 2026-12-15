module

public import P.IsTranscendenceBasisSumElim_M90161
public import P.WeightedFiberEstimate_M51880
public import P.ExistsBoundedCounterexampleCondition_M79179
public import P.CompactChartDensityGluing_M21712
public import P.ExistsBoundAfterMatrixMap_M75375

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure LocallyPermutationInducedMap (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset prime_measure_index, ∃ g : configuration_permutation_subgroup prime_measure_index, ∀ y : h.W.M.F, supported_on_variables I y → φ y = g • y

structure EquivariantResidueModel (h : MaskedCoefficientBounds L) (c : LocallyPermutationInducedMap h.toExt) (p : PadicComplexValuation L) where
  eval_sum_elim_eq_algebra_map_mul : PrimeIdealModel L (𝓞 L) h.W.M p.1.P p.1.pol_102
  R : Fin_101.{0} (prime_field_alg_closure p.1.P)
  res : GradedCoefficientSystem eval_sum_elim_eq_algebra_map_mul p.1.ι R
  exists_universal_polynomial_system : eval_sum_elim_eq_algebra_map_mul.T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)
  average_equivariant : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    exists_universal_polynomial_system.app g (eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds S) = eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds ((h.W.act.hom g).app κ S)
  admissible_action_comparison : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ eval_sum_elim_eq_algebra_map_mul.T.C κ, exists_universal_polynomial_system.app g (eval_sum_elim_eq_algebra_map_mul.frobenius_descent_of_stable t S) = eval_sum_elim_eq_algebra_map_mul.frobenius_descent_of_stable t (exists_universal_polynomial_system.app g S)
  siegel_transform_1 : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) R
  specialize_action : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (siegel_transform_1.hom g).app κ (res.red S)
  line : ∀ x x' : configuration_space prime_measure_index, x.EventualResidueModel → x'.EventualResidueModel → Mri_100.compatible_ring_filtrations (h.W.F x) (h.W.F x') →
    ∀ n : eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X, eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0 →
      eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b (h.W.F x) n + eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b (h.W.F x') n ≤ 0
  len : ℝ
  exp_succ_sub_exp_nonneg : 0 ≤ len
  off : h.W.M.F → ℝ
  exceptional_integer_smul : ∀ (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F), off (g • y) = off y
  abs_sub_le_dist_mul : ∀ y y' : h.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → y'.mul_volume_ball_le_lintegral_of_circle_average = 0 → |off y - off y'| ≤ dist y y' * len
  uniform_polynomial_criterion_zero : off 0 = 0
  regular_of_not_mem_branch_range : ∀ y : h.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → -(isi_100 (exi_148 y) * len) ≤ off y
  exceptional_integer_eq_at_maximal_ideal : ∀ y : h.W.M.F, off y = off y.exists_maximal_ideal_of_valuation
  link : ∀ n' : eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X, eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.compact_chart_density_gluing n' = 0 →
    ∃ n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X, (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0 ∧
      ∀ y : h.W.M.F, (h.exists_alg_closed_valuation_extension p).b (c.φ y) n = off y + eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b y n'

namespace EquivariantResidueModel
variable {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p)

abbrev exists_alg_closed_valuation_extension : Place_1 (h.W.M.Sub Unit) := S.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension

abbrev X : Type := S.eval_sum_elim_eq_algebra_map_mul.T.X

abbrev compact_chart_density_gluing (n : S.X) : ℝ := S.exists_alg_closed_valuation_extension.compact_chart_density_gluing n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.exists_alg_closed_valuation_extension.b y n

abbrev exists_fixed_tripotent_of_idempotent (y : h.W.M.F) : S.X := S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y

abbrev dist_le_of_rare_residue_error (y : h.W.M.F) : S.R.F := S.res.map_105 y

abbrev ControlledFiberMap {Γ : Type} (Z : characteristic_locus → Γ) : S.R.F := S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z)

instance permutation_scalar_action_1 : MulAction (configuration_permutation_subgroup prime_measure_index) S.R.F := S.siegel_transform_1.weight_space_action

instance permutation_isometric_action : IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) S.R.F :=
  ⟨fun g => Fin_101.isometry_cone_map (S.siegel_transform_1.hom g) (S.siegel_transform_1.eta_100 g Unit)⟩

instance permutation_smul_comm : SMulCommClass (configuration_permutation_subgroup prime_measure_index) ℝ≥0 S.R.F :=
  ⟨fun g t x => Fin_101.map_cone_smul (S.siegel_transform_1.hom g) (S.siegel_transform_1.eta_100 g Unit) t x⟩

instance permutation_space_action : MulAction (configuration_permutation_subgroup prime_measure_index) S.X := S.exists_universal_polynomial_system.weight_space_action

end EquivariantResidueModel

def quadruple_pair_condition (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : configuration_permutation_subgroup prime_measure_index) (I I' : Finset prime_measure_index), Disjoint I I' ∧ (∀ y ∈ A, supported_on_variables I (g • y)) ∧
    ∀ z ∈ B, supported_on_variables I' (g • z)

def BoundedProductRing (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, filtration_level_condition z' ρ ∧ dist z z' ≤ o

def projective_point_field_condition (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 z ≤ ρ

structure Indep {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → projective_point_field_condition h.toExt ρ y ∧ projective_point_field_condition h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, projective_point_field_condition h.toExt ρ z → quadruple_pair_condition h.toExt {y} {z} →
    ∀ m : S.X, S.compact_chart_density_gluing m = 0 → dist m ProjectiveKobayashiChain.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  ske_100 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, projective_point_field_condition h.toExt ρ z → quadruple_pair_condition h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → BoundedProductRing h.toExt ρ o z → matrix_family_bilinear_form (S.dist_le_of_rare_residue_error y) (S.dist_le_of_rare_residue_error z) ≤ γ + ρ * o
  uniform_test_estimate : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z → projective_point_field_condition h.toExt ρ w →
    quadruple_pair_condition h.toExt {y, u} {z, w} → |S.b y (S.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) - S.b y (S.exists_fixed_tripotent_of_idempotent (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z → projective_point_field_condition h.toExt ρ w →
    quadruple_pair_condition h.toExt {u} {z, w} → |S.b z (S.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) - S.b z (S.exists_fixed_tripotent_of_idempotent (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z → projective_point_field_condition h.toExt ρ w →
    quadruple_pair_condition h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) ≤ S.b y (S.exists_fixed_tripotent_of_idempotent (A • u)) + S.b z (S.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z → projective_point_field_condition h.toExt ρ w →
    quadruple_pair_condition h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → BoundedProductRing h.toExt ρ o w →
      matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (y ⊞₂ z)) (S.dist_le_of_rare_residue_error w) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error z) (S.dist_le_of_rare_residue_error w) + γ + 3 * ρ * o

def WeightReflectionOrbit (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ q.2.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ ∃ (i : ι) (g : configuration_permutation_subgroup prime_measure_index), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def galois_number_field_condition_5 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ), EquivariantRadialContraction h extension_set_of_finset m0 → ∃ cp : LocallyPermutationInducedMap h.toExt,
    ∀ (p : PadicComplexValuation L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, isi_100 (exi_148 (ℓ i).1) ≤ o ∧ isi_100 (exi_148 (ℓ i).2) ≤ o) →
      (∀ i, isi_100 (ℓ i).1 ≤ ρ / 2 ∧ isi_100 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → extension_set_of_finset ≤ Real.exp E →
      ∃ S : EquivariantResidueModel h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (WeightReflectionOrbit h.toExt ℓ o) A ρ (c * extension_set_of_finset * ρ ^ 2 * o)

structure ResidueModelSection {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) where
  supp : Finset (PadicComplexValuation L)
  n : ∀ p : PadicComplexValuation L, (S p).X
  compact_chart_density_gluing : ∀ p : PadicComplexValuation L, (S p).compact_chart_density_gluing (n p) = 0

namespace ResidueModelSection
variable {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p}

def LieDirectSumDecomposition (ν : ResidueModelSection S) (y : h.W.M.F) : ℝ :=
  h.height_1 y - ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off y + (S p).b y (ν.n p))

end ResidueModelSection

def finite_place_sum {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) (y : h.W.M.F) : ℝ :=
  h.height_1 y - ∑ p ∈ s, h.log_place_weight p * (S p).off y

def exists_aeval_compatible_specialization {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) : ℝ :=
  ∑ p ∈ s, h.log_place_weight p * (S p).len

end ExtendedRiemannHypothesis_1
