module

public import P.FgAdjoinAndIsTranscendenceBasis_M41338
public import P.WittTransformOfLinearIndependent_M01480
public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K}

structure GradedOperatorFamilies (M : Fin_101.{0} K) extends SquareSummableGrading M where
  U : ℕ → M.toint_102.admissible_endomorphisms
  V : ℕ → M.toint_102.admissible_endomorphisms
  u : K → M.toint_102.admissible_endomorphisms
  v : K → M.toint_102.admissible_endomorphisms
  U_zero : U 0 = 1
  value_zero_1 : V 0 = 1
  nat_degree_le_of_embedding : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  projection_mul_eq_mul_projection : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  proj_mul_u_mul_proj : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  update_mem_of_im_gt : ∀ α i j, j < i → π i * u α * π j = 0
  proj_mul_v_mul_proj : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  off_diagonal_vanishes : ∀ β i j, i < j → π i * v β * π j = 0
  map_add_eq_mul_2 : ∀ α β, u (α + β) = u α * u β
  map_add_1 : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toSquareSummableGrading.finrank_le_sum_local_contributions i).transform_submodule (u 1) = (toSquareSummableGrading.weight_lt_of_boundary_bound (-i)).transform_submodule (v 1)

def GradedOperatorFamilies.UniformTestBounds (S : GradedOperatorFamilies M) (T : M.Sub Unit) : Prop :=
  (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T

structure SpecialLinearAction (M : Fin_101.{0} K) extends GradedOperatorFamilies M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toint_102.admissible_endomorphismsˣ
  representation_eq_sum_smul : ∀ α, (ρ (special_linear_element α)).1 = u α
  unipotent_expansion : ∀ β, (ρ (elementary_sl_matrix β)).1 = v β
  torus_weight_expansion : ∀ t : Kˣ, (ρ (diagonal_unit t)).1 = toSquareSummableGrading.fif_100 fun i => (t : K) ^ (-2 * i - 1)

def projective_point_representative (s : OnePoint K) : SpecialLinearGroup (Fin 2) K :=
  s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ special_linear_element

def SpecialLinearAction.exists_compatible_valuation_family (S : SpecialLinearAction M) (s : OnePoint K) : M.F := exists_generic_factorization (S.ρ (projective_point_representative s)) S.toSquareSummableGrading.coordinate_weight

def integer_indexed_coefficients (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end Ari_102.PrimeLocalAnalysis
