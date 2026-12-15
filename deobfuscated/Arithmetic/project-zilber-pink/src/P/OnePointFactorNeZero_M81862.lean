module

public import P.MatrixReductionOfAuxiliaryBounds_M99299
public import P.ExtremalGrowthParameter_M95702
public import P.IntegralityInvariantUnderModification_M41177
public import P.OnePointFactorNeZero_M86677

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.weighted_atlas_transform

variable {K : Type} [Field K] {M : Fin_101.{0} K}

open Classical in
def projective_matrix_point (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem projective_point_row_zero (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (field_range_le_of_ratios_generate (projective_matrix_point g)).1 + g 0 1 * (field_range_le_of_ratios_generate (projective_matrix_point g)).2 = 0 := by
  unfold projective_matrix_point
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [field_range_le_of_ratios_generate, h]
  · rw [if_neg h]
    simp only [field_range_le_of_ratios_generate, OnePoint.elim_some]
    field_simp
    ring

private theorem one_point_factor_ne_zero (s : OnePoint K) : field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [field_range_le_of_ratios_generate]
  | coe a => simp [field_range_le_of_ratios_generate]

theorem projective_matrix_row_smul {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, projective_point_matrix (projective_matrix_point g) 0 = a • g 0 := by
  unfold projective_matrix_point
  by_cases h : g 0 0 = 0
  · have hei_103 : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [projective_point_matrix, h, hei_103]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [projective_point_matrix, h] <;> field_simp

theorem injective_projective_matrix_point {k : ℕ} (D : Data_1 M k) : Function.Injective fun v => projective_matrix_point (D.g v) := by
  intro v w hvw
  by_contra eva_108
  apply D.exists_uniform_weight_relation eva_108
  have h1 := projective_point_row_zero (D.g v)
  have h2 := projective_point_row_zero (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have exists_ad_nilpotent_eigenvector_of_row_pairings := one_point_factor_ne_zero (projective_matrix_point (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (field_range_le_of_ratios_generate (projective_matrix_point (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (field_range_le_of_ratios_generate (projective_matrix_point (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (field_range_le_of_ratios_generate (projective_matrix_point (D.g v))).1 = 0
  · have hp2 : (field_range_le_of_ratios_generate (projective_matrix_point (D.g v))).2 ≠ 0 := fun h => exists_ad_nilpotent_eigenvector_of_row_pairings (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem estimate_projective_matrix_roundtrip (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.estimate_of_single_depth_weight (projective_point_matrix (projective_matrix_point g)) z = c.estimate_of_single_depth_weight g z := by
  obtain ⟨a, ha⟩ := projective_matrix_row_smul hg
  have hg' : (projective_point_matrix (projective_matrix_point g)).det ≠ 0 := by
    rw [det_projective_point_matrix]
    exact one_ne_zero
  have exists_square_parameter_configuration : ∀ t, (c.step t).estimate_of_single_depth_weight (projective_point_matrix (projective_matrix_point g)) z = (c.step t).estimate_of_single_depth_weight g z := fun t =>
    SaturatedSiegelFamilyData.estimate_invariant hg (c.step t) hg' ha z
  simp only [FixedPairDecomposition.estimate_of_single_depth_weight, exists_square_parameter_configuration]

theorem specialization_zero_identity (Λ : ThresholdIndexedPath K) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem fixed_pair_ext {c c' : FixedPairDecomposition M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end com_125
