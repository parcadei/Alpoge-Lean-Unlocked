module

public import P.ChartHeightEq_M22167
public import P.MapSubSumZsmul_M48901
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)
variable {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (c : EquivariantSubobjectMap (a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) a') (b' : N.F)

def PadicComplexValuation (v : finite_coordinate_space p) : N.F := c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H v) ⊞₂ b'
variable {c b'}
theorem padic_complex_valuation_action (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') (g : residue_linear_subgroup p) {v : finite_coordinate_space p} (wed_100 : v ≠ 0) :
    a'.adjoint_sub_eq_smul_imaginary_unit g (PadicComplexValuation Φ c b' v) = PadicComplexValuation Φ c b' (g.1 v) := by
  rw [PadicComplexValuation, involution_span_identity, hb', PadicComplexValuation, ← Φ.dual_equivariant g v wed_100]
  exact congrArg (· ⊞₂ b') (c.map_action_1 g _).symm
theorem valuation_pairing (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    matrix_family_bilinear_form (PadicComplexValuation Φ c b' (projective_line_vector_1 s)) (PadicComplexValuation Φ c b' (projective_line_vector_1 t)) = matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_residue_pair_2 h
  rw [← bilinear_form_invariant_1 a' g (PadicComplexValuation Φ c b' (e p 0)), padic_complex_valuation_action Φ hb' g (exponent_ne_zero_1 0), padic_complex_valuation_action Φ hb' g (exponent_ne_zero_1 1), hg₀, hg₁]

variable (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b b')
include hc
theorem embedding_action_apply (v : finite_coordinate_space p) : PadicComplexValuation Φ c b' v ⊞₂ c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b = c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H v) :=
  hc.adj_100.symm.double_translate_eq_self (hc.the_104 _).symm
theorem padic_complex_valuation_transport (v : finite_coordinate_space p) : Mri_100.weighted_witt_matrix_condition (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b) b' (PadicComplexValuation Φ c b' v) :=
  hc.adj_100.weighted_matrix_condition_add_2 (hc.the_104 _) hc.adj_100.weighted_matrix_self
theorem pairing_adjoint_difference (z : M.F) (v : finite_coordinate_space p) :
    matrix_family_bilinear_form (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit z) (PadicComplexValuation Φ c b' v) = matrix_family_bilinear_form (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit z) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H v)) - matrix_family_bilinear_form z Φ.b := by
  have h₁ := hc.adj_100.symm.pairing_box_add_of_opposite (hc.the_104 (Φ.H v)).symm (hc.the_104 z).symm
  rw [hc.adj_100.bilinear_form_eq_neg (hc.the_104 z), hc.independent_sum_matrix_estimate] at h₁
  exact h₁
theorem pairing_adjoint_eq_zero {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : matrix_family_bilinear_form (PadicComplexValuation Φ c b' v) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b) = 0 := by
  rw [matrix_family_pairing_comm, pairing_adjoint_difference Φ hc, matrix_family_pairing_comm, pairing_self_eq_norm_sq]
  exact sub_eq_zero.2 ((hc.independent_sum_matrix_estimate _).trans (pairing_base_of_ne_zero Φ wed_100))
theorem valuation_norm_sq_eq_sub {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : isi_100 (PadicComplexValuation Φ c b' v) ^ 2 = isi_100 Φ.H₀ ^ 2 - isi_100 Φ.b ^ 2 := by
  have h₁ := norm_add_sq_1 (PadicComplexValuation Φ c b' v) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b)
  rw [embedding_action_apply Φ hc, pairing_adjoint_eq_zero Φ hc wed_100, norm_map_1, norm_map_1, chart_height_eq Φ wed_100] at h₁
  linarith
theorem padic_projection_zero : (PadicComplexValuation Φ c b' (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h₁ := Mri_100.filtration_sum_projection (PadicComplexValuation Φ c b' (e p 0)) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b)
  rw [embedding_action_apply Φ hc, unit_preserves_projection_action, unit_preserves_projection_action, finite_part_eq] at h₁
  linarith
theorem pairing_nonpos_of_fixed (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) ξ = ξ) :
    matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, denominator_mul_height_le_prod⟩ := Φ.exists_coordinate_basis_extension.invariant_under_reindexing (addRightEmbedding m)
  have hc' : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap (transcendence_under_algebraic_extension ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [denominator_mul_height_le_prod]
  have bound := fun n => (ex.sum_sq_dist_le_card_mul_sq hc' n).trans_eq (mul_comm _ _)
  refine lower_bound_nonpos (ξ := ξ) bound fun i => ?_
  rw [← bilinear_form_invariant_1 a' (residue_elementary_transform p 0 (i + m)), hm _ (Nat.le_add_left m i), padic_complex_valuation_action Φ hb' _ (exponent_ne_zero_1 0), residue_transform_basis_swap,
    Equiv.swap_apply_left]
  rfl
theorem valuation_pairing_nonpos (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') : matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) ≤ 0 := by
  refine pairing_nonpos_of_fixed Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [padic_complex_valuation_action Φ hb' _ (exponent_ne_zero_1 1), residue_transform_basis_swap, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem orthogonal_filtration_comparison {x x' : M.F} (ho : Mri_100.compatible_ring_filtrations x x') (hb : Mri_100.weighted_witt_matrix_condition x x' Φ.b) {v : finite_coordinate_space p}
    (hH : Mri_100.weighted_witt_matrix_condition x x' (Φ.H v)) : Mri_100.weighted_witt_matrix_condition (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x') (PadicComplexValuation Φ c b' v) ∧
      matrix_family_bilinear_form (PadicComplexValuation Φ c b' v) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x) = matrix_family_bilinear_form (Φ.H v) x - matrix_family_bilinear_form Φ.b x := by
  obtain ⟨o, -, k⟩ := weighted_matrix_of_compatible_pair hc ho hb
  obtain ⟨k', e, -⟩ := transport_weighted_condition_and_pairings c.toMeasurePreservingSubmoduleMap o hH
  refine ⟨o.weighted_matrix_condition_add_2 k' k, ?_⟩
  rw [matrix_family_pairing_comm, pairing_adjoint_difference Φ hc, matrix_family_pairing_comm, matrix_family_pairing_comm x]
  exact congrArg (· - _) e

theorem projective_quadratic_estimate [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hl : X.local_height_condition_on_valuation_subring 0 Φ.H₀) (t : ℝ≥0) :
    projective_family_weight_2 (fun s => Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0) ^ 2 ≤ projective_family_weight_2 (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) ^ 2 +
      (p + 1) ^ 2 * (isi_100 Φ.b ^ 2 + t ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * t * matrix_family_bilinear_form Φ.b (X.f 0)) := by
  have l := (compatible_pair_at X 0).symm
  have lb := (local_height_base Φ hl).symm
  have pairing_degree_bound_1 := fun s : OnePoint (ZMod p) => (local_height_of_nonzero_index Φ hl (basis_add_smul_ne_zero s)).symm
  obtain ⟨o, analytic_growth_bound_of_local_estimates, kb'⟩ := weighted_matrix_of_compatible_pair hc l lb
  have polynomial_degree_bound_1 := fun s => orthogonal_filtration_comparison Φ hc l lb (pairing_degree_bound_1 s)
  have submodule_estimate_of_analytic_bounds := o.smul t
  have label : ∀ s, c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0) =
      PadicComplexValuation Φ c b' (projective_line_vector_1 s) ⊞₂ (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ t • c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) := fun s => by
    rw [← submodule_estimate_of_analytic_bounds.independent_sum_assoc (o.weighted_matrix_condition_smul_1 (polynomial_degree_bound_1 s).1 t) (o.weighted_matrix_condition_smul_1 analytic_growth_bound_of_local_estimates t), embedding_action_apply Φ hc, map_sum_of_pairing_le,
      adjoint_map_nnreal_smul]
    rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, (transport_weighted_condition_and_pairings c.toMeasurePreservingSubmoduleMap o (pairing_degree_bound_1 s)).2.1]
  have ske_100 : ∀ s, matrix_family_bilinear_form (PadicComplexValuation Φ c b' (projective_line_vector_1 s)) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ t • c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) = 0 := fun s => by
    have h₁ : matrix_family_bilinear_form Φ.H₀ (X.h 0) = matrix_family_bilinear_form Φ.b (X.h 0) := by
      rw [l.symm.bilinear_form_eq_neg hl, l.symm.bilinear_form_eq_neg lb.symm, bilinear_form_origin_eq Φ hl]
    rw [o.pairing_affine_combination analytic_growth_bound_of_local_estimates (polynomial_degree_bound_1 s).1 t, pairing_adjoint_eq_zero Φ hc (basis_add_smul_ne_zero s), (polynomial_degree_bound_1 s).2,
      pairing_eq_of_invariant Φ (reindex_fixes_origin_1 X) (basis_add_smul_ne_zero s), h₁, sub_self, mul_zero, add_zero]
  have level : isi_100 (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ t • c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) ^ 2 =
      isi_100 Φ.b ^ 2 + t ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * t * matrix_family_bilinear_form Φ.b (X.f 0) := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, norm_map_1, norm_map_1, l.symm.witt_matrix_residue_comparison,
      (transport_weighted_condition_and_pairings c.toMeasurePreservingSubmoduleMap o lb).2.1, l.symm.bilinear_form_eq_neg lb.symm]
    ring
  have split := family_weight_add_sq ((total_mass_eq_of_measure_map c.toMeasurePreservingSubmoduleMap).trans hM) (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s))
    (submodule_estimate_of_analytic_bounds.box hc.adj_100 (o.weighted_matrix_condition_smul_1 analytic_growth_bound_of_local_estimates t) (o.weighted_matrix_condition_smul_1 kb' t))
    (fun s => submodule_estimate_of_analytic_bounds.weighted_matrix_condition_add hc.adj_100 (o.weighted_matrix_condition_smul_1 analytic_growth_bound_of_local_estimates t) (o.weighted_matrix_condition_smul_1 kb' t) (o.weighted_matrix_condition_smul_1 (polynomial_degree_bound_1 s).1 t)
      (padic_complex_valuation_transport Φ hc _)) (Finset.sum_eq_zero fun s _ => ske_100 s)
  have up := projective_weight_le_transformed hM c.toMeasurePreservingSubmoduleMap fun s => Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (matrix_norm_nonneg _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => projective_family_weight_2 z ^ 2) (funext label)

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
