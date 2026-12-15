module

public import P.NumberFieldCoordinateConditions_M09897
public import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X G : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem local_height_of_nonpositive_defect {i : ℕ} {z : M.F} (h : local_derivation_defect (G.f i) (G.h i) z ≤ 0) :
    G.local_height_condition_on_valuation_subring i z := (compatible_pair_at G i).weighted_condition_of_is_compl (by unfold local_derivation_defect at h; linarith)

theorem subgroup_translate_eq {g : residue_linear_subgroup p} {j : finite_coordinate_space p} (hg : g.1 (e p 0) = j) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀ = Φ.H j := by subst hg; exact Φ.dual_equivariant g _ (exponent_ne_zero_1 0)

theorem pairing_eq_of_invariant {z : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z) {j : finite_coordinate_space p} (hj : j ≠ 0) :
    matrix_family_bilinear_form (Φ.H j) z = matrix_family_bilinear_form Φ.H₀ z := by
  obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates hj
  simpa only [hz, subgroup_translate_eq Φ hg] using bilinear_form_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀ z

theorem chart_height_eq {j : finite_coordinate_space p} (hj : j ≠ 0) : isi_100 (Φ.H j) = isi_100 Φ.H₀ := by
  obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates hj
  simpa only [subgroup_translate_eq Φ hg] using integral_test_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀

theorem pairing_base_of_ne_zero {j : finite_coordinate_space p} (hj : j ≠ 0) : matrix_family_bilinear_form (Φ.H j) Φ.b = isi_100 Φ.b ^ 2 :=
  (pairing_eq_of_invariant Φ Φ.subgroup_fixes_base hj).trans (Φ.exists_coordinate_basis_extension.self_pairing_eq_square 0)

private theorem matrix_le_of_fixed_point {z : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z) :
    matrix_family_bilinear_form Φ.H₀ z ≤ matrix_family_bilinear_form Φ.b z :=
  Φ.exists_coordinate_basis_extension.pairing_lower_bound (.of_forall fun n => (pairing_eq_of_invariant Φ hz (exponent_ne_zero_1 n)).ge)

theorem matrix_value_eq_of_cancellation {z z' : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z)
    (hz' : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z' = z')
    (le : matrix_family_bilinear_form Φ.b z + matrix_family_bilinear_form Φ.b z' ≤ 0) (h : matrix_family_bilinear_form Φ.H₀ z + matrix_family_bilinear_form Φ.H₀ z' = 0) : matrix_family_bilinear_form Φ.b z = matrix_family_bilinear_form Φ.H₀ z := by
  linarith [matrix_le_of_fixed_point Φ hz, matrix_le_of_fixed_point Φ hz']

theorem finite_part_eq : Φ.b.mul_volume_ball_le_lintegral_of_circle_average = Φ.H₀.mul_volume_ball_le_lintegral_of_circle_average := by
  have key (c : ℝ) : c * Φ.H₀.mul_volume_ball_le_lintegral_of_circle_average ≤ c * Φ.b.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← Mri_100.bilinear_form_const_left c Φ.b, matrix_family_pairing_comm]
    refine Φ.exists_coordinate_basis_extension.pairing_lower_bound (.of_forall fun n => ?_)
    obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates (exponent_ne_zero_1 (p := p) n)
    show _ ≤ matrix_family_bilinear_form (Φ.H (e p n)) _
    rw [matrix_family_pairing_comm, Mri_100.bilinear_form_const_left, ← subgroup_translate_eq Φ hg, adjoint_preserves_finite_part]
  linarith [key 1, key (-1)]

theorem local_height_of_nonzero_index (h : G.local_height_condition_on_valuation_subring 0 Φ.H₀) {j : finite_coordinate_space p} (hj : j ≠ 0) : G.local_height_condition_on_valuation_subring 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates hj
  simpa only [reindex_fixes_origin, reindex_fixes_origin_1, subgroup_translate_eq Φ hg] using weighted_condition_group_action a (exists_reindex_transcendence_basis p subsequence_embedding g) h

theorem local_height_base (h : G.local_height_condition_on_valuation_subring 0 Φ.H₀) : G.local_height_condition_on_valuation_subring 0 Φ.b :=
  Φ.exists_coordinate_basis_extension.limit_mem_closed_convex (exists_common_compatible_element (compatible_pair_at G 0)) (.of_forall fun n => local_height_of_nonzero_index Φ h (exponent_ne_zero_1 n))

theorem bilinear_form_origin_eq (h : G.local_height_condition_on_valuation_subring 0 Φ.H₀) : matrix_family_bilinear_form Φ.b (G.f 0) = matrix_family_bilinear_form Φ.H₀ (G.f 0) :=
  matrix_value_eq_of_cancellation Φ (reindex_fixes_origin G) (reindex_fixes_origin_1 G) ((compatible_pair_at G 0).bilinear_le_adjoint_transform _) ((compatible_pair_at G 0).exists_bounded_integral_realization h)

section uniform_number_field_property_2
variable (h : G.local_height_condition_on_valuation_subring 2 Φ.H₀)
include h

theorem subsequence_pairing_conditions {j v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hj : j ≠ 0) (hψ : etale_chart_condition p ψ) (h0 : ψ j = 0)
    (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) (Φ.H j) ∧
      matrix_family_bilinear_form (Φ.H j) (G.H (chart_condition_reindex subsequence_embedding ψ)) = matrix_family_bilinear_form Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exists_chart_action_with_prescribed_pair (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [wed_100])
  have hk := weighted_condition_group_action a (exists_reindex_transcendence_basis p subsequence_embedding g) h
  rw [action_successor_eq_rescaled_form G g 1, chart_action_coordinate_reindex G g 1, hg₁, hg₂, rescale_inv_invariant G wed_100, subgroup_translate_eq Φ hg₀] at hk
  exact ⟨hk, by rw [← bilinear_form_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀ (G.h 2), chart_action_coordinate_reindex G g 1, hg₂, subgroup_translate_eq Φ hg₀]⟩

theorem matrix_vanishes_on_generator : matrix_family_bilinear_form Φ.H₀ (G.h 2) = 0 := by
  have k (i : ℕ) := subsequence_pairing_conditions Φ h (v := e p (i + 1)) (exponent_ne_zero_1 0) (coordinate_functional_condition (i + 1))
    (by simp) (by simp)
  simp only [reindex_basis, reindex_coordinate_functional] at k
  exact constant_pairing_eq_zero G (subsequence_embedding.trans subsequence_embedding) (fun i => (k i).1) fun i => (k i).2

theorem exists_bilinear_form_comparison {j v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hj : j ≠ 0) (hψ : etale_chart_condition p ψ) (h0 : ψ j = 0)
    (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) (Φ.H j) ∧ matrix_family_bilinear_form (Φ.H j) (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 :=
  (subsequence_pairing_conditions Φ h hj hψ h0 wed_100).imp_right (·.trans (matrix_vanishes_on_generator Φ h))

theorem invariant_form_reindex_bound {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) Φ.b :=
  Φ.exists_coordinate_basis_extension.limit_mem_closed_convex (exists_common_compatible_element (chart_condition_reindex_compatible G hψ wed_100))
    (hψ.2.mono fun n hn => (exists_bilinear_form_comparison Φ h (exponent_ne_zero_1 n) hψ hn wed_100).1)

theorem local_height_base_succ (i : ℕ) : G.local_height_condition_on_valuation_subring (i + 1) Φ.b := by
  simpa using invariant_form_reindex_bound Φ h (v := e p i) (coordinate_functional_condition i) (by simp)

theorem exists_orthogonal_subsequence {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (wed_100 : ψ v ≠ 0) :
    matrix_family_bilinear_form Φ.b (G.F (rescale_invariant_form subsequence_embedding v)) = 0 ∧ matrix_family_bilinear_form Φ.b (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 := by
  have move {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (wed_100 : ψ v ≠ 0) :
      matrix_family_bilinear_form Φ.b (G.H (chart_condition_reindex subsequence_embedding ψ)) = matrix_family_bilinear_form Φ.b (G.h 1) := by
    obtain ⟨g, -, hg⟩ := exists_basis_action_pair (v := (ψ v)⁻¹ • v) hψ (by simp [wed_100])
    simpa only [Φ.subgroup_fixes_base, chart_action_coordinate_reindex G g 0, hg] using bilinear_form_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.b (G.h 1)
  have h₁ : matrix_family_bilinear_form Φ.b (G.h 1) = 0 := constant_pairing_eq_zero G subsequence_embedding (local_height_base_succ Φ h) fun i => by
    simpa using move (v := e p i) (coordinate_functional_condition i) (by simp)
  have hH := (move hψ wed_100).trans h₁
  exact ⟨by linarith [(chart_condition_reindex_compatible G hψ wed_100).bilinear_form_eq_neg (invariant_form_reindex_bound Φ h hψ wed_100)], hH⟩

theorem successor_pairings_zero (i : ℕ) : matrix_family_bilinear_form Φ.b (G.f (i + 1)) = 0 ∧ matrix_family_bilinear_form Φ.b (G.h (i + 1)) = 0 := by
  simpa using exists_orthogonal_subsequence Φ h (v := e p i) (coordinate_functional_condition i) (by simp)

end uniform_number_field_property_2

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
