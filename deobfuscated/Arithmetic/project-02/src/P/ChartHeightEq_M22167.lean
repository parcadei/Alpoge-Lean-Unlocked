module

public import P.NumberFieldCoordinateConditions_M09897
public import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X G : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem local_height_of_nonpositive_defect {i : ℕ} {z : M.F} (h : local_derivation_defect (G.f i) (G.h i) z ≤ 0) : G.local_height_condition_on_valuation_subring i z :=
  (compatible_pair_at G i).weighted_condition_of_is_compl (neg_nonpos.1 h)
theorem subgroup_translate_eq {g : residue_linear_subgroup p} {j : finite_coordinate_space p} (hg : g.1 (e p 0) = j) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀ = Φ.H j := by
  rw [Φ.dual_equivariant _ _ (exponent_ne_zero_1 0), hg]
theorem pairing_eq_of_invariant {z : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z) {j : finite_coordinate_space p} (hj : j ≠ 0) :
    matrix_family_bilinear_form (Φ.H j) z = matrix_family_bilinear_form Φ.H₀ z := by
  obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates hj
  rw [← subgroup_translate_eq Φ hg, ← bilinear_form_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀ z, hz]
theorem chart_height_eq {j : finite_coordinate_space p} (hj : j ≠ 0) : isi_100 (Φ.H j) = isi_100 Φ.H₀ := by
  obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates hj
  rw [← subgroup_translate_eq Φ hg, integral_test_invariant_1]
theorem pairing_base_of_ne_zero {j : finite_coordinate_space p} (hj : j ≠ 0) : matrix_family_bilinear_form (Φ.H j) Φ.b = isi_100 Φ.b ^ 2 :=
  (pairing_eq_of_invariant Φ Φ.subgroup_fixes_base hj).trans (Φ.exists_coordinate_basis_extension.self_pairing_eq_square 0)
theorem matrix_value_eq_of_cancellation {z z' : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z) (hz' : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z' = z')
    (le : matrix_family_bilinear_form Φ.b z + matrix_family_bilinear_form Φ.b z' ≤ 0) (h : matrix_family_bilinear_form Φ.H₀ z + matrix_family_bilinear_form Φ.H₀ z' = 0) : matrix_family_bilinear_form Φ.b z = matrix_family_bilinear_form Φ.H₀ z := by
  have h₁ : matrix_family_bilinear_form Φ.H₀ z ≤ matrix_family_bilinear_form Φ.b z :=
    Φ.exists_coordinate_basis_extension.pairing_lower_bound (Eventually.of_forall fun n => (pairing_eq_of_invariant Φ hz (exponent_ne_zero_1 n)).ge)
  have h₂ : matrix_family_bilinear_form Φ.H₀ z' ≤ matrix_family_bilinear_form Φ.b z' :=
    Φ.exists_coordinate_basis_extension.pairing_lower_bound (Eventually.of_forall fun n => (pairing_eq_of_invariant Φ hz' (exponent_ne_zero_1 n)).ge)
  linarith
theorem finite_part_eq : Φ.b.mul_volume_ball_le_lintegral_of_circle_average = Φ.H₀.mul_volume_ball_le_lintegral_of_circle_average := by
  have h : ∀ n, (Φ.H (e p n)).mul_volume_ball_le_lintegral_of_circle_average = Φ.H₀.mul_volume_ball_le_lintegral_of_circle_average := fun n => by
    obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates (exponent_ne_zero_1 (p := p) n)
    rw [← subgroup_translate_eq Φ hg, adjoint_preserves_finite_part]
  have key : ∀ c : ℝ, c * Φ.H₀.mul_volume_ball_le_lintegral_of_circle_average ≤ c * Φ.b.mul_volume_ball_le_lintegral_of_circle_average := fun c => by
    rw [← Mri_100.bilinear_form_const_left c Φ.b, matrix_family_pairing_comm]
    exact Φ.exists_coordinate_basis_extension.pairing_lower_bound (Eventually.of_forall fun n => by rw [matrix_family_pairing_comm, Mri_100.bilinear_form_const_left, h n])
  linarith [key 1, key (-1)]

theorem local_height_of_nonzero_index (h : G.local_height_condition_on_valuation_subring 0 Φ.H₀) {j : finite_coordinate_space p} (hj : j ≠ 0) : G.local_height_condition_on_valuation_subring 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := extend_algebraically_independent_coordinates hj
  have := weighted_condition_group_action a (exists_reindex_transcendence_basis p subsequence_embedding g) h
  rwa [reindex_fixes_origin, reindex_fixes_origin_1, subgroup_translate_eq Φ hg] at this
theorem local_height_base (h : G.local_height_condition_on_valuation_subring 0 Φ.H₀) : G.local_height_condition_on_valuation_subring 0 Φ.b :=
  Φ.exists_coordinate_basis_extension.limit_mem_closed_convex (exists_common_compatible_element (compatible_pair_at G 0)) (Eventually.of_forall fun n => local_height_of_nonzero_index Φ h (exponent_ne_zero_1 n))
theorem bilinear_form_origin_eq (h : G.local_height_condition_on_valuation_subring 0 Φ.H₀) : matrix_family_bilinear_form Φ.b (G.f 0) = matrix_family_bilinear_form Φ.H₀ (G.f 0) :=
  matrix_value_eq_of_cancellation Φ (reindex_fixes_origin G) (reindex_fixes_origin_1 G) ((compatible_pair_at G 0).bilinear_le_adjoint_transform _) ((compatible_pair_at G 0).exists_bounded_integral_realization h)

section uniform_number_field_property_2
variable (h : G.local_height_condition_on_valuation_subring 2 Φ.H₀)
include h
theorem subsequence_pairing_conditions {j v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hj : j ≠ 0) (hψ : etale_chart_condition p ψ) (h0 : ψ j = 0) (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) (Φ.H j) ∧ matrix_family_bilinear_form (Φ.H j) (G.H (chart_condition_reindex subsequence_embedding ψ)) = matrix_family_bilinear_form Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exists_chart_action_with_prescribed_pair (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [wed_100])
  have h₁ := weighted_condition_group_action a (exists_reindex_transcendence_basis p subsequence_embedding g) h
  have h₂ := bilinear_form_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀ (G.h 2)
  rw [chart_action_coordinate_reindex G g 1, hg₂, subgroup_translate_eq Φ hg₀] at h₁ h₂
  rw [action_successor_eq_rescaled_form G g 1, hg₁, rescale_inv_invariant G wed_100] at h₁
  exact ⟨h₁, h₂⟩
theorem matrix_vanishes_on_generator : matrix_family_bilinear_form Φ.H₀ (G.h 2) = 0 := by
  have key := fun i : ℕ => subsequence_pairing_conditions Φ h (v := e p (i + 1)) (exponent_ne_zero_1 0) (coordinate_functional_condition (i + 1)) (by simp)
    (by simp)
  simp only [reindex_basis, reindex_coordinate_functional] at key
  exact constant_pairing_eq_zero G (subsequence_embedding.trans subsequence_embedding) (fun i => (key i).1) fun i => (key i).2
theorem exists_bilinear_form_comparison {j v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hj : j ≠ 0) (hψ : etale_chart_condition p ψ) (h0 : ψ j = 0) (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) (Φ.H j) ∧ matrix_family_bilinear_form (Φ.H j) (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 :=
  (subsequence_pairing_conditions Φ h hj hψ h0 wed_100).imp_right fun h₁ => h₁.trans (matrix_vanishes_on_generator Φ h)
theorem invariant_form_reindex_bound {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) Φ.b := by
  refine Φ.exists_coordinate_basis_extension.limit_mem_closed_convex (exists_common_compatible_element (chart_condition_reindex_compatible G hψ wed_100)) ?_
  filter_upwards [hψ.2] with n hn
  exact (exists_bilinear_form_comparison Φ h (exponent_ne_zero_1 n) hψ hn wed_100).1
theorem local_height_base_succ (i : ℕ) : G.local_height_condition_on_valuation_subring (i + 1) Φ.b := by
  simpa using invariant_form_reindex_bound Φ h (v := e p i) (coordinate_functional_condition i) (by simp)
theorem exists_orthogonal_subsequence {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (wed_100 : ψ v ≠ 0) :
    matrix_family_bilinear_form Φ.b (G.F (rescale_invariant_form subsequence_embedding v)) = 0 ∧ matrix_family_bilinear_form Φ.b (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 := by
  have move : ∀ {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p}, etale_chart_condition p ψ → ψ v ≠ 0 → matrix_family_bilinear_form Φ.b (G.H (chart_condition_reindex subsequence_embedding ψ)) = matrix_family_bilinear_form Φ.b (G.h 1) :=
    fun {v ψ} hψ wed_100 => by
      obtain ⟨g, -, hg⟩ := exists_basis_action_pair (v := (ψ v)⁻¹ • v) hψ (by simp [wed_100])
      rw [← bilinear_form_invariant_1 a (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.b (G.h 1), Φ.subgroup_fixes_base, chart_action_coordinate_reindex G g 0, hg]
  have h₁ : matrix_family_bilinear_form Φ.b (G.h 1) = 0 := constant_pairing_eq_zero G subsequence_embedding (local_height_base_succ Φ h) fun i => by
    simpa using move (v := e p i) (coordinate_functional_condition i) (by simp)
  have h₂ := (chart_condition_reindex_compatible G hψ wed_100).bilinear_form_eq_neg (invariant_form_reindex_bound Φ h hψ wed_100)
  rw [move hψ wed_100, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
theorem successor_pairings_zero (i : ℕ) : matrix_family_bilinear_form Φ.b (G.f (i + 1)) = 0 ∧ matrix_family_bilinear_form Φ.b (G.h (i + 1)) = 0 := by
  simpa using exists_orthogonal_subsequence Φ h (v := e p i) (coordinate_functional_condition i) (by simp)
end uniform_number_field_property_2

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
