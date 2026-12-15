module

public import P.DisjointAverageNormDistBounds_M65106
public import P.LocalComponentLifting_M74226
import P.DifferentialGeneratingSystem_M59060
import P.EliminationDataPartialSum_M95458
import P.PartialAddInterchange_M65867
import P.ExistsBoundedIntegralRealization_M33384
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K}
structure EquivariantVectorCovectorFamily (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) where
  F : finite_coordinate_space p → M.F
  H : CommonFormallyEtaleHypersurfaceChart p → M.F
  equivariant_on_nonzero : ∀ (g : residue_linear_subgroup p) d, d ≠ 0 → a.adjoint_sub_eq_smul_imaginary_unit g (F d) = F (g.1 d)
  dual_equivariant : ∀ (g : residue_linear_subgroup p) φ, etale_chart_condition p φ → a.adjoint_sub_eq_smul_imaginary_unit g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  map_smul_of_ne_zero : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  h_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0
  adj_100 : Mri_100.compatible_ring_filtrations (F (e p 0)) (H (indexed_coordinate_functional p 0))
  residue_eq : matrix_family_bilinear_form (F (e p 0)) (F (e p 1)) = 0
  prime_measure_compatibility : matrix_family_bilinear_form (F (e p 0)) (H (indexed_coordinate_functional p 1)) = 0
  residue_identity : matrix_family_bilinear_form (H (indexed_coordinate_functional p 0)) (H (indexed_coordinate_functional p 1)) = 0
  add_independent_shear_invariant : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  index_injectivity : H (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) ⊞₂ H (indexed_coordinate_functional p 1) = H (indexed_coordinate_functional p 0) ⊞₂ H (indexed_coordinate_functional p 1)
structure GradedOperatorExpansion (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) where
  F : finite_coordinate_space p → M.F
  equivariant_on_nonzero : ∀ (g : residue_linear_subgroup p) d, d ≠ 0 → a.adjoint_sub_eq_smul_imaginary_unit g (F d) = F (g.1 d)
  map_smul_of_ne_zero : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0
  residue_eq : matrix_family_bilinear_form (F (e p 0)) (F (e p 1)) = 0
  add_independent_shear_invariant : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
namespace EquivariantVectorCovectorFamily
abbrev f (X : EquivariantVectorCovectorFamily a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : EquivariantVectorCovectorFamily a) (i : ℕ) : M.F := X.H (indexed_coordinate_functional p i)
abbrev local_height_condition_on_valuation_subring (X : EquivariantVectorCovectorFamily a) (i : ℕ) (z : M.F) : Prop := Mri_100.weighted_witt_matrix_condition (X.f i) (X.h i) z
def Eqv (X Y : EquivariantVectorCovectorFamily a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def theta_transformation_law (X Y : EquivariantVectorCovectorFamily a) : Prop :=
  Y.local_height_condition_on_valuation_subring 0 (X.f 0) ∧ Y.local_height_condition_on_valuation_subring 0 (X.h 0) ∧ Y.local_height_condition_on_valuation_subring 0 (X.f 1) ∧ Y.local_height_condition_on_valuation_subring 0 (X.h 1)
def change_box_modulus (X : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional s))
abbrev has_line_deriv_at_pairing (X Y : EquivariantVectorCovectorFamily a) : ℝ := matrix_family_bilinear_form (X.f 0) (Y.f 0)
def V (X : EquivariantVectorCovectorFamily a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : EquivariantVectorCovectorFamily a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : EquivariantVectorCovectorFamily a}

section PhasedCongruenceEquiv
open SymmetricPairing
variable {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
private theorem action_vector_apply (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) (i : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit g (X.f i) = X.F (g.1 (e p i)) :=
  X.equivariant_on_nonzero g _ (exponent_ne_zero_1 i)
private theorem action_covector_apply (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) (i : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit g (X.h i) = X.H (chart_action_reindex g (indexed_coordinate_functional p i)) :=
  X.dual_equivariant g _ (coordinate_functional_condition i)
private structure TranslatedFrame (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (g : residue_linear_subgroup p) (u v : finite_coordinate_space p) (φ ψ : CommonFormallyEtaleHypersurfaceChart p) : Prop where
  f₀ : ∀ X : EquivariantVectorCovectorFamily a, X.F u = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0)
  f₁ : ∀ X : EquivariantVectorCovectorFamily a, X.F v = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 1)
  h₀ : ∀ X : EquivariantVectorCovectorFamily a, X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0)
  h₁ : ∀ X : EquivariantVectorCovectorFamily a, X.H ψ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 1)
private theorem exists_finite_congruence_representatives_1 (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (h : DifferentialGeneratingSystem u v φ ψ) : ∃ g, TranslatedFrame a g u v φ ψ := by
  have normed : DifferentialGeneratingSystem u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.integrable_point_shift_base.smul (inv_ne_zero h.phi_apply_ne_zero), h.integrable_base_shift_point.smul (inv_ne_zero h.psi_apply_ne_zero), by simp [h.phi_apply_ne_zero], by simp [h.psi_apply_ne_zero],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.exists_chart_action_on_coordinates (by simp [h.phi_apply_ne_zero]) (by simp [h.psi_apply_ne_zero])
  exact ⟨g, fun X => by rw [action_vector_apply, e₀], fun X => by rw [action_vector_apply, e₁],
    fun X => by rw [action_covector_apply, s₀, X.h_smul _ _ (inv_ne_zero h.phi_apply_ne_zero)],
    fun X => by rw [action_covector_apply, s₁, X.h_smul _ _ (inv_ne_zero h.psi_apply_ne_zero)]⟩
private theorem bilinear_form_invariant (g : residue_linear_subgroup p) (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y
private theorem adjoint_action_preserves_relation (g : residue_linear_subgroup p) {x y z : M.F} (h : Mri_100.weighted_witt_matrix_condition x y z) :
    Mri_100.weighted_witt_matrix_condition (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) (a.adjoint_sub_eq_smul_imaginary_unit g z) := (map_weighted_matrix_condition _ _).2 h
private theorem equivariant_family_orbit_formula (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (hu : u ≠ 0) : ∃ g, ∀ X : EquivariantVectorCovectorFamily a, X.F u = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := exists_differential_generators_of_ne_zero hu
  exact (exists_finite_congruence_representatives_1 a fr).imp fun _ m => m.f₀
private theorem exists_common_equivariant_action (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (hφ : etale_chart_condition p φ) :
    ∃ g, ∀ X : EquivariantVectorCovectorFamily a, X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := exists_differential_generators_of_etale hφ
  exact (exists_finite_congruence_representatives_1 a fr).imp fun _ m => m.h₀
private theorem exists_common_adjoint_representation (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (hφ : etale_chart_condition p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : EquivariantVectorCovectorFamily a, X.F u = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0) ∧ X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := exists_differential_generating_system hφ h
  exact (exists_finite_congruence_representatives_1 a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end PhasedCongruenceEquiv
open SymmetricPairing

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := equivariant_family_orbit_formula a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : etale_chart_condition p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := exists_common_equivariant_action a hφ
  rw [m, m, h.2]
theorem compatible_pair_of_eval_ne_zero (X : EquivariantVectorCovectorFamily a) {d φ} (hφ : etale_chart_condition p φ) (h : φ d ≠ 0) : Mri_100.compatible_ring_filtrations (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := exists_common_adjoint_representation a hφ h
  rw [(m X).1, (m X).2]
  exact (compatible_pair_map_iff _ _).2 X.adj_100
theorem eventual_residue_invariants (X : EquivariantVectorCovectorFamily a) {d} (hd : d ≠ 0) : (X.F d).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨g, m⟩ := equivariant_family_orbit_formula a hd
  rw [m]
  exact (cone_map_preserves_coordinate _ _ _).trans X.mean
theorem projection_weight_eq_sum (X : EquivariantVectorCovectorFamily a) {φ} (hφ : etale_chart_condition p φ) : (X.H φ).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨d, hd⟩ := exists_nonzero_eval_of_etale_chart hφ
  rw [(X.compatible_pair_of_eval_ne_zero hφ hd).mul_volume_ball_le_lintegral_of_circle_average, X.eventual_residue_invariants fun e => hd (by simp [e]), neg_zero]
theorem residue_model_values_eq (X : EquivariantVectorCovectorFamily a) {d} (hd : d ≠ 0) : isi_100 (X.F d) = isi_100 (X.f 0) := by
  obtain ⟨g, m⟩ := equivariant_family_orbit_formula a hd
  rw [m]
  exact map_preserves_integral_test _ _ _
theorem chart_height_eq (X : EquivariantVectorCovectorFamily a) {φ} (hφ : etale_chart_condition p φ) : isi_100 (X.H φ) = isi_100 (X.f 0) := by
  obtain ⟨d, hd⟩ := exists_nonzero_eval_of_etale_chart hφ
  rw [(X.compatible_pair_of_eval_ne_zero hφ hd).witt_matrix_residue_comparison, X.residue_model_values_eq fun e => hd (by simp [e])]

private theorem exists_translated_frame_1 (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) : ∃ g, TranslatedFrame a g (e p 1) (e p 0) (indexed_coordinate_functional p 1) (indexed_coordinate_functional p 0) :=
  exists_finite_congruence_representatives_1 a (coordinate_functional_pairing one_ne_zero)
private theorem bilinear_form_cross_eq_zero (X : EquivariantVectorCovectorFamily a) : matrix_family_bilinear_form (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := exists_translated_frame_1 a
  rw [f, h, m.f₀, m.h₁, bilinear_form_invariant, X.prime_measure_compatibility]
theorem theta_transformation_refl (X : EquivariantVectorCovectorFamily a) : theta_transformation_law X X :=
  ⟨X.adj_100.weighted_matrix_condition_self, X.adj_100.weighted_matrix_self,
    (X.adj_100.filtration_split_iff _).2 (by rw [matrix_family_pairing_comm _ (X.F _), X.residue_eq, X.bilinear_form_cross_eq_zero, add_zero]),
    (X.adj_100.filtration_split_iff _).2 (by rw [matrix_family_pairing_comm _ (X.F _), X.prime_measure_compatibility, matrix_family_pairing_comm, X.residue_identity, add_zero])⟩
private theorem theta_transformation_law.theta_frame_matrix_conditions (h : theta_transformation_law X Y) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) :
    Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.F u) ∧ Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.H φ) ∧
      Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.F v) ∧ Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := exists_finite_congruence_representatives_1 a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨adjoint_action_preserves_relation g h.1, adjoint_action_preserves_relation g h.2.1, adjoint_action_preserves_relation g h.2.2.1, adjoint_action_preserves_relation g h.2.2.2⟩
theorem theta_transformation_law.symm (h : theta_transformation_law X Y) : theta_transformation_law Y X := by
  have mab_100 := exists_common_matrix_levels X.adj_100 Y.adj_100 h.1 h.2.1
  have bivariate_polynomial_transform_4 := h.theta_frame_matrix_conditions (coordinate_functional_pairing one_ne_zero)
  have nonproportional_of_distinct_unit_residues := exists_common_matrix_levels X.adj_100 (Y.compatible_pair_of_eval_ne_zero (coordinate_functional_condition 1) (by simp)) bivariate_polynomial_transform_4.2.2.1 bivariate_polynomial_transform_4.2.2.2
  exact ⟨mab_100.1, mab_100.2, nonproportional_of_distinct_unit_residues.1, nonproportional_of_distinct_unit_residues.2⟩
theorem theta_transformation_law.congr {X' Y'} (h : theta_transformation_law X Y) (hX : Eqv X X') (hY : Eqv Y Y') : theta_transformation_law X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (exponent_ne_zero_1 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (coordinate_functional_condition 1)
  rw [theta_transformation_law, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem theta_transformation_law.weighted_condition_of_kernel_or_span (h : theta_transformation_law X Y) {d φ v} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) (wed_100 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : Mri_100.weighted_witt_matrix_condition (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_complementary_functional hφ hd wed_100 hf
    exact (h.theta_frame_matrix_conditions fr).2.2.1
  · obtain ⟨_, _, fr⟩ := exists_differential_generating_system hφ hd
    rw [X.map_smul_of_ne_zero c d (left_ne_zero_of_smul wed_100)]
    exact (h.theta_frame_matrix_conditions fr).1
theorem theta_transformation_law.weighted_matrix_of_theta_law (h : theta_transformation_law X Y) {d φ ψ} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) (hψ : etale_chart_condition p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : Mri_100.weighted_witt_matrix_condition (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_generating_vector hφ hd hψ hf
    exact (h.theta_frame_matrix_conditions fr).2.2.2
  · obtain ⟨_, _, fr⟩ := exists_differential_generating_system hφ hd
    rw [X.h_smul c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.theta_frame_matrix_conditions fr).2.1
theorem partial_sum_sq_eq_sq_mul_count (X : EquivariantVectorCovectorFamily a) (ι : ℕ ↪ ℕ) (n) :
    isi_100 (partial_sum (fun i => X.f (ι i)) n) ^ 2 = isi_100 (X.f 0) ^ 2 * n ∧
      isi_100 (partial_sum (fun i => X.h (ι i)) n) ^ 2 = isi_100 (X.f 0) ^ 2 * n := by
  have adj_100 : ∀ i, Mri_100.compatible_ring_filtrations (X.f (ι i)) (X.h (ι i)) := fun i => X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition _) (by simp)
  have fr : ∀ {i k}, i < k → DifferentialGeneratingSystem (e p (ι k)) (e p (ι i)) (indexed_coordinate_functional p (ι k)) (indexed_coordinate_functional p (ι i)) :=
    fun hik => coordinate_functional_pairing (ι.injective.ne hik.ne')
  refine ⟨orthogonal_partial_sum_norm_sq adj_100 (fun i => X.residue_model_values_eq (exponent_ne_zero_1 _)) (fun i k hik => ?_) n,
    orthogonal_partial_sum_norm_sq (fun i => (adj_100 i).symm) (fun i => X.chart_height_eq (coordinate_functional_condition _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := exists_finite_congruence_representatives_1 a (fr hik)
    exact ⟨(adj_100 k).exists_bounded_integral_realization (X.theta_transformation_refl.theta_frame_matrix_conditions (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, bilinear_form_invariant, X.residue_eq]⟩
  · obtain ⟨g, m⟩ := exists_finite_congruence_representatives_1 a (fr hik)
    exact ⟨((adj_100 k).exists_bounded_integral_realization (X.theta_transformation_refl.theta_frame_matrix_conditions (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, bilinear_form_invariant, X.residue_identity]⟩

private theorem bilinear_form_sign_bounds (X Y : EquivariantVectorCovectorFamily a) : (matrix_family_bilinear_form (X.f 1) (Y.f 0) ≤ 0 ∧ matrix_family_bilinear_form (X.f 1) (Y.h 0) ≤ 0) ∧
    matrix_family_bilinear_form (X.h 1) (Y.f 0) ≤ 0 ∧ matrix_family_bilinear_form (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => exists_finite_congruence_representatives_1 a (coordinate_functional_pairing (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.partial_sum_sq_eq_sq_mul_count subsequence_embedding n).1.le
  have hyps := fun n => (X.partial_sum_sq_eq_sq_mul_count subsequence_embedding n).2.le
  refine ⟨⟨lower_bound_nonpos (ξ := Y.f 0) lines fun i => ?_, lower_bound_nonpos (ξ := Y.h 0) lines fun i => ?_⟩,
    lower_bound_nonpos (ξ := Y.f 0) hyps fun i => ?_, lower_bound_nonpos (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← bilinear_form_invariant (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← bilinear_form_invariant (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← bilinear_form_invariant (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← bilinear_form_invariant (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure SignedPairingIdentities (X Y : EquivariantVectorCovectorFamily a) (u v : finite_coordinate_space p) (φ ψ : CommonFormallyEtaleHypersurfaceChart p) : Prop where
  assemble_coefficient_data : matrix_family_bilinear_form (X.F u) (Y.F u) = has_line_deriv_at_pairing X Y
  differentiability_condition_2 : matrix_family_bilinear_form (X.F u) (Y.H φ) = -has_line_deriv_at_pairing X Y
  HF : matrix_family_bilinear_form (X.H φ) (Y.F u) = -has_line_deriv_at_pairing X Y
  HH : matrix_family_bilinear_form (X.H φ) (Y.H φ) = has_line_deriv_at_pairing X Y
  pair_f_f_eq_zero : matrix_family_bilinear_form (X.F v) (Y.F u) = 0
  pair_f_h_eq_zero : matrix_family_bilinear_form (X.F v) (Y.H φ) = 0
  bilinear_form_eq_zero : matrix_family_bilinear_form (X.H ψ) (Y.F u) = 0
  pair_h_h_eq_zero : matrix_family_bilinear_form (X.H ψ) (Y.H φ) = 0
private theorem theta_transformation_law.exists_bounded_power_expansion (h : theta_transformation_law X Y) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) : SignedPairingIdentities X Y u v φ ψ := by
  obtain ⟨g, m⟩ := exists_finite_congruence_representatives_1 a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := bilinear_form_sign_bounds X Y
  have k₁ := (Y.adj_100.filtration_split_iff _).1 h.1
  have k₂ := (Y.adj_100.filtration_split_iff _).1 h.2.1
  have k₃ := (Y.adj_100.filtration_split_iff _).1 h.2.2.1
  have k₄ := (Y.adj_100.filtration_split_iff _).1 h.2.2.2
  have hle_110 := (X.adj_100.filtration_split_iff _).1 h.symm.1
  rw [matrix_family_pairing_comm _ (X.F _), matrix_family_pairing_comm _ (X.H _)] at hle_110
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, bilinear_form_invariant] <;> linarith
theorem theta_transformation_law.bilinear_form_eq_integral_mul (h : theta_transformation_law X Y) {d} (hd : d ≠ 0) : matrix_family_bilinear_form (X.F d) (Y.F d) = has_line_deriv_at_pairing X Y := by
  obtain ⟨_, _, _, fr⟩ := exists_differential_generators_of_ne_zero hd
  exact (h.exists_bounded_power_expansion fr).assemble_coefficient_data
theorem theta_transformation_law.pairing_eq_integral_mul (h : theta_transformation_law X Y) {φ} (hφ : etale_chart_condition p φ) : matrix_family_bilinear_form (X.H φ) (Y.H φ) = has_line_deriv_at_pairing X Y := by
  obtain ⟨_, _, _, fr⟩ := exists_differential_generators_of_etale hφ
  exact (h.exists_bounded_power_expansion fr).HH
theorem theta_transformation_law.theta_pairing_eq_ite (h : theta_transformation_law X Y) {d φ} (hφ : etale_chart_condition p φ) (hd : d ≠ 0) :
    matrix_family_bilinear_form (X.F d) (Y.H φ) = if φ d = 0 then 0 else -has_line_deriv_at_pairing X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := exists_generating_vector_covector hφ hd h₀
    exact (h.exists_bounded_power_expansion fr).pair_f_h_eq_zero
  · obtain ⟨_, _, fr⟩ := exists_differential_generating_system hφ h₀
    exact (h.exists_bounded_power_expansion fr).differentiability_condition_2
theorem theta_transformation_law.pairing_eq_zero_of_independent (h : theta_transformation_law X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    matrix_family_bilinear_form (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := exists_dual_functionals huv
  exact (h.exists_bounded_power_expansion fr.symm).pair_f_f_eq_zero
theorem theta_transformation_law.pairing_eq_zero_of_linear_independent (h : theta_transformation_law X Y) {φ ψ} (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : matrix_family_bilinear_form (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := exists_dual_vectors hφ hψ huv
  exact (h.exists_bounded_power_expansion fr.symm).pair_h_h_eq_zero
private theorem shadow_map_add_pair (g : residue_linear_subgroup p) (x y : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y := map_binary_sum _ _ x y
theorem pair_sum_eq_of_span_eq (X : EquivariantVectorCovectorFamily a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine common_measure_projective_identity (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => binary_sum_comm _ _)
    (fun c u v hc => by rw [X.map_smul_of_ne_zero c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := exists_dual_functionals huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.exists_chart_action_on_coordinates h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (indexed_coordinate_functional p 0) e
  rw [← map_add, ← X.equivariant_on_nonzero g _ ne, ← action_vector_apply, ← action_vector_apply, ← shadow_map_add_pair, ← shadow_map_add_pair, X.add_independent_shear_invariant]
theorem sum_eq_of_span_pair_eq (X : EquivariantVectorCovectorFamily a) {u v u' v'} (hu : etale_chart_condition p u) (wed_100 : etale_chart_condition p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine common_measure_projective_identity (P := singular_chart_submodule p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => binary_sum_comm _ _)
    (fun c u v hc => by rw [X.h_smul c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 wed_100.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := exists_dual_vectors ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exists_chart_action_on_coordinates h₁ h₂
  have fin : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (PrimeLocalAnalysis.e p 0),
    (singular_chart_submodule p).add_mem (coordinate_functional_condition 0).2 (coordinate_functional_condition 1).2⟩
  rw [← LinearMap.add_comp, ← X.dual_equivariant g _ fin, ← action_covector_apply, ← action_covector_apply, ← shadow_map_add_pair, ← shadow_map_add_pair, X.index_injectivity]
private theorem weighted_condition_add (X : EquivariantVectorCovectorFamily a) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) :
    Mri_100.compatible_ring_filtrations (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, Mri_100.weighted_witt_matrix_condition (X.F u) (X.H φ) z → Mri_100.weighted_witt_matrix_condition (X.F v) (X.H ψ) z →
      Mri_100.weighted_witt_matrix_condition (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero
  have o₂ := X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero
  obtain ⟨k₁, k₂⟩ := (X.theta_transformation_refl.theta_frame_matrix_conditions fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.weighted_matrix_condition_add o₁ k₁ k₂ h₂ h₁⟩
theorem compatible_vector_covector_pair (X : EquivariantVectorCovectorFamily a) : Mri_100.compatible_ring_filtrations X.V X.V' := (X.weighted_condition_add (coordinate_functional_pairing zero_ne_one)).1
theorem character_separation_of_nonvanishing (X : EquivariantVectorCovectorFamily a) {χ : CommonFormallyEtaleHypersurfaceChart p} (hχ : χ = 0 ∨ etale_chart_condition p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F v) (X.H ψ) S) {v ψ} (wed_100 : χ v = 0)
    (hψ : etale_chart_condition p ψ) (h' : ψ v ≠ 0) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := exists_translate_dist_sq hχ hψ h'
  have nonproportional_of_distinct_unit_residues : ∀ i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.f (i + N)) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v) ∧
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.h (i + N)) = -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' wed_100 fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (coordinate_functional_condition (i + N)) (by simp)
    constructor <;> linarith
  have le := lower_bound_nonpos (ξ := Mri_100.algebraic_independent_of_adjoin_eq_top S) (fun n => (X.partial_sum_sq_eq_sq_mul_count (addRightEmbedding N) n).1.le)
    fun i => ((matrix_family_pairing_comm _ _).trans (nonproportional_of_distinct_unit_residues i).1).ge
  have ge := lower_bound_nonpos (ξ := Mri_100.algebraic_independent_of_adjoin_eq_top S) (fun n => (X.partial_sum_sq_eq_sq_mul_count (addRightEmbedding N) n).2.le)
    fun i => ((matrix_family_pairing_comm _ _).trans (nonproportional_of_distinct_unit_residues i).2).ge
  have k : _ + _ = _ := h v ψ wed_100 hψ h'
  constructor <;> linarith

theorem compatible_pair_of_ne_1 (X : EquivariantVectorCovectorFamily a) {s t} (h : s ≠ t) : Mri_100.compatible_ring_filtrations (X.change_box_modulus s) (X.change_box_modulus t) := by
  have fr := projective_pair_generates h
  obtain ⟨k₁, k₂⟩ := (X.theta_transformation_refl.theta_frame_matrix_conditions fr.symm).2.2
  have := (X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero).symm.box (X.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero) k₁.symm k₂.symm
  rw [binary_sum_comm (X.H _)] at this
  exact this.smul _
private theorem theta_transformation_law.mixed_pairing_eq_neg_twice_derivative (h : theta_transformation_law X Y) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) :
    matrix_family_bilinear_form (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * has_line_deriv_at_pairing X Y ∧ matrix_family_bilinear_form (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * has_line_deriv_at_pairing X Y) := by
  have h_loc_13500 := X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero
  have h_loc_16528 := Y.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero
  have h_loc_5744 := Y.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero
  have h_loc_4553 := (h_loc_13500.exists_bounded_integral_realization (X.theta_transformation_refl.theta_frame_matrix_conditions fr.symm).2.2.1).symm
  obtain ⟨h_arg_13533, h_arg_6024, h_arg_8632, h_arg_5099⟩ := h.symm.theta_frame_matrix_conditions fr.symm
  have t := h.exists_bounded_power_expansion fr
  have t' := h.exists_bounded_power_expansion fr.symm
  constructor
  · rw [HomogeneousEliminationData.bilinear_form_add_cancel h_loc_13500.symm h_loc_5744.symm h_loc_4553 (h_loc_13500.exists_bounded_integral_realization h_arg_8632).symm (h_loc_13500.exists_bounded_integral_realization h_arg_6024).symm
      (h_loc_5744.exists_bounded_integral_realization (h.theta_frame_matrix_conditions fr.symm).2.2.1).symm (h_loc_5744.exists_bounded_integral_realization (Y.theta_transformation_refl.theta_frame_matrix_conditions fr.symm).2.2.1).symm
      (h_loc_5744.exists_bounded_integral_realization (h.theta_frame_matrix_conditions fr.symm).2.1).symm, t.assemble_coefficient_data, t.bilinear_form_eq_zero, t'.pair_f_h_eq_zero, t'.HH]
    ring
  · rw [HomogeneousEliminationData.bilinear_form_add_cancel h_loc_13500.symm h_loc_16528.symm h_loc_4553 (h_loc_13500.exists_bounded_integral_realization h_arg_13533).symm (h_loc_13500.exists_bounded_integral_realization h_arg_5099).symm
      (h_loc_16528.exists_bounded_integral_realization (h.theta_frame_matrix_conditions fr).1).symm (h_loc_16528.exists_bounded_integral_realization (Y.theta_transformation_refl.theta_frame_matrix_conditions fr).2.2.1).symm
      (h_loc_16528.exists_bounded_integral_realization (h.theta_frame_matrix_conditions fr).2.2.2).symm, t'.pair_f_f_eq_zero, t'.HF, t.differentiability_condition_2, t.pair_h_h_eq_zero]
    ring
private theorem exists_projective_rep_and_value (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : EquivariantVectorCovectorFamily a,
    X.V = X.F (projective_line_vector_1 s) ⊞₂ X.F (projective_line_vector_1 t) ∧ X.V' = X.H (projective_functional t) ⊞₂ X.H (projective_functional s) := by
  have fr : DifferentialGeneratingSystem (e p 0) (e p 1) (indexed_coordinate_functional p 0) (indexed_coordinate_functional p 1) := coordinate_functional_pairing zero_ne_one
  have fin : ∀ (c : ZMod p) (X : EquivariantVectorCovectorFamily a), X.V = X.F (projective_line_vector_1 c) ⊞₂ X.F (projective_line_vector_1 OnePoint.infty) ∧
      X.V' = X.H (projective_functional OnePoint.infty) ⊞₂ X.H (projective_functional c) := fun c X =>
    ⟨X.pair_sum_eq_of_span_eq fr.alg_100 (span_projective_line_vectors c), X.sum_eq_of_span_pair_eq fr.integrable_point_shift_base fr.integrable_base_shift_point fr.indep' (span_projective_functionals c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (binary_sum_comm _ _), (fin 0 X).2.trans (binary_sum_comm _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem theta_transformation_law.pairing_modulus_eq_ite (h : theta_transformation_law X Y) (s t) [Decidable (s = t)] :
    matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus t) = if s = t then has_line_deriv_at_pairing X Y / 2 else -has_line_deriv_at_pairing X Y / 2 := by
  rw [change_box_modulus, change_box_modulus, bilinear_form_smul_invariant]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := exists_projective_rep_and_value (a := a) s
    rw [← hst, (h.mixed_pairing_eq_neg_twice_derivative (projective_pair_generates ht')).1]
    push_cast
    ring
  · rw [(h.mixed_pairing_eq_neg_twice_derivative (projective_pair_generates hst)).2]
    push_cast
    ring
theorem theta_transformation_law.change_modulus_compatibility (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) :
    Mri_100.weighted_witt_matrix_condition (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus s) ∧ Mri_100.weighted_witt_matrix_condition (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus t) := by
  classical
  simp only [(Y.compatible_pair_of_ne_1 hst).filtration_split_iff, h.pairing_modulus_eq_ite, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem theta_transformation_law.weighted_conditions_of_theta_law (h : theta_transformation_law X Y) (s) : Mri_100.weighted_witt_matrix_condition Y.V Y.V' (X.change_box_modulus s) ∧
    Mri_100.weighted_witt_matrix_condition Y.V Y.V' (X.F (projective_line_vector_1 s)) ∧ Mri_100.weighted_witt_matrix_condition Y.V Y.V' (X.H (projective_functional s)) := by
  obtain ⟨t, hst, hV⟩ := exists_projective_rep_and_value (a := a) s
  have fr := projective_pair_generates hst
  have fintype_matrix_fiber := (Y.weighted_condition_add fr).2 _ (h.theta_frame_matrix_conditions fr).1 (h.theta_frame_matrix_conditions fr.symm).2.2.1
  have trace_projected_ad_mul_ad := (Y.weighted_condition_add fr).2 _ (h.theta_frame_matrix_conditions fr).2.2.2 (h.theta_frame_matrix_conditions fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at fintype_matrix_fiber trace_projected_ad_mul_ad
  exact ⟨Y.compatible_vector_covector_pair.weighted_matrix_condition_smul_2 (Y.compatible_vector_covector_pair.weighted_matrix_condition_add_2 fintype_matrix_fiber trace_projected_ad_mul_ad) _, fintype_matrix_fiber, trace_projected_ad_mul_ad⟩
private theorem half_smul_double (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_metric_cone_box, smul_add_smul_same, add_halves, one_smul]
theorem change_box_add_half (X : EquivariantVectorCovectorFamily a) (s) : X.change_box_modulus s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (projective_line_vector_1 s) ∧
    X.change_box_modulus s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (projective_functional s) := by
  obtain ⟨t, hst, hV⟩ := exists_projective_rep_and_value (a := a) s
  have fr := projective_pair_generates hst
  have o₁ := X.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero
  have o₂ := X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero
  have k₁ := o₁.exists_bounded_integral_realization (X.theta_transformation_refl.theta_frame_matrix_conditions fr).2.2.2
  have k₂ := (o₂.exists_bounded_integral_realization (X.theta_transformation_refl.theta_frame_matrix_conditions fr.symm).2.2.1).symm
  constructor
  · rw [change_box_modulus, ← smul_metric_cone_box, (hV X).1, HomogeneousEliminationData.add_elimination_cancel o₂.symm k₂ k₂, half_smul_double]
  · rw [change_box_modulus, ← smul_metric_cone_box, (hV X).2, binary_sum_comm (X.F _), binary_sum_comm (X.H (projective_functional t)), HomogeneousEliminationData.add_elimination_cancel o₁ k₁ k₁,
      half_smul_double]
theorem Eqv.change_box_modulus (h : Eqv X Y) (s) : X.change_box_modulus s = Y.change_box_modulus s := by
  rw [EquivariantVectorCovectorFamily.change_box_modulus, EquivariantVectorCovectorFamily.change_box_modulus, h.F (basis_add_smul_ne_zero s), h.H (projective_point_condition_2 s)]
private theorem action_smul (g : residue_linear_subgroup p) (t : ℝ≥0) (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (t • x) = t • a.adjoint_sub_eq_smul_imaginary_unit g x := map_cone_smul _ _ t x
private theorem change_box_infty_eq_half_sum (X : EquivariantVectorCovectorFamily a) {m : ℕ} (hm : m ≠ 0) :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 m) (X.change_box_modulus (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 m) (X.change_box_modulus OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.change_box_modulus (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1)) = _
    rw [binary_sum_comm, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.h_smul _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.change_box_modulus OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, action_smul, shadow_map_add_pair, action_vector_apply, action_covector_apply, residue_elementary_transform, measure_relation_eq, chart_action_perm, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem elementary_transform_equivariance (X : EquivariantVectorCovectorFamily a) (n : ℕ) :
    Tendsto (inductive_mean fun l => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) (X.change_box_modulus (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (inductive_mean fun l => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) (X.change_box_modulus OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have local_derivation_defect_le := fun l => (X.theta_transformation_refl.theta_frame_matrix_conditions (coordinate_functional_pairing (l + n).succ_ne_zero.symm)).2.2
  have sums_1 := X.partial_sum_sq_eq_sq_mul_count (addRightEmbedding (n + 1))
  simp only [fun l => (X.change_box_infty_eq_half_sum (l + n).succ_ne_zero).1, fun l => (X.change_box_infty_eq_half_sum (l + n).succ_ne_zero).2]
  exact ⟨tendsto_inductive_mean_smul X.adj_100 (fun l => X.adj_100.exists_bounded_integral_realization (local_derivation_defect_le l).2) (fun k => (sums_1 k).2) _,
    tendsto_inductive_mean_smul X.adj_100.symm (fun l => (X.adj_100.exists_bounded_integral_realization (local_derivation_defect_le l).1).symm) (fun k => (sums_1 k).1) _⟩
end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
