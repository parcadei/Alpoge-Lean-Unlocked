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
def change_box_modulus (X : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (projective_line_vector_1 s) ⊞₂ X.H
    (projective_functional s))
abbrev has_line_deriv_at_pairing (X Y : EquivariantVectorCovectorFamily a) : ℝ := matrix_family_bilinear_form (X.f 0) (Y.f 0)
def V (X : EquivariantVectorCovectorFamily a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : EquivariantVectorCovectorFamily a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : EquivariantVectorCovectorFamily a}

section PhasedCongruenceEquiv
open SymmetricPairing
variable {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
private theorem action_vector_apply (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) (i : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit g (X.f i) = X.F (g.1 (e p i)) :=
  X.equivariant_on_nonzero g _ (exponent_ne_zero_1 i)

private theorem action_covector_apply (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) (i : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit g (X.h i) = X.H (chart_action_reindex g (indexed_coordinate_functional p
    i)) :=
  X.dual_equivariant g _ (coordinate_functional_condition i)

private structure TranslatedFrame (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (g : residue_linear_subgroup p) (u v : finite_coordinate_space p) (φ ψ : CommonFormallyEtaleHypersurfaceChart p) : Prop where
  f₀ : ∀ X : EquivariantVectorCovectorFamily a, X.F u = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0)
  f₁ : ∀ X : EquivariantVectorCovectorFamily a, X.F v = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 1)
  h₀ : ∀ X : EquivariantVectorCovectorFamily a, X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0)
  h₁ : ∀ X : EquivariantVectorCovectorFamily a, X.H ψ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 1)
private theorem exists_finite_congruence_representatives_1 (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (h : DifferentialGeneratingSystem u v φ ψ) : ∃ g, TranslatedFrame a g u v φ ψ := by
  have h₁ := inv_ne_zero h.phi_apply_ne_zero
  have h₂ := inv_ne_zero h.psi_apply_ne_zero
  obtain ⟨g, symmetric_shear_conjugation, g1, h_loc_15360, backward_orbit_level_compatibility⟩ := DifferentialGeneratingSystem.exists_chart_action_on_coordinates (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.integrable_point_shift_base.smul h₁, h.integrable_base_shift_point.smul h₂, by simp [h.phi_apply_ne_zero], by simp [h.psi_apply_ne_zero], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.phi_apply_ne_zero]) (by simp [h.psi_apply_ne_zero])
  exact ⟨g, ⟨fun X => by rw [action_vector_apply, symmetric_shear_conjugation], fun X => by rw [action_vector_apply, g1],
    fun X => by rw [action_covector_apply, h_loc_15360, X.h_smul _ _ h₁], fun X => by rw [action_covector_apply, backward_orbit_level_compatibility, X.h_smul _ _ h₂]⟩⟩

private theorem bilinear_form_invariant (g : residue_linear_subgroup p) (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y :=
  map_preserves_bilinear_form_1 _ _ x y

private theorem equivariant_family_orbit_formula (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (hu : u ≠ 0) : ∃ g, ∀ X : EquivariantVectorCovectorFamily a, X.F u = a.adjoint_sub_eq_smul_imaginary_unit g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_differential_generators_of_ne_zero hu
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a fr
  exact ⟨g, hg.f₀⟩

private theorem exists_common_equivariant_action (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (hφ : etale_chart_condition p φ) :
    ∃ g, ∀ X : EquivariantVectorCovectorFamily a, X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := exists_differential_generators_of_etale hφ
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a fr
  exact ⟨g, hg.h₀⟩

private theorem exists_common_adjoint_representation (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (hφ : etale_chart_condition p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : EquivariantVectorCovectorFamily a, X.F u = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0) ∧ X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := exists_differential_generating_system hφ h
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end PhasedCongruenceEquiv
open SymmetricPairing

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := equivariant_family_orbit_formula a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : etale_chart_condition p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := exists_common_equivariant_action a hφ
  rw [hg X, hg Y, h.2]

theorem compatible_pair_of_eval_ne_zero (X : EquivariantVectorCovectorFamily a) {d φ} (hφ : etale_chart_condition p φ) (h : φ d ≠ 0) : Mri_100.compatible_ring_filtrations (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := exists_common_adjoint_representation a hφ h
  rw [(hg X).1, (hg X).2]
  exact (compatible_pair_map_iff _ _).mpr X.adj_100

theorem eventual_residue_invariants (X : EquivariantVectorCovectorFamily a) {d} (hd : d ≠ 0) : (X.F d).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨g, hg⟩ := equivariant_family_orbit_formula a hd
  rw [hg X]
  exact (cone_map_preserves_coordinate _ _ _).trans X.mean

theorem projection_weight_eq_sum (X : EquivariantVectorCovectorFamily a) {φ} (hφ : etale_chart_condition p φ) : (X.H φ).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨g, hg⟩ := exists_common_equivariant_action a hφ
  rw [hg X]
  exact (cone_map_preserves_coordinate _ _ _).trans (by rw [X.adj_100.mul_volume_ball_le_lintegral_of_circle_average, X.mean, neg_zero])

theorem residue_model_values_eq (X : EquivariantVectorCovectorFamily a) {d} (hd : d ≠ 0) : isi_100 (X.F d) = isi_100 (X.f 0) := by
  obtain ⟨g, hg⟩ := equivariant_family_orbit_formula a hd
  rw [hg X]
  exact map_preserves_integral_test _ _ _

theorem chart_height_eq (X : EquivariantVectorCovectorFamily a) {φ} (hφ : etale_chart_condition p φ) : isi_100 (X.H φ) = isi_100 (X.f 0) := by
  obtain ⟨g, hg⟩ := exists_common_equivariant_action a hφ
  rw [hg X]
  exact (map_preserves_integral_test _ _ _).trans X.adj_100.witt_matrix_residue_comparison

private theorem coordinate_functional_basis_ne_zero_1 (j : ℕ) : indexed_coordinate_functional p j (e p j) ≠ 0 := (coordinate_functional_pairing (Nat.succ_ne_self j).symm).phi_apply_ne_zero

private theorem equivariant_pair_compatible_1 (X : EquivariantVectorCovectorFamily a) (j : ℕ) : Mri_100.compatible_ring_filtrations (X.f j) (X.h j) := X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition j)
    (coordinate_functional_basis_ne_zero_1 j)

private theorem coordinate_pairing_eq_zero (X : EquivariantVectorCovectorFamily a) {i j : ℕ} (h : i ≠ j) :
    matrix_family_bilinear_form (X.F (e p i)) (X.F (e p j)) = 0 ∧ matrix_family_bilinear_form (X.H (indexed_coordinate_functional p i)) (X.H (indexed_coordinate_functional p j)) = 0 := by
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a (coordinate_functional_pairing (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, bilinear_form_invariant, bilinear_form_invariant]
  exact ⟨X.residue_eq, X.residue_identity⟩

private theorem bilinear_form_cross_eq_zero (X : EquivariantVectorCovectorFamily a) : matrix_family_bilinear_form (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a (coordinate_functional_pairing one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, bilinear_form_invariant]
  exact X.prime_measure_compatibility

theorem theta_transformation_refl (X : EquivariantVectorCovectorFamily a) : theta_transformation_law X X :=
  ⟨X.adj_100.weighted_matrix_condition_self, X.adj_100.weighted_matrix_self,
    (X.adj_100.filtration_split_iff _).2 (by rw [matrix_family_pairing_comm, X.residue_eq, bilinear_form_cross_eq_zero, add_zero]),
    (X.adj_100.filtration_split_iff _).2 (by rw [matrix_family_pairing_comm, X.prime_measure_compatibility, matrix_family_pairing_comm, X.residue_identity, add_zero])⟩

private theorem theta_transformation_law.theta_frame_matrix_conditions (h : theta_transformation_law X Y) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) :
    Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.F u) ∧ Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.H φ) ∧
      Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.F v) ∧ Mri_100.weighted_witt_matrix_condition (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(map_weighted_matrix_condition _ _).2 h.1, (map_weighted_matrix_condition _ _).2 h.2.1, (map_weighted_matrix_condition _ _).2 h.2.2.1, (map_weighted_matrix_condition
    _ _).2 h.2.2.2⟩

theorem theta_transformation_law.symm (h : theta_transformation_law X Y) : theta_transformation_law Y X := by
  have h' := h.theta_frame_matrix_conditions (coordinate_functional_pairing (p := p) (one_ne_zero (α := ℕ)))
  have k := exists_common_matrix_levels X.adj_100 Y.adj_100 h.1 h.2.1
  have k' := exists_common_matrix_levels X.adj_100 (equivariant_pair_compatible_1 Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem theta_transformation_law.congr {X' Y'} (h : theta_transformation_law X Y) (hX : Eqv X X') (hY : Eqv Y Y') : theta_transformation_law X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (exponent_ne_zero_1 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (coordinate_functional_condition 1)).symm
  rw [theta_transformation_law, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem theta_transformation_law.weighted_condition_of_kernel_or_span (h : theta_transformation_law X Y) {d φ v} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) (wed_100 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : Mri_100.weighted_witt_matrix_condition (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := exists_complementary_functional hφ hd wed_100 hf
    exact (h.theta_frame_matrix_conditions fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := exists_differential_generating_system hφ hd
    rw [X.map_smul_of_ne_zero c d (by rintro rfl; exact wed_100 (zero_smul _ d))]
    exact (h.theta_frame_matrix_conditions fr).1

theorem theta_transformation_law.weighted_matrix_of_theta_law (h : theta_transformation_law X Y) {d φ ψ} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) (hψ : etale_chart_condition p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : Mri_100.weighted_witt_matrix_condition (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := exists_generating_vector hφ hd hψ hf
    exact (h.theta_frame_matrix_conditions fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := exists_differential_generating_system hφ hd
    rw [X.h_smul c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.theta_frame_matrix_conditions fr).2.1

theorem partial_sum_sq_eq_sq_mul_count (X : EquivariantVectorCovectorFamily a) (ι : ℕ ↪ ℕ) (n) :
    isi_100 (partial_sum (fun i => X.f (ι i)) n) ^ 2 = isi_100 (X.f 0) ^ 2 * n ∧
      isi_100 (partial_sum (fun i => X.h (ι i)) n) ^ 2 = isi_100 (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨orthogonal_partial_sum_norm_sq (x' := fun i => X.h (ι i)) (fun i => equivariant_pair_compatible_1 X _) (fun i => X.residue_model_values_eq (exponent_ne_zero_1
    _))
      (fun i k hk => ⟨(equivariant_pair_compatible_1 X _).exists_bounded_integral_realization ((theta_transformation_refl X).weighted_condition_of_kernel_or_span (coordinate_functional_condition _) (coordinate_functional_basis_ne_zero_1 _) (exponent_ne_zero_1
        _)
        (.inl (coordinate_functional_pairing (hi hk)).eq₁)), (coordinate_pairing_eq_zero X (hi hk)).1⟩) n,
    orthogonal_partial_sum_norm_sq (x' := fun i => X.f (ι i)) (fun i => (equivariant_pair_compatible_1 X _).symm) (fun i => X.chart_height_eq
      (coordinate_functional_condition _))
      (fun i k hk => ⟨(equivariant_pair_compatible_1 X _).symm.exists_bounded_integral_realization ((theta_transformation_refl X).weighted_matrix_of_theta_law (coordinate_functional_condition _) (coordinate_functional_basis_ne_zero_1 _)
        (coordinate_functional_condition _) (.inl (coordinate_functional_pairing (hi hk).symm).eq₁)).symm, (coordinate_pairing_eq_zero X (hi hk)).2⟩) n⟩

private theorem bilinear_form_sign_bounds (X Y : EquivariantVectorCovectorFamily a) : (matrix_family_bilinear_form (X.f 1) (Y.f 0) ≤ 0 ∧ matrix_family_bilinear_form (X.f 1) (Y.h 0) ≤ 0) ∧
    matrix_family_bilinear_form (X.h 1) (Y.f 0) ≤ 0 ∧ matrix_family_bilinear_form (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => exists_finite_congruence_representatives_1 a (coordinate_functional_pairing (p := p) (j := subsequence_embedding i) (Nat.succ_ne_zero i).symm)
  have b := partial_sum_sq_eq_sq_mul_count X subsequence_embedding
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, isi_100 (partial_sum x n) ^ 2 = isi_100 (X.f 0) ^ 2 * n)
    (he : ∀ i, matrix_family_bilinear_form (x i) ξ = matrix_family_bilinear_form (x 0) ξ) => lower_bound_nonpos (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ subsequence_embedding) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ subsequence_embedding) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ subsequence_embedding) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ subsequence_embedding) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ matrix_family_bilinear_form (hg.f₁ X) (hg.f₀ Y)).trans (bilinear_form_invariant g _ _),
    (congrArg₂ matrix_family_bilinear_form (hg.f₁ X) (hg.h₀ Y)).trans (bilinear_form_invariant g _ _),
    (congrArg₂ matrix_family_bilinear_form (hg.h₁ X) (hg.f₀ Y)).trans (bilinear_form_invariant g _ _),
    (congrArg₂ matrix_family_bilinear_form (hg.h₁ X) (hg.h₀ Y)).trans (bilinear_form_invariant g _ _)]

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
  obtain ⟨g, hg⟩ := exists_finite_congruence_representatives_1 a fr
  have shifted_commutator_sandwich_eq_zero := (X.adj_100.filtration_split_iff _).1 h.symm.1
  have mul_106 := (Y.adj_100.filtration_split_iff _).1 h.1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (Y.adj_100.filtration_split_iff _).1 h.2.1
  have scaled_product_le_scaled_sq := (Y.adj_100.filtration_split_iff _).1 h.2.2.1
  have connected_invariant_open_comparison := (Y.adj_100.filtration_split_iff _).1 h.2.2.2
  have n := bilinear_form_sign_bounds X Y
  rw [matrix_family_pairing_comm (Y.f 0), matrix_family_pairing_comm (Y.f 0)] at shifted_commutator_sandwich_eq_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, bilinear_form_invariant, has_line_deriv_at_pairing] <;> linarith

theorem theta_transformation_law.bilinear_form_eq_integral_mul (h : theta_transformation_law X Y) {d} (hd : d ≠ 0) : matrix_family_bilinear_form (X.F d) (Y.F d) = has_line_deriv_at_pairing X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_differential_generators_of_ne_zero hd
  exact (h.exists_bounded_power_expansion fr).assemble_coefficient_data

theorem theta_transformation_law.pairing_eq_integral_mul (h : theta_transformation_law X Y) {φ} (hφ : etale_chart_condition p φ) : matrix_family_bilinear_form (X.H φ) (Y.H φ) = has_line_deriv_at_pairing X Y := by
  obtain ⟨u, v, ψ, fr⟩ := exists_differential_generators_of_etale hφ
  exact (h.exists_bounded_power_expansion fr).HH

theorem theta_transformation_law.theta_pairing_eq_ite (h : theta_transformation_law X Y) {d φ} (hφ : etale_chart_condition p φ) (hd : d ≠ 0) :
    matrix_family_bilinear_form (X.F d) (Y.H φ) = if φ d = 0 then 0 else -has_line_deriv_at_pairing X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := exists_generating_vector_covector hφ hd h0
    exact (h.exists_bounded_power_expansion fr).pair_f_h_eq_zero
  · obtain ⟨v, ψ, fr⟩ := exists_differential_generating_system hφ h0
    exact (h.exists_bounded_power_expansion fr).differentiability_condition_2

theorem theta_transformation_law.pairing_eq_zero_of_independent (h : theta_transformation_law X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    matrix_family_bilinear_form (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := exists_dual_functionals huv
  exact (h.exists_bounded_power_expansion fr.symm).pair_f_f_eq_zero

theorem theta_transformation_law.pairing_eq_zero_of_linear_independent (h : theta_transformation_law X Y) {φ ψ} (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : matrix_family_bilinear_form (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := exists_dual_vectors hφ hψ huv
  exact (h.exists_bounded_power_expansion fr.symm).pair_h_h_eq_zero

private theorem shadow_map_add_pair (g : residue_linear_subgroup p) (x y : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y :=
  map_binary_sum _ _ x y

private theorem primal_add_of_linear_independent (X : EquivariantVectorCovectorFamily a) {u v : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := exists_dual_functionals h
  obtain ⟨g, rfl, rfl, -⟩ := fr.exists_chart_action_on_coordinates h₁ h₂
  rw [← map_add, ← X.equivariant_on_nonzero g _ (by simpa [projective_line_vector_1] using basis_add_smul_ne_zero ((1 : ZMod p) : OnePoint (ZMod
    p))), ← action_vector_apply, ← action_vector_apply,
    ← shadow_map_add_pair, ← shadow_map_add_pair, X.add_independent_shear_invariant]

private theorem dual_add_of_linear_independent (X : EquivariantVectorCovectorFamily a) {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := exists_dual_vectors hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exists_chart_action_on_coordinates h₁ h₂
  rw [← LinearMap.add_comp, ← X.dual_equivariant g _ (by simpa [projective_functional, add_comm] using
    (projective_point_condition_2 ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← action_covector_apply, ← action_covector_apply, ← shadow_map_add_pair, ← shadow_map_add_pair, X.index_injectivity]

theorem pair_sum_eq_of_span_eq (X : EquivariantVectorCovectorFamily a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  common_measure_projective_identity (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => binary_sum_comm _ _)
    (fun c u v hc => by simp only [X.map_smul_of_ne_zero c u hc]) (fun _ _ _ _ h => X.primal_add_of_linear_independent h) trivial trivial
      h hs

theorem sum_eq_of_span_pair_eq (X : EquivariantVectorCovectorFamily a) {u v u' v'} (hu : etale_chart_condition p u) (wed_100 : etale_chart_condition p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  common_measure_projective_identity (P := singular_chart_submodule p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => binary_sum_comm _ _)
    (fun c u v hc => by simp only [X.h_smul c u hc])
    (fun _ hu _ wed_100 h => X.dual_add_of_linear_independent ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), wed_100⟩ h) hu.2 wed_100.2 h hs

private theorem weighted_condition_add (X : EquivariantVectorCovectorFamily a) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) :
    Mri_100.compatible_ring_filtrations (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, Mri_100.weighted_witt_matrix_condition (X.F u) (X.H φ) z → Mri_100.weighted_witt_matrix_condition (X.F
      v) (X.H ψ) z →
      Mri_100.weighted_witt_matrix_condition (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (theta_transformation_refl X).theta_frame_matrix_conditions fr
  have o := X.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero
  have o' := X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero
  rw [binary_sum_comm (X.F u), binary_sum_comm (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.weighted_matrix_condition_add o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem compatible_vector_covector_pair (X : EquivariantVectorCovectorFamily a) : Mri_100.compatible_ring_filtrations X.V X.V' :=
  (weighted_condition_add X (coordinate_functional_pairing zero_ne_one)).1

theorem character_separation_of_nonvanishing (X : EquivariantVectorCovectorFamily a) {χ : CommonFormallyEtaleHypersurfaceChart p} (hχ : χ = 0 ∨ etale_chart_condition p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F v) (X.H ψ) S) {v ψ} (wed_100 : χ v =
      0)
    (hψ : etale_chart_condition p ψ) (h' : ψ v ≠ 0) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := exists_translate_dist_sq hχ hψ h'
  have c : ∀ n ≥ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F (e p n)) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v) ∧
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.H (indexed_coordinate_functional p n)) = -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v) := by
    intro n hn
    obtain ⟨h_arg_4527, ψ', hψ', hv', hn'⟩ := hN n hn
    have shifted_commutator_sandwich_eq_zero := h _ _ h_arg_4527 hψ' hn'
    have mul_106 := h _ _ wed_100 hψ' hv'
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := h _ _ h_arg_4527 (coordinate_functional_condition n) (coordinate_functional_basis_ne_zero_1 n)
    unfold Mri_100.filtration_pair_compatible_1 at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := partial_sum_sq_eq_sq_mul_count X ι
  have l1 := lower_bound_nonpos (x := X.f ∘ ι) (ξ := Mri_100.algebraic_independent_of_adjoin_eq_top S) (t := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [matrix_family_pairing_comm ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have exists_square_decomposition_of_quartic := lower_bound_nonpos (x := X.h ∘ ι) (ξ := Mri_100.algebraic_independent_of_adjoin_eq_top S) (t := -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [matrix_family_pairing_comm ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ wed_100 hψ h'
  unfold Mri_100.filtration_pair_compatible_1 at k
  constructor <;> linarith

theorem compatible_pair_of_ne_1 (X : EquivariantVectorCovectorFamily a) {s t} (h : s ≠ t) : Mri_100.compatible_ring_filtrations (X.change_box_modulus s) (X.change_box_modulus t) := by
  have fr := projective_pair_generates h
  have k := (theta_transformation_refl X).theta_frame_matrix_conditions fr
  have o := (X.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero).box (X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero).symm k.2.2.2 k.2.2.1
  rw [binary_sum_comm (X.H (projective_functional s))] at o
  exact o.smul _

private theorem theta_transformation_law.mixed_pairing_eq_neg_twice_derivative (h : theta_transformation_law X Y) {u v φ ψ} (fr : DifferentialGeneratingSystem u v φ ψ) :
    matrix_family_bilinear_form (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * has_line_deriv_at_pairing X Y ∧ matrix_family_bilinear_form (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * has_line_deriv_at_pairing X Y) := by
  have P : ∀ {x y z : M.F}, Mri_100.compatible_ring_filtrations x y → Mri_100.weighted_witt_matrix_condition y x z → HomogeneousEliminationData x y z := fun o k => o.exists_bounded_integral_realization k.symm
  have h_loc_13500 := (X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero).symm
  have h_loc_11384 := (Y.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero).symm
  have h_loc_2206 := (Y.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero).symm
  have a1 := (theta_transformation_refl X).theta_frame_matrix_conditions fr.symm
  have a2 := h.symm.theta_frame_matrix_conditions fr.symm
  have a3 := h.theta_frame_matrix_conditions fr.symm
  have le_one_sub_inv_mul := (theta_transformation_refl Y).theta_frame_matrix_conditions fr.symm
  have evr_100 := h.theta_frame_matrix_conditions fr
  have blm_100 := (theta_transformation_refl Y).theta_frame_matrix_conditions fr
  have t := h.exists_bounded_power_expansion fr
  have t' := h.exists_bounded_power_expansion fr.symm
  rw [HomogeneousEliminationData.bilinear_form_add_cancel h_loc_13500 h_loc_11384 (P h_loc_13500 a1.2.2.1) (P h_loc_13500 a2.2.2.1) (P h_loc_13500 a2.2.1) (P h_loc_11384 a3.2.2.1) (P h_loc_11384
    le_one_sub_inv_mul.2.2.1)
      (P h_loc_11384 a3.2.1),
    HomogeneousEliminationData.bilinear_form_add_cancel h_loc_13500 h_loc_2206 (P h_loc_13500 a1.2.2.1) (P h_loc_13500 a2.1) (P h_loc_13500 a2.2.2.2) (P h_loc_2206 evr_100.1) (P h_loc_2206 blm_100.2.2.1)
      (P h_loc_2206 evr_100.2.2.2)]
  constructor <;> linarith [t.assemble_coefficient_data, t.bilinear_form_eq_zero, t'.pair_f_h_eq_zero, t'.HH, t'.pair_f_f_eq_zero, t'.HF, t.differentiability_condition_2, t.pair_h_h_eq_zero]

private theorem exists_projective_rep_and_value (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : EquivariantVectorCovectorFamily a,
    X.V = X.F (projective_line_vector_1 s) ⊞₂ X.F (projective_line_vector_1 t) ∧ X.V' = X.H (projective_functional t) ⊞₂ X.H (projective_functional s) := by
  have i := (coordinate_functional_pairing (p := p) zero_ne_one).alg_100
  have i' := (coordinate_functional_pairing (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.pair_sum_eq_of_span_eq i ((span_projective_line_vectors 0).trans (by rw [Set.pair_comm])),
        (X.sum_eq_of_span_pair_eq (coordinate_functional_condition 0) (coordinate_functional_condition 1) i' (span_projective_functionals 0)).trans (binary_sum_comm _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.pair_sum_eq_of_span_eq i (span_projective_line_vectors c), X.sum_eq_of_span_pair_eq (coordinate_functional_condition 0) (coordinate_functional_condition 1) i' (span_projective_functionals c)⟩⟩

theorem theta_transformation_law.pairing_modulus_eq_ite (h : theta_transformation_law X Y) (s t) [Decidable (s = t)] :
    matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus t) = if s = t then has_line_deriv_at_pairing X Y / 2 else -has_line_deriv_at_pairing X Y / 2 := by
  rw [change_box_modulus, change_box_modulus, bilinear_form_smul_invariant]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := exists_projective_rep_and_value (a := a) s
    rw [(h.mixed_pairing_eq_neg_twice_derivative (projective_pair_generates ht')).1]
    push_cast
    ring
  · rw [(h.mixed_pairing_eq_neg_twice_derivative (projective_pair_generates hst)).2]
    push_cast
    ring

theorem theta_transformation_law.change_modulus_compatibility (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) :
    Mri_100.weighted_witt_matrix_condition (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus s) ∧ Mri_100.weighted_witt_matrix_condition (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus t) := by
  classical
  have o := Y.compatible_pair_of_ne_1 hst
  refine ⟨(o.filtration_split_iff _).2 ?_, (o.filtration_split_iff _).2 ?_⟩ <;> rw [h.pairing_modulus_eq_ite, h.pairing_modulus_eq_ite] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem theta_transformation_law.weighted_conditions_of_theta_law (h : theta_transformation_law X Y) (s) : Mri_100.weighted_witt_matrix_condition Y.V Y.V' (X.change_box_modulus s) ∧
    Mri_100.weighted_witt_matrix_condition Y.V Y.V' (X.F (projective_line_vector_1 s)) ∧ Mri_100.weighted_witt_matrix_condition Y.V Y.V' (X.H (projective_functional s)) := by
  obtain ⟨t, hst, hV⟩ := exists_projective_rep_and_value (a := a) s
  have fr := projective_pair_generates hst
  have k := h.theta_frame_matrix_conditions fr
  have k' := h.theta_frame_matrix_conditions fr.symm
  obtain ⟨o, ok⟩ := weighted_condition_add Y fr
  rw [(hV Y).1, (hV Y).2]
  have fintype_matrix_fiber := ok _ k.1 k'.2.2.1
  have trace_projected_ad_mul_ad := ok _ k.2.2.2 k'.2.1
  exact ⟨o.weighted_matrix_condition_smul_2 (o.weighted_matrix_condition_add_2 fintype_matrix_fiber trace_projected_ad_mul_ad) _, fintype_matrix_fiber, trace_projected_ad_mul_ad⟩

private theorem half_smul_double (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := smul_add_smul_same (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem change_box_add_half (X : EquivariantVectorCovectorFamily a) (s) : X.change_box_modulus s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (projective_line_vector_1 s) ∧
    X.change_box_modulus s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (projective_functional s) := by
  obtain ⟨t, hst, hV⟩ := exists_projective_rep_and_value (a := a) s
  have fr := projective_pair_generates hst
  have k := (theta_transformation_refl X).theta_frame_matrix_conditions fr
  have k' := (theta_transformation_refl X).theta_frame_matrix_conditions fr.symm
  have o := X.compatible_pair_of_eval_ne_zero fr.integrable_point_shift_base fr.phi_apply_ne_zero
  have o' := (X.compatible_pair_of_eval_ne_zero fr.integrable_base_shift_point fr.psi_apply_ne_zero).symm
  rw [(hV X).1, (hV X).2, change_box_modulus, ← smul_metric_cone_box, ← smul_metric_cone_box,
    HomogeneousEliminationData.add_elimination_cancel o' (o'.exists_bounded_integral_realization k'.2.2.1.symm) (o'.exists_bounded_integral_realization k'.2.2.1.symm), binary_sum_comm (X.F _) (X.H _),
    binary_sum_comm (X.H (projective_functional t)), HomogeneousEliminationData.add_elimination_cancel o (o.exists_bounded_integral_realization k.2.2.2) (o.exists_bounded_integral_realization k.2.2.2), half_smul_double,
    half_smul_double]
  exact ⟨rfl, rfl⟩

theorem Eqv.change_box_modulus (h : Eqv X Y) (s) : X.change_box_modulus s = Y.change_box_modulus s := by
  rw [EquivariantVectorCovectorFamily.change_box_modulus, EquivariantVectorCovectorFamily.change_box_modulus, h.F (basis_add_smul_ne_zero s), h.H (projective_point_condition_2 s)]

private theorem action_smul (g : residue_linear_subgroup p) (t : ℝ≥0) (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (t • x) = t • a.adjoint_sub_eq_smul_imaginary_unit g x :=
  map_cone_smul _ _ t x

private theorem change_box_infty_eq_half_sum (X : EquivariantVectorCovectorFamily a) (m : ℕ) :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (m + 1)) (X.change_box_modulus (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (m + 1)) (X.change_box_modulus OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (residue_elementary_transform p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [residue_elementary_transform, residue_action_of_fin_perm, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (residue_elementary_transform p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [residue_elementary_transform, residue_action_of_fin_perm, e]
  have t0 : chart_action_reindex (residue_elementary_transform p 1 (m + 1)) (indexed_coordinate_functional p 0) = indexed_coordinate_functional p 0 := by
    ext v
    simp [residue_elementary_transform, residue_action_of_fin_perm, indexed_coordinate_functional, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : chart_action_reindex (residue_elementary_transform p 1 (m + 1)) (indexed_coordinate_functional p 1) = indexed_coordinate_functional p (m + 1) := by
    ext v
    simp [residue_elementary_transform, residue_action_of_fin_perm, indexed_coordinate_functional, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (projective_line_vector_1 ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [projective_line_vector_1]
  have pair_eq_code_of_equality : X.H (projective_functional ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show projective_functional ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • indexed_coordinate_functional p 1 by simp [projective_functional]]
    exact X.h_smul _ _ (neg_ne_zero.mpr one_ne_zero)
  have poly_prime_of_valuation_test : X.F (projective_line_vector_1 (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have group_action_of_lie_data : X.H (projective_functional (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [change_box_modulus, action_smul, shadow_map_add_pair, v0, pair_eq_code_of_equality, action_vector_apply, action_covector_apply, s0, t1, binary_sum_comm]
  · rw [change_box_modulus, action_smul, shadow_map_add_pair, poly_prime_of_valuation_test, group_action_of_lie_data, action_vector_apply, action_covector_apply, s1, t0]

theorem elementary_transform_equivariance (X : EquivariantVectorCovectorFamily a) (n : ℕ) :
    Tendsto (inductive_mean fun l => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) (X.change_box_modulus (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (inductive_mean fun l => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) (X.change_box_modulus OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have eva_108 : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [change_box_infty_eq_half_sum]
  have b := partial_sum_sq_eq_sq_mul_count X ι
  exact ⟨tendsto_inductive_mean_smul X.adj_100 (fun i => X.adj_100.exists_bounded_integral_realization ((theta_transformation_refl X).weighted_matrix_of_theta_law (coordinate_functional_condition 0)
    (coordinate_functional_basis_ne_zero_1 0)
      (coordinate_functional_condition _) (.inl (coordinate_functional_pairing (eva_108 i)).eq₁))) (fun k => (b k).2) _,
    tendsto_inductive_mean_smul X.adj_100.symm (fun i => X.adj_100.symm.exists_bounded_integral_realization ((theta_transformation_refl X).weighted_condition_of_kernel_or_span (coordinate_functional_condition
      0)
      (coordinate_functional_basis_ne_zero_1 0) (exponent_ne_zero_1 _) (.inl (coordinate_functional_pairing (eva_108 i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
