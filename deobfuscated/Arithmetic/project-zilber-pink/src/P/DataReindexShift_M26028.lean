module
public import P.LocalizedIndicatorWeightSubEq_M07097
import P.MapWeightedDerivativeSum_M18764
import P.ProjectionRangeLeScaledStep_M53909
import P.InfStepLeSumStep_M77897
import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}

theorem measure_data_reindex {k' : ℕ} (D : Data_1 M k) (D' : Data_1 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).represents_ultralimit_scalar_action (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.exi_107.step (a + (∑ v, q v : ℤ)) = D.exi_107.step a := by
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, is_bounded_integral_filtration (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, is_bounded_integral_filtration (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).represents_ultralimit_scalar_action (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  have h_loc_4634 : ((PolynomialMatrix_10.replace_filtration_bounds D' R₂ h₂).arithmetic_compatibility_of_three_comparisons : ℤ) = (PolynomialMatrix_10.replace_filtration_bounds D R₁ h₁).arithmetic_compatibility_of_three_comparisons + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← PolynomialMatrix_10.replace_filtration_step_eq D' R₂ h₂, ← PolynomialMatrix_10.replace_filtration_step_eq D R₁ h₁]
  exact PolynomialMatrix_10.step_add_period (PolynomialMatrix_10.model_bound_of_reindex (D := PolynomialMatrix_10.replace_filtration_bounds D R₁ h₁)
    (D' := PolynomialMatrix_10.replace_filtration_bounds D' R₂ h₂) hg hz h0 hR hoff) h_loc_4634 a

theorem data_reindex_shift {k' : ℕ} (D : Data_1 M k) (D' : Data_1 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).represents_ultralimit_scalar_action (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.exi_107.exi_113 (c • p) = (D.exi_107.exi_113 p).represents_ultralimit_scalar_action (∑ v, q v : ℤ) := by
  refine Mri_100.ext (funext fun b => ?_)
  change (D'.exi_107.step b).exi_113 (c • p) = (D.exi_107.step (b - (∑ v, q v : ℤ))).exi_113 p
  rw [SaturatedSiegelFamilyData.polynomial_criterion_smul _ _ hc, ← measure_data_reindex D D' e q hg hz h0, sub_add_cancel]

theorem aggregate_step_mono (D D' : Data_1 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.exi_107.step a ≤ D'.exi_107.step a :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by
    simpa only [int_102.Sub.transform_submodule_one] using PolynomialMatrix_10.map_step_le_step (f := 1) hg.symm
      (fun v b => by simpa only [int_102.Sub.transform_submodule_one] using hz v b) a e

theorem aggregate_step_transform (D D' : Data_1 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.exi_107.step a = (D.exi_107.step a).exists_polynomial_mobius_transform γ := by
  have h : ∀ v, is_bounded_integral_filtration (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← PolynomialMatrix_10.replace_filtration_step_eq D' D.R h a]
  exact PolynomialMatrix_10.model_at_level_transform (D := D) (D' := PolynomialMatrix_10.replace_filtration_bounds D' D.R h) γ hg hz rfl (D.exists_common_coordinate_indexing a)

theorem matrix_action_on_pair (D D' : Data_1 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.exi_107.exi_113 p = D.exi_107.exi_113 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine Mri_100.ext (funext fun a => ?_)
  change (D'.exi_107.step a).exi_113 p = (D.exi_107.step a).exi_113 _
  rw [aggregate_step_transform D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, SaturatedSiegelFamilyData.finite_fiber_matrix_action]
  rfl

theorem measure_hom_comparison_1 {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (D : Data_1 M k) (D' : Data_1 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = Fin_101.map_mem_cone_of_maps_generators φ hφ (D.z v)) (a : ℝ) :
    D'.exi_107.step a = (D.exi_107.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := PolynomialMatrix_10.exists_common_filtration_bound D D'
  rw [← PolynomialMatrix_10.replace_filtration_step_eq D' R hR' a, ← PolynomialMatrix_10.replace_filtration_step_eq D R hR a]
  exact SaturatedSiegelFamilyData.ext (funext fun e => PolynomialMatrix_10.product_bound_of_measure_preserving (D := PolynomialMatrix_10.replace_filtration_bounds D R hR)
    (D' := PolynomialMatrix_10.replace_filtration_bounds D' R hR') (exists_bounded_ratio_on_subspace φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((PolynomialMatrix_10.replace_filtration_bounds D R hR).exists_common_coordinate_indexing a) e)

theorem finite_rank_multiplier_criterion {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (D : Data_1 M k) (D' : Data_1 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = Fin_101.map_mem_cone_of_maps_generators φ hφ (D.z v)) (p : K × K) :
    D'.exi_107.exi_113 p = Fin_101.map_mem_cone_of_maps_generators φ hφ (D.exi_107.exi_113 p) := by
  refine Mri_100.ext (funext fun a => ?_)
  change (D'.exi_107.step a).exi_113 p = φ.app Unit ((D.exi_107.step a).exi_113 p)
  rw [measure_hom_comparison_1 φ hφ D D' hg hz a, SaturatedSiegelFamilyData.hom_apply_fiber _ φ hφ]

theorem integral_weight_le {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (D : Data_1 M k) (D' : Data_1 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.adjoint_sub_eq_smul_imaginary_unit (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    isi_100 (D.exi_107.exi_113 p) ≤ isi_100 (D'.exi_107.exi_113 p') := by
  obtain ⟨R, hR, hR'⟩ := PolynomialMatrix_10.exists_common_filtration_bound D D'
  set E := PolynomialMatrix_10.replace_filtration_bounds D R hR
  set E' := PolynomialMatrix_10.replace_filtration_bounds D' R hR'
  have hE := E.sum_bound_of_nonzero_pair hp
  have hle_121 := E'.sum_bound_of_nonzero_pair hp'
  rw [PolynomialMatrix_10.form_specialization_eq] at hE hle_121
  have hm : ∑ v, (E'.z v).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average :=
    Finset.sum_congr rfl fun v _ => (congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (hz v)).trans (d.projection_coloring_unit_invariant _)
  rw [show E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons from rfl, hm, d.paired_integrals_eq_diagonal] at hle_121
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) fun e _ =>
    (d.rank_transport_eq _ _).symm.trans_le (Fin_101.ratio_multiplier_mono (degree_filtration_map_le d E E' hg rfl hz (e + 1)))
  nlinarith [matrix_norm_nonneg (D.exi_107.exi_113 p), matrix_norm_nonneg (D'.exi_107.exi_113 p')]

theorem exists_invariant_product_filtration (D : Data_1 M k) (f : M.toint_102.admissible_endomorphisms) (hf : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D.z v).step a) :
    (∀ e, (D.map_111 e).transform_submodule f ≤ D.map_111 e) ∧ (∀ e e', (D.map_product_le_add_degree_1 e e').transform_submodule f ≤ D.map_product_le_add_degree_1 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.exi_107.exi_113 p).step a).transform_submodule f ≤ (D.exi_107.exi_113 p).step a := by
  have h₂ : ∀ e e', (D.map_product_le_add_degree_1 e e').transform_submodule f ≤ D.map_product_le_add_degree_1 e e' := fun e e' => PolynomialMatrix_10.transform_add_degree_le rfl rfl hf e e'
  refine ⟨fun e => PolynomialMatrix_10.transform_product_filtration_le rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [Data_1.binary_monomial_pushforward]
  exact PolynomialMatrix_10.transform_exceptional_fiber_le (𝔟 := D.model_at_level (D.exists_common_coordinate_indexing a)) (h_loc_9128 := D.model_at_level (D.exists_common_coordinate_indexing a)) (h₂ _) p

theorem weighted_pair_property (n n' : M.F) (hn : Mri_100.compatible_ring_filtrations n n') (D : Data_1 M k) (hk : ∀ v, Mri_100.weighted_witt_matrix_condition n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : Mri_100.weighted_witt_matrix_condition n n' (D.exi_107.exi_113 p) := fun a => by
  have hw := (D.generated_polynomial_filtrations (𝒰 := {S | Mri_100.filtration_pair_compatible_1 n n' S}) (fun v b => .gen (hk v b)) (D.exists_common_coordinate_indexing a) (D.exists_common_coordinate_indexing a)).1
  have h := Fin_101.compatible_of_generated_sublattice hn (fun U hU => hU) (hw.map (binary_monomial_row p _))
  rwa [Fin_101.submodule_filtration_unit, Fin_101.submodule_filtration_unit, ← D.fiber_eq_map_binary_monomial_1 _ hp, ← Data_1.binary_monomial_pushforward] at h

theorem finite_fiber_data_eq (c : CoreHypotheses M) (D D' : Data_1 M k) (hg : D'.g = D.g)
    (hk : ∀ v, Mri_100.weighted_witt_matrix_condition c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.exi_107.exi_113 p = D.exi_107.exi_113 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, ske_100, total, prime_degree_bounds_map_cast_int_matrix, steps, -, the_104⟩ := c.exists_orthogonal_filtration_projections
  refine (Mri_100.sum_eq_of_projection_add (fun α β => PolynomialMatrix_10.step_transform_comparison (n := ∑ v, a v) ske_100 total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let auxiliary_matrix_minor : Data_1 M k := ⟨D.g, D.det, D.exists_uniform_weight_relation, fun v => (D.z v).represents_ultralimit_scalar_action (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).represents_ultralimit_scalar_action _⟩
    have hs := measure_data_reindex D auxiliary_matrix_minor (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.exi_107.step α).exi_113 p).transform_submodule (π m) ≤ (D'.exi_107.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).exi_113 p
    rw [hb, ← hs]
    exact PolynomialMatrix_10.transform_exceptional_fiber_le (fun e => PolynomialMatrix_10.map_step_le_step (D := auxiliary_matrix_minor) hg (fun v b => by
      rw [hz v]; exact PolynomialMatrix_10.scaled_step_le_convolution prime_degree_bounds_map_cast_int_matrix (fun b m => (the_104 _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [Data_1.projection_weight_eq_sum_1 _ hp, Data_1.projection_weight_eq_sum_1 _ hp]
    simp only [hz, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end weighted_atlas_transform
end Ari_102
