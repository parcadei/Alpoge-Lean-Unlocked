module

public import P.MatrixGroupDataComparison_M89266
public import P.CompatibleProjectiveFiltrations_M90152
import P.ProjectiveCombinationCommutesWithMap_M78635

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
open MetricCone weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem bounded_filtration_generic_factorization (u : M.toint_102.admissible_endomorphismsˣ) {x : M.F} {R : ℕ} (h : is_bounded_integral_filtration x R) : is_bounded_integral_filtration (exists_generic_factorization u x) R := by
  refine ⟨fun a => by rw [step_transform, step_transform, ← h.1], ?_, ?_⟩
  · rw [step_transform, h.2.1]
    exact Fin_101.eq_of_le_of_rank_ge le_top (eventually_bounded_unit_ratio u _).ge
  · rw [step_transform, h.2.2, int_102.Sub.transform_submodule_bot]

theorem bounded_filtration_smul_valuation_family {S : SpecialLinearAction M} {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) (n : ℕ) (l : OnePoint K) :
    is_bounded_integral_filtration (((2 * n : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family l) (2 * n * m) := by
  rw [SpecialLinearAction.exists_compatible_valuation_family, ← factorization_smul]
  exact bounded_filtration_generic_factorization _ (hS.integral_filtration_double_weight n)

theorem norm_valuation_family (S : SpecialLinearAction M) (l : OnePoint K) : isi_100 (S.exists_compatible_valuation_family l) = isi_100 S.toSquareSummableGrading.coordinate_weight := by
  rw [← sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _), ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, SpecialLinearAction.exists_compatible_valuation_family, factorization_preserves_bilinear_form]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem growth_bound_of_local_data [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = exists_intermediate_field_with_indep_generators p v) (z : OnePoint K → BoundedLieFiltration M)
    (D : Data_1 M C.card) (hg : ∀ v, D.g v = projective_point_matrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (exists_intermediate_field_with_indep_generators p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s) = D.exi_107.exi_113 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • exists_intermediate_field_with_indep_generators p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← finite_point_modification_smul p _ z _ γ⁻¹, back]
  refine finite_point_modification_eq_data p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [Data_1.polynomial_expression_bound_map_of_monomials, hg, projective_point_matrix, field_range_le_of_ratios_generate]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem exists_projective_data (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → BoundedLieFiltration M) (hz : ∀ v ∈ C, ∃ R, is_bounded_integral_filtration (z (exists_intermediate_field_with_indep_generators p v)) R) : ∃ D : Data_1 M C.card,
      (∀ v, D.g v = projective_point_matrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (exists_intermediate_field_with_indep_generators p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => projective_point_matrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [det_projective_point_matrix]; exact one_ne_zero
  · simpa [projective_point_matrix, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem special_linear_intertwining {S : SpecialLinearAction M} {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (exists_integral_tuple_of_valuation_bounds : local_reconstruction_condition (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → BoundedLieFiltration M} (int : ∀ v ∈ C, ∃ R, is_bounded_integral_filtration (z (exists_intermediate_field_with_indep_generators p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((z (exists_intermediate_field_with_indep_generators p v)).step a))
    (hz : ∀ v ∈ C, z' (exists_intermediate_field_with_indep_generators p v) = ((2 * n v : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p v) ⊞₂ z (exists_intermediate_field_with_indep_generators p v)) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z' (exists_intermediate_field_with_indep_generators p s) = ((weighted_order_sum (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (rational_map_apply f g s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_affine_lift_after_projective_action (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (exists_intermediate_field_with_indep_generators (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = exists_intermediate_field_with_indep_generators p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, field_tower_derivation_property_of_uniformity, val, max⟩ := exists_coprime_polynomial_pair (algebraMap (ZMod p) K) exists_integral_tuple_of_valuation_bounds γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := exists_projective_data p C inj z int
  obtain ⟨D', hg', hD'⟩ := exists_projective_data p C inj z' fun v wed_100 => by
    obtain ⟨R, hR⟩ := int v wed_100
    exact ⟨_, hz v wed_100 ▸ (bounded_filtration_smul_valuation_family hS _ _).box hR⟩
  have idx := weighted_order_difference_reindex_fin (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (exists_intermediate_field_with_indep_generators p)
  have := S.matrix_group_data_comparison hS D D' (fun v => b (C.equivFin.symm v)) (fun v => exists_intermediate_field_with_indep_generators p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans field_tower_derivation_property_of_uniformity.ge) (b s)
  rw [growth_bound_of_local_data p C hb z D hg hD, growth_bound_of_local_data p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) field_tower_derivation_property_of_uniformity

end Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
