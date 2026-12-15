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
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [step_transform, step_transform, hint a]
  · rw [step_transform, htop]
    exact Fin_101.eq_of_le_of_rank_ge le_top (eventually_bounded_unit_ratio u _).ge
  · rw [step_transform, hbot, int_102.Sub.transform_submodule_bot]

theorem bounded_filtration_smul_valuation_family {S : SpecialLinearAction M} {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) (n : ℕ) (l : OnePoint K) :
    is_bounded_integral_filtration (((2 * n : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family l) (2 * n * m) := by
  rw [SpecialLinearAction.exists_compatible_valuation_family, ← factorization_smul]
  exact bounded_filtration_generic_factorization _ (hS.integral_filtration_double_weight n)

theorem norm_valuation_family (S : SpecialLinearAction M) (l : OnePoint K) : isi_100 (S.exists_compatible_valuation_family l) = isi_100 S.toSquareSummableGrading.coordinate_weight := by
  have h := factorization_preserves_bilinear_form (S.ρ (projective_point_representative l)) S.toSquareSummableGrading.coordinate_weight S.toSquareSummableGrading.coordinate_weight
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem growth_bound_of_local_data [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = exists_intermediate_field_with_indep_generators p v) (z : OnePoint K → BoundedLieFiltration M)
    (D : Data_1 M C.card) (hg : ∀ v, D.g v = projective_point_matrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (exists_intermediate_field_with_indep_generators p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s) = D.exi_107.exi_113 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • exists_intermediate_field_with_indep_generators (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := finite_point_modification_smul (p := p) (N := (C.map (exists_intermediate_field_with_indep_generators p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, finite_point_modification_eq_data (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, wed_100, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, wed_100⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [Data_1.polynomial_expression_bound_map_of_monomials, hg, projective_point_matrix, field_range_le_of_ratios_generate]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem exists_projective_data (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → BoundedLieFiltration M) (hz : ∀ v ∈ C, ∃ R, is_bounded_integral_filtration (z (exists_intermediate_field_with_indep_generators p v)) R) : ∃ D : Data_1 M C.card,
      (∀ v, D.g v = projective_point_matrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (exists_intermediate_field_with_indep_generators p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => projective_point_matrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (exists_intermediate_field_with_indep_generators p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [projective_point_matrix, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [projective_point_matrix] using h.symm

theorem special_linear_intertwining {S : SpecialLinearAction M} {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (exists_integral_tuple_of_valuation_bounds : local_reconstruction_condition (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → BoundedLieFiltration M} (int : ∀ v ∈ C, ∃ R, is_bounded_integral_filtration (z (exists_intermediate_field_with_indep_generators p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((z (exists_intermediate_field_with_indep_generators p v)).step a))
    (hz : ∀ v ∈ C, z' (exists_intermediate_field_with_indep_generators p v) = ((2 * n v : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p v) ⊞₂ z (exists_intermediate_field_with_indep_generators p v)) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z' (exists_intermediate_field_with_indep_generators p s) = ((weighted_order_sum (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (rational_map_apply f g s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_affine_lift_after_projective_action (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = exists_intermediate_field_with_indep_generators p v := hb
  have h_inj_171 : Function.Injective b := fun v w h => (exists_intermediate_field_with_indep_generators p).injective (by rw [← hb', ← hb', h])
  have is_integral_of_jet_coordinates : ∀ v ∈ C, ∃ R, is_bounded_integral_filtration (z' (exists_intermediate_field_with_indep_generators p v)) R := fun v wed_100 => by
    obtain ⟨R, hR⟩ := int v wed_100
    rw [hz v wed_100]
    exact ⟨_, (bounded_filtration_smul_valuation_family hS (n v) _).box hR⟩
  obtain ⟨D, hg, h_loc_5154⟩ := exists_projective_data p C h_inj_171 z int
  obtain ⟨D', hg', h_loc_18643⟩ := exists_projective_data p C h_inj_171 z' is_integral_of_jet_coordinates
  obtain ⟨F, G, hFG, weight_difference_bound, com_102, h_loc_2824⟩ :=
    exists_coprime_polynomial_pair (algebraMap (ZMod p) K) exists_integral_tuple_of_valuation_bounds γ (fun v => (b v : OnePoint K)) hb
  have log_height_rat_cast_le_1 : ∀ v, exists_intermediate_field_with_indep_generators (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have exists_reindex_transcendence_basis := fun F' G' : K[X] => weighted_order_difference_reindex_fin (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := SpecialLinearAction.matrix_group_data_comparison S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [h_loc_5154]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [h_loc_18643, h_loc_5154, ← log_height_rat_cast_le_1]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [exists_reindex_transcendence_basis, exists_reindex_transcendence_basis, weight_difference_bound]; exact h_loc_2824 f' g' h) (b s)
  rw [growth_bound_of_local_data p C hb' z' D' hg' h_loc_18643 s, growth_bound_of_local_data p C hb' z D hg h_loc_5154 s, key, exists_reindex_transcendence_basis, weight_difference_bound, com_102, log_height_rat_cast_le_1]

end Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
