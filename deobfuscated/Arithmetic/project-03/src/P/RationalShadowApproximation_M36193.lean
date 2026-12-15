module

public import P.MapSubSumZsmul_M48901

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
open MetricCone Had_100

section State
variable {K : Type} [Field K] {M N P : Fin_101.{0} K}
def identity_measure_preserving_map (M : Fin_101.{0} K) : Fin_101.MeasurePreservingSubmoduleMap M M where
  transfer_invariant_valuation_predicate _ _ := OrderHom.id
  rank_transport_eq _ _ _ := rfl
  top_valuation_decomposition _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  transfer_sum_index _ _ := rfl
def measure_preserving_transfer (d : Fin_101.MeasurePreservingSubmoduleMap M N) (d' : Fin_101.MeasurePreservingSubmoduleMap N P) : Fin_101.MeasurePreservingSubmoduleMap M P where
  transfer_invariant_valuation_predicate ι _ := (d'.transfer_invariant_valuation_predicate ι).comp (d.transfer_invariant_valuation_predicate ι)
  rank_transport_eq ι _ A := (d'.rank_transport_eq ι _).trans (d.rank_transport_eq ι A)
  top_valuation_decomposition ι _ := by simp [d.top_valuation_decomposition, d'.top_valuation_decomposition]
  map_le t A := (d'.map_le t _).trans ((d'.transfer_invariant_valuation_predicate _).mono (d.map_le t A))
  le_comap t B := ((d'.transfer_invariant_valuation_predicate _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  transfer_sum_index A B := by simp [d.transfer_sum_index, d'.transfer_sum_index]
theorem composite_action_apply (d : Fin_101.MeasurePreservingSubmoduleMap M N) (d' : Fin_101.MeasurePreservingSubmoduleMap N P) (x) :
    (measure_preserving_transfer d d').adjoint_sub_eq_smul_imaginary_unit x = d'.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit x) := rfl

structure RationalShadowApproximation (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : Fin_101.{0} K
  d : Fin_101.MeasurePreservingSubmoduleMap M N
  adj_100 : ∀ g ∈ 𝒢, Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit g.1) (d.adjoint_sub_eq_smul_imaginary_unit g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def RationalShadowApproximation.init (h : ∀ g ∈ 𝒢, Mri_100.compatible_ring_filtrations g.1 g.2) : RationalShadowApproximation 𝒢 := ⟨M, identity_measure_preserving_map M, h⟩
theorem RationalShadowApproximation.initial_action_eq_self (h : ∀ g ∈ 𝒢, Mri_100.compatible_ring_filtrations g.1 g.2) (x) : (RationalShadowApproximation.init h).d.adjoint_sub_eq_smul_imaginary_unit x = x := rfl

theorem RationalShadowApproximation.shadow_map_add_pair (σ : RationalShadowApproximation 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : Mri_100.weighted_witt_matrix_condition n n' x) :
    σ.d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ n) = σ.d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ σ.d.adjoint_sub_eq_smul_imaginary_unit n ∧ σ.d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ n') = σ.d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ σ.d.adjoint_sub_eq_smul_imaginary_unit n' :=
  have h₁ := transport_weighted_condition_and_pairings σ.d (σ.adj_100 _ h) hx
  ⟨map_sum_of_pairing_le σ.d h₁.2.1.le, map_sum_of_pairing_le σ.d h₁.2.2.le⟩

theorem RationalShadowApproximation.adjoint_bilinear_orthogonality (σ : RationalShadowApproximation 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, Mri_100.weighted_witt_matrix_condition g.1 g.2 V) :
    ∃ τ : RationalShadowApproximation 𝒢, (∀ x y, matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit x) (σ.d.adjoint_sub_eq_smul_imaginary_unit y) ≤ matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit x) (τ.d.adjoint_sub_eq_smul_imaginary_unit y)) ∧
      (∀ z, matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit z) (σ.d.adjoint_sub_eq_smul_imaginary_unit V)) ∧
      ∀ z x, matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ τ.d.adjoint_sub_eq_smul_imaginary_unit V) =
        matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit x) + matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit V) := by
  obtain ⟨N, c, V', hc⟩ := Fin_101.exists_compatible_measure_subspaces σ.N (σ.d.adjoint_sub_eq_smul_imaginary_unit V)
  have adj_100 : ∀ g ∈ 𝒢, Mri_100.compatible_ring_filtrations ((measure_preserving_transfer σ.d c).adjoint_sub_eq_smul_imaginary_unit g.1) ((measure_preserving_transfer σ.d c).adjoint_sub_eq_smul_imaginary_unit g.2) := fun g hg => by
    rw [composite_action_apply, composite_action_apply]
    exact (weighted_matrix_of_compatible_pair hc (σ.adj_100 g hg) (transport_weighted_condition_and_pairings σ.d (σ.adj_100 g hg) (hV g hg)).1).1
  refine ⟨⟨N, measure_preserving_transfer σ.d c, adj_100⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [composite_action_apply]
  · exact bilinear_form_le_map c _ _
  · exact hc.independent_sum_matrix_estimate _
  · exact HomogeneousEliminationData.pairing_box_add_of_opposite hc.adj_100 ((hc.adj_100.filtration_split_iff _).1 (hc.the_104 (σ.d.adjoint_sub_eq_smul_imaginary_unit x)))
      ((hc.adj_100.filtration_split_iff _).1 (hc.the_104 (σ.d.adjoint_sub_eq_smul_imaginary_unit z)))

theorem weighted_matrix_condition_add_2 {L : Type*} [CompleteValuedLattice L] {n n' x y : Mri_100 L} (h : Mri_100.compatible_ring_filtrations n n') (hx : Mri_100.weighted_witt_matrix_condition n n' x)
    (hy : Mri_100.weighted_witt_matrix_condition n n' y) : Mri_100.weighted_witt_matrix_condition n n' (x ⊞₂ y) :=
  (h.filtration_split_iff _).2 (HomogeneousEliminationData.box h ((h.filtration_split_iff _).1 hx) ((h.filtration_split_iff _).1 hy))
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def exists_coprime_singular_locus_bound : OnePoint (ZMod p) → finite_coordinate_space p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def projective_coordinate_functional : OnePoint (ZMod p) → CommonFormallyEtaleHypersurfaceChart p
  | OnePoint.infty => indexed_coordinate_functional p 1
  | (_ : ZMod p) => indexed_coordinate_functional p 0
theorem projective_functional_normalized (s : OnePoint (ZMod p)) : projective_functional s (exists_coprime_singular_locus_bound s) = 1 := by
  induction s using OnePoint.rec <;> simp [projective_functional, exists_coprime_singular_locus_bound]
theorem projective_functional_ne_zero (s : OnePoint (ZMod p)) : projective_functional s (exists_coprime_singular_locus_bound s) ≠ 0 := by
  rw [projective_functional_normalized]; exact one_ne_zero
theorem projective_residue_ne_zero (s : OnePoint (ZMod p)) : exists_coprime_singular_locus_bound s ≠ 0 := fun h => projective_functional_ne_zero s (by rw [h, map_zero])
theorem projective_functional_self (s : OnePoint (ZMod p)) : projective_functional s (projective_line_vector_1 s) = 0 := projective_pairing_eq_zero_iff.2 rfl
theorem projective_line_vector_zero : projective_line_vector_1 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projective_line_vector_1]

theorem exists_chart_action_projective_functional (s : OnePoint (ZMod p)) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s ∧ g.1 (e p 1) = exists_coprime_singular_locus_bound s ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = projective_functional s := by
  have hf : etale_chart_condition p (projective_coordinate_functional s) := by induction s using OnePoint.rec <;> exact coordinate_functional_condition _
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![projective_line_vector_1 s, exists_coprime_singular_locus_bound s] ![projective_coordinate_functional s, projective_functional s]
    (fun i => by fin_cases i; exacts [hf, projective_point_condition_2 s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [projective_coordinate_functional, projective_functional, projective_line_vector_1, exists_coprime_singular_locus_bound])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def residue_line (s : OnePoint (ZMod p)) : residue_linear_subgroup p := (exists_chart_action_projective_functional s).choose
theorem projective_lift_initial_coordinate (s : OnePoint (ZMod p)) : (residue_line s).1 (e p 0) = projective_line_vector_1 s := (exists_chart_action_projective_functional s).choose_spec.1
theorem chart_basis_image (s : OnePoint (ZMod p)) : (residue_line s).1 (e p 1) = exists_coprime_singular_locus_bound s := (exists_chart_action_projective_functional s).choose_spec.2.1
theorem chart_coordinate_eq (s : OnePoint (ZMod p)) : chart_action_reindex (residue_line s) (indexed_coordinate_functional p 1) = projective_functional s :=
  (exists_chart_action_projective_functional s).choose_spec.2.2

theorem linearized_chart_image_eq_map (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {projective_line_vector_1 s, exists_coprime_singular_locus_bound s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem linear_independent_standard_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (indexed_coordinate_functional p 0) h, by simpa using congrArg (indexed_coordinate_functional p 1) h⟩

variable {K : Type} [Field K] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
theorem analytic_transform_apply (X : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) : X.V = X.F (projective_line_vector_1 s) ⊞₂ X.F (exists_coprime_singular_locus_bound s) :=
  X.pair_sum_eq_of_span_eq linear_independent_standard_pair (linearized_chart_image_eq_map s)
theorem value_eq_of_equivalent {X Y : EquivariantVectorCovectorFamily a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (exponent_ne_zero_1 0), h.F (exponent_ne_zero_1 1)]
theorem smul_vector (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : (t • X).V = t • X.V := (smul_metric_cone_box t _ _).symm
theorem value_add_of_scalar_retraction {X Y Z : EquivariantVectorCovectorFamily a} (h : ScalarRetractionFamily X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have adj_100 : ∀ i, Mri_100.compatible_ring_filtrations (Y.f i) (Y.h i) := fun i => Y.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
  have par : ∀ {W : EquivariantVectorCovectorFamily a}, theta_transformation_law W Y → ∀ i j, HomogeneousEliminationData (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((adj_100 i).filtration_split_iff _).1 (hW.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have h_loc_2253 : ∀ i, HomogeneousEliminationData (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => HomogeneousEliminationData.box (adj_100 i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (exponent_ne_zero_1 0), h.F (exponent_ne_zero_1 1),
    ← HomogeneousEliminationData.indep_pair_reassoc (adj_100 1) (HomogeneousEliminationData.box (adj_100 1) (par h.1 1 0) (par Y.theta_transformation_refl 1 0)) (par h.1 1 1),
    ← HomogeneousEliminationData.indep_pair_reassoc (adj_100 1) (h_loc_2253 1) (par Y.theta_transformation_refl 1 0), binary_sum_comm (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← HomogeneousEliminationData.indep_pair_reassoc (adj_100 0) (par h.1 0 1) (par h.1 0 0), binary_sum_comm (X.f 1)]
theorem dist_transform_le {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, X.residue_model_values_eq (exponent_ne_zero_1 1), Y.residue_model_values_eq (exponent_ne_zero_1 1),
      h.bilinear_form_eq_integral_mul (exponent_ne_zero_1 1)]
  rw [V, V]
  linarith [dist_translate_scaled_sum (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem norm_sq_eq_add_of_orthogonal (X : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) : isi_100 (X.change_box_modulus s) ^ 2 = isi_100 (X.f 0) ^ 2 / 2 := by
  rw [← pairing_self_eq_norm_sq, X.theta_transformation_refl.pairing_modulus_eq_ite, ite_eq_left rfl, has_line_deriv_at_pairing, pairing_self_eq_norm_sq]
end Frames

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
