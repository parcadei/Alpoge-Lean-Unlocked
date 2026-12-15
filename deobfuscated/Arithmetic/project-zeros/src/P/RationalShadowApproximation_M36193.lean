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
    σ.d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ n) = σ.d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ σ.d.adjoint_sub_eq_smul_imaginary_unit n ∧ σ.d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ n') = σ.d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ σ.d.adjoint_sub_eq_smul_imaginary_unit n' := by
  have o : Mri_100.compatible_ring_filtrations (σ.d.adjoint_sub_eq_smul_imaginary_unit n) (σ.d.adjoint_sub_eq_smul_imaginary_unit n') := σ.adj_100 (n, n') h
  have := ((compatible_of_image σ.d o).filtration_split_iff x).1 hx
  have := o.bilinear_le_adjoint_transform (σ.d.adjoint_sub_eq_smul_imaginary_unit x)
  constructor <;> apply σ.d.shadow_map_add_pair <;> linarith [σ.d.bilinear_le_adjoint_transform x n, σ.d.bilinear_le_adjoint_transform x n']
theorem RationalShadowApproximation.adjoint_bilinear_orthogonality (σ : RationalShadowApproximation 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, Mri_100.weighted_witt_matrix_condition g.1 g.2 V) :
    ∃ τ : RationalShadowApproximation 𝒢, (∀ x y, matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit x) (σ.d.adjoint_sub_eq_smul_imaginary_unit y) ≤ matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit x) (τ.d.adjoint_sub_eq_smul_imaginary_unit y)) ∧
      (∀ z, matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit z) (σ.d.adjoint_sub_eq_smul_imaginary_unit V)) ∧
      ∀ z x, matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ τ.d.adjoint_sub_eq_smul_imaginary_unit V) =
        matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit x) + matrix_family_bilinear_form (τ.d.adjoint_sub_eq_smul_imaginary_unit z) (τ.d.adjoint_sub_eq_smul_imaginary_unit V) := by
  obtain ⟨N', d', V', -, hg, -, -, h_loc_8599, -⟩ :=
    Fin_101.exists_equivariant_subspace_map σ.N (σ.d.adjoint_sub_eq_smul_imaginary_unit V) (Fin_101.AdmissibleSubobjectAction.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', measure_preserving_transfer σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [composite_action_apply]
  · have o := σ.adj_100 g hg'
    refine h_loc_8599 _ _ o ((o.filtration_split_iff _).2 (le_antisymm (o.bilinear_le_adjoint_transform _) ?_))
    linarith [σ.d.bilinear_le_adjoint_transform V g.1, σ.d.bilinear_le_adjoint_transform V g.2, ((compatible_of_image σ.d o).filtration_split_iff V).1 (hV g hg')]
  exacts [d'.bilinear_le_adjoint_transform _ _, hg.independent_sum_matrix_estimate _, hg.adj_100.pairing_box_add_of_opposite (hg.the_104 _) (hg.the_104 _)]
theorem weighted_matrix_condition_add_2 {L : Type*} [CompleteValuedLattice L] {n n' x y : Mri_100 L} (h : Mri_100.compatible_ring_filtrations n n')
    (hx : Mri_100.weighted_witt_matrix_condition n n' x) (hy : Mri_100.weighted_witt_matrix_condition n n' y) : Mri_100.weighted_witt_matrix_condition n n' (x ⊞₂ y) := h.weighted_matrix_condition_add_2 hx hy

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
  simp [projective_functional_normalized]
theorem projective_residue_ne_zero (s : OnePoint (ZMod p)) : exists_coprime_singular_locus_bound s ≠ 0 := fun h =>
  projective_functional_ne_zero s (by rw [h, map_zero])
theorem projective_functional_self (s : OnePoint (ZMod p)) : projective_functional s (projective_line_vector_1 s) = 0 := projective_pairing_eq_zero_iff.2 rfl
theorem projective_line_vector_zero : projective_line_vector_1 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projective_line_vector_1]
theorem exists_chart_action_projective_functional (s : OnePoint (ZMod p)) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s ∧ g.1 (e p 1) = exists_coprime_singular_locus_bound s ∧
      chart_action_reindex g (indexed_coordinate_functional p 1) = projective_functional s := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![projective_line_vector_1 s, exists_coprime_singular_locus_bound s] ![projective_coordinate_functional s, projective_functional s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, projective_coordinate_functional, coordinate_functional_condition, projective_point_condition_2])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, projective_coordinate_functional, projective_line_vector_1, exists_coprime_singular_locus_bound, projective_functional])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def residue_line (s : OnePoint (ZMod p)) : residue_linear_subgroup p := (exists_chart_action_projective_functional s).choose
theorem projective_lift_initial_coordinate (s : OnePoint (ZMod p)) : (residue_line s).1 (e p 0) = projective_line_vector_1 s :=
  (exists_chart_action_projective_functional s).choose_spec.1
theorem chart_basis_image (s : OnePoint (ZMod p)) : (residue_line s).1 (e p 1) = exists_coprime_singular_locus_bound s :=
  (exists_chart_action_projective_functional s).choose_spec.2.1
theorem chart_coordinate_eq (s : OnePoint (ZMod p)) : chart_action_reindex (residue_line s) (indexed_coordinate_functional p 1) = projective_functional s :=
  (exists_chart_action_projective_functional s).choose_spec.2.2
theorem linearized_chart_image_eq_map (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {projective_line_vector_1 s, exists_coprime_singular_locus_bound s} := by
  induction s using OnePoint.rec with
  | infty => simp only [projective_line_vector_1, exists_coprime_singular_locus_bound]; rw [Set.pair_comm]
  | coe s =>
    simp only [projective_line_vector_1, exists_coprime_singular_locus_bound]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem linear_independent_standard_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (indexed_coordinate_functional p 0) h, by simpa using congrArg (indexed_coordinate_functional p 1) h⟩

variable {K : Type} [Field K] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
theorem analytic_transform_apply (X : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) : X.V = X.F (projective_line_vector_1 s) ⊞₂ X.F (exists_coprime_singular_locus_bound s) :=
  X.pair_sum_eq_of_span_eq linear_independent_standard_pair (linearized_chart_image_eq_map s)
theorem value_eq_of_equivalent {X Y : EquivariantVectorCovectorFamily a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (exponent_ne_zero_1 1))
theorem smul_vector (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : (t • X).V = t • X.V := (smul_metric_cone_box t _ _).symm
theorem value_add_of_scalar_retraction {X Y Z : EquivariantVectorCovectorFamily a} (h : ScalarRetractionFamily X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : EquivariantVectorCovectorFamily a) (i : ℕ) : Mri_100.compatible_ring_filtrations (U.f i) (U.h i) := U.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
  have k {U W : EquivariantVectorCovectorFamily a} (hc : theta_transformation_law U W) (i j : ℕ) : W.local_height_condition_on_valuation_subring j (U.f i) :=
    hc.weighted_condition_of_kernel_or_span (coordinate_functional_condition j) (by simp) (exponent_ne_zero_1 i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (exponent_ne_zero_1 0), h.F (exponent_ne_zero_1 1),
    ← (o Y 1).independent_sum_assoc ((o Y 1).weighted_matrix_condition_add_2 (k h.1 0 1) (k Y.theta_transformation_refl 0 1)) (k h.1 1 1),
    (o X 1).independent_sum_assoc (k X.theta_transformation_refl 0 1) (k h.1.symm 0 1), binary_sum_comm (Y.f 0) (X.f 1),
    ← (o Y 0).independent_sum_assoc (k h.1 0 0) (k h.1 1 0),
    (o Y 1).independent_sum_assoc ((o Y 1).weighted_matrix_condition_add_2 (k h.1 0 1) (k h.1 1 1)) (k Y.theta_transformation_refl 0 1)]
theorem dist_transform_le {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, X.residue_model_values_eq (exponent_ne_zero_1 1), Y.residue_model_values_eq (exponent_ne_zero_1 1), h.bilinear_form_eq_integral_mul (exponent_ne_zero_1 1)]
  exact (dist_translate_scaled_sum _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem norm_sq_eq_add_of_orthogonal (X : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) :
    isi_100 (X.change_box_modulus s) ^ 2 = isi_100 (X.f 0) ^ 2 / 2 := by
  rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, X.theta_transformation_refl.pairing_modulus_eq_ite s s]; simp [has_line_deriv_at_pairing]

end Frames

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
