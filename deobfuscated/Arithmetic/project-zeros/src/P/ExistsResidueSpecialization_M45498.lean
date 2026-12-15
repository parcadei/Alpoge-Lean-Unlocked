module

public import P.NumberFieldCoordinateConditions_M09897
import P.MatrixActionSmul_M23618
import P.HomogeneousIdealVanishesSmul_M42680
import P.ExistsUniformTraceBound_M37829

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open EquivariantVectorCovectorFamily
def ScaleUltraproductExtension.exists_residue_specialization {G G' : Type} [Group G] [Group G'] {S T : ScaleStepHypotheses K G} (E : ScaleUltraproductExtension 𝒰 S T) (ρ : G' →* G) :
    ScaleUltraproductExtension 𝒰 (S.exists_residue_specialization ρ) (T.exists_residue_specialization ρ) :=
  { toExt := E.toExt.exists_residue_specialization ρ, U := E.U, U' := E.U', hom_app_eq_const := E.hom_app_eq_const, hom_app_eq_const_prime := E.hom_app_eq_const_prime, transfer_invariant_valuation_predicate := E.transfer_invariant_valuation_predicate
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem ultrafilter_bounded.prime_weight_bound_of_uniform_estimate {N : I → Fin_101.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    ultrafilter_bounded 𝒰 fun i => (x i).prime_weight_bound_of_uniform_estimate A :=
  ContinuousIntegration_3.ultrafilter_family_condition.scale_radius_of_rounded_steps (.of_forall fun i => Mri_100.bounded_filtration_truncate (x i) A)
theorem SubobjectUltraproduct.tendsto_scaled_values_of_submodule_limit {N : I → Fin_101.{0} K} {Ω} (U : SubobjectUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) {x}
    (hx : ultrafilter_bounded 𝒰 x) : Tendsto (fun i => isi_100 (x i)) 𝒰 (𝓝 (isi_100 (U.lim x))) := by
  have hsq := (U.tendsto_bilinear_form_1 h hx hx).sqrt
  simpa only [pairing_self_eq_norm_sq, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), isi_100] using hsq
namespace ScaleUltraproductExtension
variable {G : Type} [Group G] {S T : ScaleStepHypotheses K G} (E : ScaleUltraproductExtension 𝒰 S T) {x : I → S.src.M.F}
  (hx : ultrafilter_bounded 𝒰 x)
include hx
theorem tendsto_bilinear_form (y : S.src.M.F) :
    Tendsto (fun n => matrix_family_bilinear_form (x n) y) 𝒰 (𝓝 (matrix_family_bilinear_form (E.U.lim x) (E.i.adjoint_sub_eq_smul_imaginary_unit y))) := by
  rw [E.embedding_eq_constant_limit_1]
  exact E.U.tendsto_bilinear_form_1 (fun _ => S.src.one) hx (ultrafilter_bounded.const y)
theorem ultralimit_block_add (y : S.src.M.F) :
    ultrafilter_bounded 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.adjoint_sub_eq_smul_imaginary_unit y := by
  rw [E.embedding_eq_constant_limit_1]
  exact ⟨ultrafilter_bounded.box (fun _ => S.src.one) hx (ultrafilter_bounded.const y),
    E.U.ultralimit_pair_add (fun _ => S.src.one) hx (ultrafilter_bounded.const y)⟩
theorem tendsto_local_derivation_defect (y y' : S.src.M.F) :
    Tendsto (fun n => local_derivation_defect y y' (x n)) 𝒰 (𝓝 (local_derivation_defect (E.i.adjoint_sub_eq_smul_imaginary_unit y) (E.i.adjoint_sub_eq_smul_imaginary_unit y') (E.U.lim x))) :=
  ((E.tendsto_bilinear_form hx y).add (E.tendsto_bilinear_form hx y')).neg
theorem normalized_distance_tendsto_zero (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).prime_weight_bound_of_uniform_estimate A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).prime_weight_bound_of_uniform_estimate A))) := by
  rw [← E.U.projective_weight_bound_eq (fun _ => S.src.one) A hx]
  exact E.U.tendsto_dist_lift (fun _ => S.src.one) hx (ultrafilter_bounded.prime_weight_bound_of_uniform_estimate x A)
end ScaleUltraproductExtension
end Ultra
variable [IsAlgClosed K]
theorem tendsto_projective_weight_ultralimit {N : I → Fin_101.{0} K} {Ω} (U : SubobjectUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, ultrafilter_bounded 𝒰 (z s)) :
    Tendsto (fun i => projective_family_weight_2 fun s => z s i) 𝒰 (𝓝 (projective_family_weight_2 fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  have hy : ∀ v ∈ Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p), weighted_atlas_transform.ultrafilter_family_condition 𝒰 (z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) :=
    fun _ _ => hz _
  have ht := filter_family_point_modification p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := finite_modification_preserves_generators p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [projective_family_weight_2, projective_residue_value_3, e] using U.tendsto_scaled_values_of_submodule_limit h ht
variable {S T : ScaleStepHypotheses K (residue_linear_subgroup p)} (E : ScaleUltraproductExtension 𝒰 S T) {X : EquivariantVectorCovectorFamily S.src.a} {ε : I → ℝ}
open PrimeDensity_6
omit [IsAlgClosed K] in
private theorem EquivariantFiltrationFamily.theta_level_eq_initial {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {η : ℝ} (Φ : EquivariantFiltrationFamily X η)
    {j} (hj : j ≠ 0) : (Φ.H j).exists_computable_theta_level = Φ.H₀.exists_computable_theta_level := by
  obtain ⟨g, rfl⟩ := PrimeMeasureBounds_5.extend_algebraically_independent_coordinates hj
  rw [← Φ.dual_equivariant g _ (exponent_ne_zero_1 0)]
  exact Fin_101.map_preserves_theta_level _ _ _
omit [IsAlgClosed K] in
private theorem ultrafilter_bounded_of_nonzero_index (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFiltrationFamily X (ε n)) {j} (hj : j ≠ 0) :
    ultrafilter_bounded 𝒰 fun n => (Φ n).H j := by
  refine ultrafilter_bounded.ultrafilter_family_condition_congr (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => EquivariantFiltrationFamily.theta_level_eq_initial (Φ n) hj
  refine (ultrafilter_bounded.const (𝒰 := 𝒰) X.equivariant_pairing_2 (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem EquivariantFiltrationFamily.exists_ultralimit_filtration (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFiltrationFamily X (ε n)) :
    ∃ Φ' : EquivariantFiltrationFamily (X.coordinate_le_of_le E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.paired_integrals_eq_diagonal = 1 := fun _ => S.src.one
  have t₀ := ultrafilter_bounded_of_nonzero_index hε Φ (exponent_ne_zero_1 (p := p) 0)
  have hz := fun s =>
    E.ultralimit_block_add (ultrafilter_bounded_of_nonzero_index hε Φ (basis_add_smul_ne_zero s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    dual_equivariant g j hj := by
      rw [E.ultraproduct_action_eq_componentwise_map _ (ultrafilter_bounded_of_nonzero_index hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).dual_equivariant g j hj)
    h_smul c j hc := congrArg E.U.lim (funext fun n => (Φ n).h_smul c j hc)
    tail A := by
      rw [pairing_map_eq, dist_prime_weight_invariant, add_zero]
      exact le_of_tendsto_of_tendsto' (E.normalized_distance_tendsto_zero t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [pairing_map_eq, integrality_test_transfer]
      exact le_of_tendsto_of_tendsto' (((E.U.tendsto_scaled_values_of_submodule_limit one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_projective_generators one t₀).abs hε fun n => (Φ n).mean
    local_derivation_defect_le i hi := le_of_tendsto_of_tendsto' (E.tendsto_local_derivation_defect t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).local_derivation_defect_le i hi
    pairing_sum_error := by
      have := (((E.tendsto_bilinear_form t₀ (X.f 0)).add (E.tendsto_bilinear_form t₀ (X.f 1))).sub_const
        ((p + 1) * isi_100 (X.f 0) ^ 2)).abs
      rw [show (X.coordinate_le_of_le E.i).f 0 = E.i.adjoint_sub_eq_smul_imaginary_unit (X.f 0) from rfl, integrality_test_transfer]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).pairing_sum_error
    energy_gap_le_perturbed_norm_sq := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((tendsto_projective_weight_ultralimit E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).energy_gap_le_perturbed_norm_sq
      simp only [fun s => (hz s).2, homogeneous_ideal_vanishes_smul] at key
      rw [specialization_preserved_by_inclusion]
      simpa only [EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.h, map_equivariant_family_apply, reindex_height_apply, integrality_test_transfer] using key }, fun _ => rfl⟩
theorem EquivariantFiltrationFamily.exists_ultralimit_functional (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFiltrationFamily X (ε n)) :
    ∃ Φ' : EquivariantFiltrationFamily (X.coordinate_le_of_le E.i) 0,
      (ultrafilter_bounded 𝒰 (fun n => (Φ n).block_diagonal_adjoint) ∧ Φ'.block_diagonal_adjoint = E.U.lim fun n => (Φ n).block_diagonal_adjoint) ∧
      (ultrafilter_bounded 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).equivariant_expansion_condition G (ε n)) → Φ'.equivariant_expansion_condition (G.coordinate_le_of_le E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).AlgebraicCoordinateData (ε n) Z) → Φ'.AlgebraicCoordinateData 0 (E.i.adjoint_sub_eq_smul_imaginary_unit Z)) ∧
      ∀ Y, (∀ n, (Φ n).RelationTerm (ε n) Y) → Φ'.RelationTerm 0 (Y.coordinate_le_of_le E.i) := by
  obtain ⟨Φ', h_analytic_55⟩ := EquivariantFiltrationFamily.exists_ultralimit_filtration E hε Φ
  have t₀ := ultrafilter_bounded_of_nonzero_index hε Φ (exponent_ne_zero_1 (p := p) 0)
  have h_loc_107 : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := h_analytic_55 _
  have tb := E.U.ultrafilter_bounded_coordinate_limit (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).exists_coordinate_basis_extension)
    (fun k n => EquivariantFiltrationFamily.theta_level_eq_initial (Φ n) (exponent_ne_zero_1 k)) (by simp only [← h_analytic_55]; exact Φ'.exists_coordinate_basis_extension)
  have hb := E.ultralimit_block_add tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.ultralimit_block_add t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z int_109 hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← h_analytic_55] at tb
    simp only [EquivariantFiltrationFamily.block_diagonal_adjoint, EquivariantFiltrationFamily.b]
    rw [hb.2, tb.2, homogeneous_ideal_vanishes_smul]
    rfl
  · simp only [EquivariantFiltrationFamily.sig, hs.2, homogeneous_ideal_vanishes_smul, transport_covector_eq_adjoint, h_loc_107]
  · rw [h_loc_107]
    exact le_of_tendsto_of_tendsto' (E.tendsto_local_derivation_defect t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.local_height_condition_on_valuation_subring 0 Z := (map_weighted_matrix_condition E.i.hom (E.i.eta_100 Unit)).1 hk
    simp only [map_equivariant_family_apply, adjoint_preserves_pairing, integrality_test_transfer, h_loc_107]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.tendsto_bilinear_form t₀ Z) fun n => int_109 n hk'
  · have hk' : X.local_height_condition_on_valuation_subring 0 (Y.f 0) := (map_weighted_matrix_condition E.i.hom (E.i.eta_100 Unit)).1 hk
    simp only [specialization_preserved_by_inclusion, EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.h, map_equivariant_family_apply, reindex_height_apply, ← rank_bound_of_infinite_field, integrality_test_transfer, h_loc_107]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.tendsto_bilinear_form t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end Ari_102.PrimeLocalAnalysis
