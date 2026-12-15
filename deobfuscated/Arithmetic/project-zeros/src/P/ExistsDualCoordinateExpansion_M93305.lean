module

public import P.IntegralPolynomialExtensionLemma_M77164
public import P.NonemptyFundamentalIntervalMeasure_M02777
import P.MatrixActionSmul_M23618
import P.BilinearFormFiltrationBound_M85987
import P.ScaledFiltrationCompatibility_M04885
import P.MatrixFamilyPairingNonneg_M43612
import P.IsUnitOfInvertibleChange_M45347

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily
namespace LocalMatrixApproximation
variable (σ : LocalMatrixApproximation K p)
def equivariant_family_condition (G : EquivariantVectorCovectorFamily σ.S.src.a) : Prop :=
  ∃ (γ : galois_weight_type (p := p)) (C : ℝ≥0), σ.BaseChangeCompatibility G γ ∧ Le G (C • σ.X)
theorem equivariant_family_self : σ.equivariant_family_condition σ.X := by
  have h := σ.base_change_compatibility_smul 1
  rw [EquivariantVectorCovectorFamily.one_smul_family] at h
  exact ⟨_, 1, h, by rw [EquivariantVectorCovectorFamily.one_smul_family]; exact Le.exists_root_reflection_matrix _⟩
theorem equivariant_family_condition.push {σ : LocalMatrixApproximation K p} {G} (h : σ.equivariant_family_condition G) {T} (E : Ext σ.S T) :
    (σ.push E).equivariant_family_condition (G.coordinate_le_of_le E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, coordinate_map_smul_1 E.i C σ.X ▸ hC.coordinate_le_of_le E.i⟩
theorem equivariant_family_condition.exists_dual_coordinate_expansion {σ : LocalMatrixApproximation K p} {G} (h : σ.equivariant_family_condition G) : σ.exists_dual_coordinate_expansion.equivariant_family_condition G.exists_dual_coordinate_expansion := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.exists_dual_coordinate_expansion, dual_expansion_smul C σ.X ▸ hC.exists_dual_coordinate_expansion⟩
omit [IsAlgClosed K] in
private theorem equivariant_family_condition.local_sections_of_radial_contraction {σ : LocalMatrixApproximation K p} {G} (h : σ.equivariant_family_condition G) : theta_transformation_law σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem push_constant_weight_pairing {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (Φ : EquivariantFiltrationFamily (l • σ.X.coordinate_le_of_le E.i) 0), Φ.Num_100 E.i ∧
      T.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = (σ.push E).B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0 ∧
      ∀ G, σ.equivariant_family_condition G → Φ.equivariant_expansion_condition (G.coordinate_le_of_le E.i) 0 := by
  obtain ⟨T, E, Φ, good, norm_kronecker_eq_mul⟩ := σ.exists_scale_step_data hl
  have local_derivation_defect_le : ∀ G, σ.equivariant_family_condition G → Φ.equivariant_expansion_condition (G.coordinate_le_of_le E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.scaled_filtration_base_change_bound hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [coordinate_map_smul_1]
  exact fun Φ good norm_kronecker_eq_mul local_derivation_defect_le => ⟨Φ, good, norm_kronecker_eq_mul, local_derivation_defect_le⟩
private theorem map_preserves_bilinear_form {O O' : ProbabilityAction K (residue_linear_subgroup p)} (i : AdmissibleActionHom O.a O'.a) (x y : O.M.F) :
    matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form x y :=
  map_preserves_bilinear_form_1 _ _ x y
private theorem local_height_transfer_twist {O O' : ProbabilityAction K (residue_linear_subgroup p)} (G : EquivariantVectorCovectorFamily O.a)
    (i : AdmissibleActionHom (O.a.comp (local_component_lifting p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.exists_dual_coordinate_expansion.coordinate_le_of_le i).local_height_condition_on_valuation_subring j z) :
    (G.coordinate_le_of_le i.transfer_twist).local_height_condition_on_valuation_subring j z :=
  ((congrArg₂ (Mri_100.weighted_witt_matrix_condition · · z) (congrArg i.adjoint_sub_eq_smul_imaginary_unit (derivation_lift_fst G j))
    (congrArg i.adjoint_sub_eq_smul_imaginary_unit (associated_family_apply G j))).mp h).symm
theorem exists_galois_weight_data {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.adjoint_sub_eq_smul_imaginary_unit u = (σ.push E).B.norm_kronecker_eq_mul (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 (galois_weight_type.const l).galois_weight_kernel 0 ∧
      (∀ g, T.src.a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) u = u) ∧ (σ.X.coordinate_le_of_le E.i).local_height_condition_on_valuation_subring 0 u ∧
      (∀ G, σ.equivariant_family_condition G → (G.coordinate_le_of_le E.i).local_height_condition_on_valuation_subring 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, indexed_coordinate_functional p 2 v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (E.i.hom.app Unit A)) u := by
  have hl' : measure_scale_condition p σ.exists_dual_coordinate_expansion.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, norm_kronecker_eq_mul⟩ := σ.exists_dual_coordinate_expansion.exists_scale_step_data hl'
  have key : ∀ G, σ.equivariant_family_condition G → (G.exists_dual_coordinate_expansion.coordinate_le_of_le E.i).local_height_condition_on_valuation_subring 0 Φ.block_diagonal_adjoint ∧ (G.exists_dual_coordinate_expansion.coordinate_le_of_le E.i).local_height_condition_on_valuation_subring 1 Φ.block_diagonal_adjoint :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.exists_dual_coordinate_expansion
      have hc : theta_transformation_law ((l • σ.exists_dual_coordinate_expansion.X).coordinate_le_of_le E.i) (G.exists_dual_coordinate_expansion.coordinate_le_of_le E.i) :=
        (transformation_law_reindex_iff E.i).2 (by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using hG.compat.smul l 1)
      have hk := σ.exists_dual_coordinate_expansion.scaled_filtration_base_change_bound hl' hG hC E.i Φ good
      exact ⟨(PrimeMeasureBounds_5.compatible_pair_at _ 0).weighted_matrix_condition_add_2 (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ hk).1
        ((PrimeMeasureBounds_5.compatible_pair_at _ 0).weighted_matrix_condition_smul_2 hc.2.1 _), (Φ.local_height_succ hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.exists_residue_specialization (local_component_lifting p), E.transfer_twist, Φ.block_diagonal_adjoint, ?_, fun g => ?_,
    local_height_transfer_twist σ.X E.i 0 (key _ σ.equivariant_family_self).1,
    fun G hG => local_height_transfer_twist G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine norm_kronecker_eq_mul.trans ?_
    simp only [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.frame_coordinate_commutes, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame]
    rw [binary_sum_comm]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.adjoint_sub_eq_smul_imaginary_unit (associated_family_apply _ 0)) (congrArg E.i'.adjoint_sub_eq_smul_imaginary_unit (derivation_lift_fst _ 0))
  · change T.src.a.adjoint_sub_eq_smul_imaginary_unit (local_component_lifting p (exists_reindex_transcendence_basis p subsequence_embedding g)) Φ.block_diagonal_adjoint = Φ.block_diagonal_adjoint
    rw [reindex_local_component]
    exact Φ.block_adjoint_fixed _
  · have h := PrimeMeasureDistribution.bilinear_block_diagonal_nonneg Φ good (z := Mri_100.algebraic_independent_of_adjoin_eq_top A) (by
      show matrix_family_bilinear_form _ (E.i.adjoint_sub_eq_smul_imaginary_unit (l • σ.X.exists_dual_coordinate_expansion.h 0)) = 0
      rw [map_preserves_bilinear_form, matrix_family_bilinear_form_smul_right, associated_family_apply]
      exact mul_eq_zero_of_right _ (PrimeMeasureDistribution.bilinear_form_filtration_bound σ.X hA (exponent_ne_zero_1 0) (by simp)).1)
      fun v wed_100 h₂ => by
        show matrix_family_bilinear_form _ (E.i.adjoint_sub_eq_smul_imaginary_unit (l • σ.X.exists_dual_coordinate_expansion.F v)) = 0
        rw [map_preserves_bilinear_form, matrix_family_bilinear_form_smul_right]
        exact mul_eq_zero_of_right _ (PrimeMeasureDistribution.bilinear_form_filtration_bound σ.X hA wed_100 h₂).2
    rwa [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, residual_independence_map] at h
private theorem equivariant_expansion_congr {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {Q : GradedOperatorExpansion a} {G G' : EquivariantVectorCovectorFamily a}
    (h : Q.equivariant_expansion_condition G) (e : G'.Eqv G) : Q.equivariant_expansion_condition G' := by
  obtain ⟨e₁, e₂⟩ := e
  show Mri_100.weighted_witt_matrix_condition (G'.f 0) (G'.h 0) _ ∧ Mri_100.weighted_witt_matrix_condition (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem exists_residue_operator_lift {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (Q : GradedOperatorExpansion T.src.a),
      (∀ v ≠ 0, T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v) = ((σ.push E).B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).F v) ∧
      (p ^ 2 + 1) * isi_100 (Q.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => Q.F (projective_line_vector_1 s)) ^ 2 ∧
      (∀ G, σ.equivariant_family_condition G → Q.equivariant_expansion_condition (G.coordinate_le_of_le E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, indexed_coordinate_functional p 1 v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨HomogeneousMonomialCircuit⟩⟩ := exists_subset_shift_of_norm_le subsequence_embedding σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, h_le_274, hpu⟩ := (σ.push HomogeneousMonomialCircuit.E).exists_galois_weight_data (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, h_arg_11592⟩ := ((σ.push HomogeneousMonomialCircuit.E).push E₁).push_constant_weight_pairing (by simpa using hl)
  have link : PrimeMeasureDistribution.ScaledFiltrationCompatibility (((σ.push HomogeneousMonomialCircuit.E).push E₁).push E₂) l Φ (E₂.i.adjoint_sub_eq_smul_imaginary_unit u) :=
    { integrability_bound := by simpa using hl
      block_diagonal_adjoint := hbl
      normalized_inverse_data_of_eval := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.frame_coordinate_commutes]
        exact map_binary_sum _ _ _ _
      fixed := fun g => by rw [← AdmissibleActionHom.map_action_1, hfix]
      local_derivation_defect_le := (map_weighted_matrix_condition _ _).2 hku }
  obtain ⟨T, E, Q, hF, h_lt_54, hK, hpos⟩ := link.exists_residue_operator_lift
  refine ⟨T, HomogeneousMonomialCircuit.E'.trans ((E₁.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)).trans ((E₂.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)).trans E)), Q,
    fun v wed_100 => ?_, h_lt_54, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v wed_100]
    simp only [FundamentalIntervalMeasure.frame_coordinate_commutes]
    exact congrArg (fun x => E.i'.adjoint_sub_eq_smul_imaginary_unit (E₂.i'.adjoint_sub_eq_smul_imaginary_unit (E₁.i'.adjoint_sub_eq_smul_imaginary_unit x))) ((HomogeneousMonomialCircuit.coordinate_specialization_equiv _).F wed_100).symm
  · have hG₁ := (hG.push HomogeneousMonomialCircuit.E).push E₁
    exact equivariant_expansion_congr (hK _ ((transformation_law_reindex_iff E₂.i).2 hG₁.local_sections_of_radial_contraction) (h_arg_11592 _ hG₁)
      ((map_weighted_matrix_condition _ _).2 (h_le_274 _ (hG.push HomogeneousMonomialCircuit.E))))
      ⟨congrArg (fun x => E.i.adjoint_sub_eq_smul_imaginary_unit (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit x))) (HomogeneousMonomialCircuit.map_sub_sum_zsmul G).1,
        congrArg (fun x => E.i.adjoint_sub_eq_smul_imaginary_unit (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit x))) (HomogeneousMonomialCircuit.map_sub_sum_zsmul G).2⟩
  · have hA₀ := HomogeneousMonomialCircuit.coo_107 σ.X 1 A hA
    have z₀ := (σ.X.coordinate_le_of_le HomogeneousMonomialCircuit.E.i).character_separation_of_nonvanishing (.inr (coordinate_functional_condition 2)) hA₀ (v := e p 0)
      (ψ := indexed_coordinate_functional p 0) (by simp) (coordinate_functional_condition 0) (by simp)
    have h₀ : matrix_family_bilinear_form (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit (Mri_100.algebraic_independent_of_adjoin_eq_top (HomogeneousMonomialCircuit.E'.i.hom.app Unit A))))
        (l • E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit ((σ.X.coordinate_le_of_le HomogeneousMonomialCircuit.E.i).H (indexed_coordinate_functional p 0)))) = 0 := by
      rw [matrix_family_bilinear_form_smul_right, map_preserves_bilinear_form, map_preserves_bilinear_form, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, indexed_coordinate_functional p 2 v = 0 → matrix_family_bilinear_form (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit (Mri_100.algebraic_independent_of_adjoin_eq_top (HomogeneousMonomialCircuit.E'.i.hom.app Unit A))))
        (l • E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit ((σ.X.coordinate_le_of_le HomogeneousMonomialCircuit.E.i).F v))) = 0 := fun v wed_100 h₂ => by
      rw [matrix_family_bilinear_form_smul_right, map_preserves_bilinear_form, map_preserves_bilinear_form, (PrimeMeasureDistribution.bilinear_form_filtration_bound _ hA₀ wed_100 h₂).1, mul_zero]
    have h := hpos _ (hz _ (exponent_ne_zero_1 0) (by simp)) h₀ (PrimeMeasureDistribution.bilinear_prime_power_nonneg Φ good h₀ hz zero_ne_one)
      (PrimeMeasureDistribution.bilinear_block_diagonal_nonneg Φ good h₀ hz)
      (by rw [map_preserves_bilinear_form]; simpa only [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, residual_independence_map] using hpu _ hA₀)
    simp only [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, residual_independence_map] at h
    exact h
theorem exists_compatible_theta_data {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (P : EquivariantVectorCovectorFamily T.src.a),
      (σ.push E).BaseChangeCompatibility P (galois_weight_type.const l).bounded_sum_nat_ceil ∧
      CompatibleThetaPair (l • σ.X.coordinate_le_of_le E.i) P ∧ ∀ G, σ.equivariant_family_condition G → theta_transformation_law (G.coordinate_le_of_le E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.exists_dual_coordinate_expansion.exists_residue_operator_lift (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, h_lt_54, hK, hpos⟩ := (σ.push E₁.transfer_twist).exists_residue_operator_lift (by simpa using hl)
  obtain ⟨Q'', h_ne_zero_353⟩ := PrimeMeasureDistribution.exists_transport_graded_expansion Q' E₂.i.transfer_twist
  have down : ∀ v ≠ 0, T₂.d.adjoint_sub_eq_smul_imaginary_unit (Q''.F v) =
      E₂.i'.adjoint_sub_eq_smul_imaginary_unit (E₁.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).exists_dual_coordinate_expansion.F v)) := fun v wed_100 => by
    rw [h_ne_zero_353]
    refine (E₂.comm _).trans (congrArg E₂.i'.adjoint_sub_eq_smul_imaginary_unit ((hF' v wed_100).trans ?_))
    simp only [FundamentalIntervalMeasure.frame_coordinate_commutes, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame]
    rfl
  have up : T₂.d.adjoint_sub_eq_smul_imaginary_unit (Q.F (e p 0)) =
      E₂.i'.adjoint_sub_eq_smul_imaginary_unit (E₁.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).F (e p 0))) := by
    rw [hF _ (exponent_ne_zero_1 0)]
    simp only [FundamentalIntervalMeasure.frame_coordinate_commutes]
    rfl
  have adj_100 : Mri_100.compatible_ring_filtrations (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine compatible_of_image T₂.d.toMeasurePreservingSubmoduleMap ?_
    show Mri_100.compatible_ring_filtrations (T₂.d.adjoint_sub_eq_smul_imaginary_unit _) (T₂.d.adjoint_sub_eq_smul_imaginary_unit _)
    rw [up, down _ (exponent_ne_zero_1 0)]
    have o := PrimeMeasureBounds_5.compatible_pair_at (σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil) 0
    rw [← derivation_lift_fst] at o
    exact (compatible_pair_map_iff _ _).2 ((compatible_pair_map_iff E₁.i'.hom (E₁.i'.eta_100 Unit)).2 o)
  have ske_100 : matrix_family_bilinear_form (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((bilinear_form_le_map T₂.d.toMeasurePreservingSubmoduleMap _ _).trans (le_of_eq ?_)) ?_
    · show matrix_family_bilinear_form (T₂.d.adjoint_sub_eq_smul_imaginary_unit _) (T₂.d.adjoint_sub_eq_smul_imaginary_unit _) = 0
      rw [up, down _ (exponent_ne_zero_1 1),
        show (σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).exists_dual_coordinate_expansion.F (e p 1) = _ from derivation_lift_fst _ 1, map_preserves_bilinear_form, map_preserves_bilinear_form]
      exact (σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).prime_measure_compatibility
    · rw [matrix_family_pairing_comm]
      refine PrimeMeasureDistribution.matrix_family_pairing_nonneg Q.mean fun t => ?_
      have hk := local_height_transfer_twist σ.X E₁.i 0 (hK' _ σ.exists_dual_coordinate_expansion.equivariant_family_self).2
      rw [h_ne_zero_353, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, Fin_101.map_filtration_step_2]
      exact hpos _ fun v ψ wed_100 hψ h' =>
        PrimeMeasureDistribution.weighted_condition_of_pairing_ne_zero _ (fun g hg => PrimeMeasureDistribution.graded_expansion_fixed_at_basis Q' g hg) hk wed_100 hψ h' t
  obtain ⟨P, h_loc_22416, h_loc_14008⟩ := exists_equivariant_extension Q Q'' adj_100 ske_100
  have h_loc_15897 : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [EquivariantVectorCovectorFamily.h, h_loc_14008 _ (coordinate_functional_condition i), coordinate_functional_eq_basis]
  have compat : ∀ G, σ.equivariant_family_condition G → theta_transformation_law (G.coordinate_le_of_le (E₁.transfer_twist.trans E₂).i) P := fun G hG =>
    ((EquivariantVectorCovectorFamily.theta_law_of_equivariant_expansion (Q' := Q'') (fun i => h_loc_22416 _) h_loc_15897 (hK _ (hG.push E₁.transfer_twist))
      (equivariant_expansion_congr (show Q''.equivariant_expansion_condition ((G.exists_dual_coordinate_expansion.coordinate_le_of_le E₁.i).coordinate_le_of_le E₂.i.transfer_twist) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.exists_dual_coordinate_expansion
          show _ ∧ _
          rw [h_ne_zero_353, h_ne_zero_353]
          exact ⟨(map_weighted_matrix_condition _ _).2 k₀, (map_weighted_matrix_condition _ _).2 k₁⟩)
        ⟨rfl, (associated_family_apply ((G.coordinate_le_of_le E₁.transfer_twist.i).coordinate_le_of_le E₂.i) 0).trans
          (congrArg (fun x => E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit x)) (associated_family_apply G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.equivariant_family_self
  have operator_relations_of_anticommutation : T₂.d.PrescribedLocalFactors P ((σ.push (E₁.transfer_twist.trans E₂)).B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil) := by
    show _ ∧ _
    rw [FundamentalIntervalMeasure.frame_coordinate_commutes]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.adjoint_sub_eq_smul_imaginary_unit (h_loc_22416 _)).trans up).symm
    · show _ = T₂.d.adjoint_sub_eq_smul_imaginary_unit (P.H (indexed_coordinate_functional p 0))
      rw [h_loc_14008 _ (coordinate_functional_condition 0), coordinate_functional_eq_basis, down _ (exponent_ne_zero_1 0)]
      exact congrArg (fun x => E₂.i'.adjoint_sub_eq_smul_imaginary_unit (E₁.i'.adjoint_sub_eq_smul_imaginary_unit x)) (derivation_lift_fst _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, operator_relations_of_anticommutation⟩, PrimeMeasureDistribution.compatible_theta_pair_of_frame_independence ((σ.push _).base_change_compatibility_smul l) ⟨X₀, operator_relations_of_anticommutation⟩
    (by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using X₀.smul l 1) (EquivariantVectorCovectorFamily.equivariant_pair_of_square_le T₂.src.one (by
      show (p ^ 2 + 1) * isi_100 (P.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => P.F (projective_line_vector_1 s)) ^ 2
      simp only [h_loc_22416]
      exact h_lt_54))
    ((σ.push _).B.compatible_theta_pair_ceil T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem equivariant_family_condition.over {σ τ : LocalMatrixApproximation K p} {E : Ext σ.S τ.S} (o : PrimeMeasureDistribution.Over σ τ E) {G}
    (h : σ.equivariant_family_condition G) : τ.equivariant_family_condition (G.coordinate_le_of_le E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.is_unit_of_invertible_change hG, ?_⟩
  rw [o.X]
  exact coordinate_map_smul_1 E.i C σ.X ▸ hC.coordinate_le_of_le E.i
theorem exists_dense_equivariant_extension :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T), Nonempty (DenseEquivariantApproximation (σ.X.coordinate_le_of_le E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := PrimeMeasureDistribution.exists_dense_admissible_scales (p := p) σ.B.m
  choose T E P hP using fun (τ : LocalMatrixApproximation K p) n (h : measure_scale_condition p τ.B.m (l n)) => τ.exists_compatible_theta_data h
  let s : ℕ → {τ : LocalMatrixApproximation K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : LocalMatrixApproximation K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (FundamentalIntervalMeasure.map_preserves_index _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, measure_scale_condition p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, is_unit_of_matrix_base_change⟩ := PrimeMeasureDistribution.exists_equivariant_approximating_sequence (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => PrimeMeasureDistribution.push_over _ _
  let Q : ℕ → EquivariantVectorCovectorFamily Ω.S.src.a := fun n => (P _ n (hs n)).coordinate_le_of_le (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : EquivariantVectorCovectorFamily (s n).1.S.src.a, (s n).1.equivariant_family_condition Y ∧
      Y.coordinate_le_of_le (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [EquivariantVectorCovectorFamily.smul_smul_1] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.coordinate_le_of_le (E _ n (hs n)).i, equivariant_family_condition.over (PrimeMeasureDistribution.push_over _ _) hY, (is_unit_of_matrix_base_change n Y).trans e⟩
  have all : ∀ m n, theta_transformation_law (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → theta_transformation_law (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, theta_transformation_refl _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (transformation_law_reindex_iff (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [is_unit_of_matrix_base_change, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.BaseChangeCompatibility (Q (Function.invFun l t)) (galois_weight_type.const t).bounded_sum_nat_ceil ∧
      CompatibleThetaPair (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.bound_of_prescribed_local_factors (T _ _ _).src.one (prescribed_local_factors (L (k + 1)).i _)
      (prescribed_local_factors (L (k + 1)).i _)
    erw [coordinate_map_smul_1, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).is_unit_of_invertible_change (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (PrimeMeasureDistribution.compatible_theta_pair_of_frame_independence (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.place_outside (Ω.B.rounded_constant_pair_bound Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end LocalMatrixApproximation

end Ari_102.PrimeLocalAnalysis
