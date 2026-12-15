module

public import P.ThetaLocalHeightConditions_M76218
import P.InvariantPairApproximation_M95002
import P.EnergyGapLePerturbedNormSq_M05311
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.HadamardConeMeasures
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators PrimeMeasureBounds_5
variable {ι : Type} (𝒢 : ι → EquivariantVectorCovectorFamily a) {X : EquivariantVectorCovectorFamily a}

structure ValuedChartConditions {η ε : ℝ} (Φ : EquivariantFiltrationFamily X η) (Φ' : EquivariantFiltrationFamily X ε) (D : Fin_101.MeasurePreservingSubmoduleMap M M) : Prop where
  H₀ : Φ'.H₀ = D.adjoint_sub_eq_smul_imaginary_unit Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 x) → D.adjoint_sub_eq_smul_imaginary_unit x = x
  der_100 : ∀ δ, Φ.UniformTestBounds δ → Φ'.UniformTestBounds δ
variable {𝒢}
namespace ValuedChartConditions
variable {η η' ε : ℝ} {Φ : EquivariantFiltrationFamily X η} {Φ₁ : EquivariantFiltrationFamily X η'} {Φ' : EquivariantFiltrationFamily X ε} {D D' : Fin_101.MeasurePreservingSubmoduleMap M M}
theorem exists_root_reflection_matrix (Φ : EquivariantFiltrationFamily X η) : ValuedChartConditions 𝒢 Φ Φ (AdmissibleActionHom.exists_root_reflection_matrix a).siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : ValuedChartConditions 𝒢 Φ Φ₁ D) (h' : ValuedChartConditions 𝒢 Φ₁ Φ' D') : ValuedChartConditions 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, Fin_101.MeasurePreservingSubmoduleMap.filtration_map_comp]
  fix x hx := by rw [Fin_101.MeasurePreservingSubmoduleMap.filtration_map_comp, h.fix x hx, h'.fix x hx]
  der_100 δ hδ := h'.der_100 δ (h.der_100 δ hδ)
variable (h : ValuedChartConditions 𝒢 Φ Φ' D)
include h
theorem bilinear_le_adjoint_transform {x : M.F} (hx : ∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 x) (y : M.F) : matrix_family_bilinear_form y x ≤ matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit y) x := by
  simpa only [h.fix x hx] using bilinear_form_le_map D y x
theorem scaled_pairing_sub_quad_le {x x' : M.F} (hx : ∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 x ∧ (𝒢 i).local_height_condition_on_valuation_subring 0 x') :
    local_derivation_defect x x' Φ'.H₀ ≤ local_derivation_defect x x' Φ.H₀ := by
  rw [local_derivation_defect, local_derivation_defect, h.H₀]
  linarith [h.bilinear_le_adjoint_transform (fun i => (hx i).1) Φ.H₀, h.bilinear_le_adjoint_transform (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, theta_transformation_law X (𝒢 i)) (hV : local_derivation_defect X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.adjoint_sub_eq_smul_imaginary_unit Φ.sig := by
  have V := h.fix X.V fun i => (local_height_pair_of_theta_law (hc i)).1
  have V' := h.fix X.V' fun i => (local_height_pair_of_theta_law (hc i)).2
  have local_derivation_defect_le := transport_weighted_condition_and_pairings D (by rw [V, V']; exact X.compatible_vector_covector_pair) (X.compatible_vector_covector_pair.weighted_condition_of_is_compl (neg_nonpos.1 hV))
  rw [EquivariantFiltrationFamily.sig, EquivariantFiltrationFamily.sig, map_sum_of_pairing_le D (by rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, local_derivation_defect_le.2.2]), adjoint_map_nnreal_smul, V',
    h.H₀]
end ValuedChartConditions

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hc : ∀ i, theta_transformation_law X (𝒢 i))
include hM hc
theorem exists_filtration_perturbation (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : EquivariantFiltrationFamily X η,
    ∃ (Φ' : EquivariantFiltrationFamily X ε) (D : Fin_101.MeasurePreservingSubmoduleMap M M), ValuedChartConditions 𝒢 Φ Φ' D ∧ local_derivation_defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := EquivariantFiltrationFamily.exists_derivative_of_vanishing hM X hε
  obtain ⟨κ, small, hκ⟩ := ((algebraic_function_field_comparison (E := fun κ => 2 * κ * (isi_100 X.equivariant_pairing_2 + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have relation_term_weight : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (relation_term_weight.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, h_loc_1054⟩ := ((Mri_100.tendsto_dist_approx_zero ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have exists_integral_tuple_of_valuation_bound := trace_approximation_distance_bound hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := core_of_compatible_pair p (𝒢 i).adj_100 j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, der_100⟩ := cut Φ c exists_integral_tuple_of_valuation_bound.inv fun n _ =>
    ⟨exists_integral_tuple_of_valuation_bound.the_104 _ (theta_local_height_conditions (hc i) n).1, exists_integral_tuple_of_valuation_bound.the_104 _ (theta_local_height_conditions (hc i) n).2⟩
  refine ⟨Φ', c.siegel_value_le_of_polynomial_map, ⟨hH _, fun x hx => core_action_fixed c (exists_integral_tuple_of_valuation_bound.the_104 x (hx i)), der_100⟩, ?_⟩
  have local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition c.z c.z' Φ'.H₀ := by
    rw [EquivariantFiltrationFamily.H₀, hH]
    exact fun _ => c.filtration_pair_compatibility _
  refine (exists_integral_tuple_of_valuation_bound.scaled_pairing_sub_quad_le local_derivation_defect_le).trans (le_trans ?_ small)
  gcongr
  · exact matrix_norm_nonneg _
  · linarith
  · exact initial_norm_le_pairing_add Φ'
theorem exists_valued_chart_maps (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : EquivariantFiltrationFamily X η, ∃ (Φ' : EquivariantFiltrationFamily X ε) (D : Fin_101.MeasurePreservingSubmoduleMap M M), ValuedChartConditions 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, local_derivation_defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .exists_root_reflection_matrix Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := exists_filtration_perturbation hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', h_loc_14781, homogeneous_system_change_of_basis⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans h_loc_14781, (Finset.forall_mem_cons _ _).2 ⟨homogeneous_system_change_of_basis, fun k hk => ?_⟩⟩
    exact (h_loc_14781.scaled_pairing_sub_quad_le fun m => theta_local_height_conditions (h k m) 0).trans (small k hk)

end Ari_102.PrimeLocalAnalysis.HadamardConeMeasures
