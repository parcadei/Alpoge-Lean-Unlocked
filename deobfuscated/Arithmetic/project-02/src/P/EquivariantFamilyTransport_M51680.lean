module

public import P.NumberFieldCoordinateConditions_M09897
public import P.MapSubSumZsmul_M48901
import P.ArithmeticBoundsOfCommonScale_M00811
import P.ExistsMonicPolynomialFactor_M59130

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem equivariant_family_transport (O : ProbabilityAction K (residue_linear_subgroup p)) {ι : Type} (𝒢 : ι → EquivariantVectorCovectorFamily O.a)
    (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_loc_21430 : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O₁.a) (j : AdmissibleActionHom h_loc_21430.a O₁.a) (h_loc_21800 : ι → EquivariantVectorCovectorFamily h_loc_21430.a),
      CentralComplementPair h_loc_21430.a ∧ ∀ i, d.PrescribedLocalFactors (𝒢 i) ((h_loc_21800 i).coordinate_le_of_le j) := by
  obtain ⟨O₁, d, the_104, min⟩ := exists_equivariant_action_extension O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).adj_100
  let h_loc_2025 : ι → EquivariantVectorCovectorFamily O₁.a := fun i => (𝒢 i).map d (the_104 i)
  have h₁ : ∀ i k, theta_transformation_law (h_loc_2025 i) (h_loc_2025 k) := fun i k =>
    ((map_prescribed_local_factors d (the_104 i)).local_sections_of_radial_contraction (map_prescribed_local_factors d (the_104 k)) (h i k)).1
  obtain ⟨h_loc_21430, j, h_loc_21800, eqv, cl, gen⟩ := exists_compatible_action_inclusion O₁ h_loc_2025
  refine ⟨O₁, h_loc_21430, d, j, h_loc_21800, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.adjoint_sub_eq_smul_imaginary_unit g (j.adjoint_sub_eq_smul_imaginary_unit u) = j.adjoint_sub_eq_smul_imaginary_unit u := fun g => by rw [← j.map_action_1, hu]
  obtain ⟨O₂, c, V', transfer_invariant_valuation_predicate, -⟩ := exists_invariant_compatible_subspace O₁ (j.adjoint_sub_eq_smul_imaginary_unit u) fix
  have sta_101 := min O₂ c fun i => (weighted_matrix_of_compatible_pair transfer_invariant_valuation_predicate (the_104 i) fun t =>
    filtration_pair_compatible_zero (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (Mri_100.step · t) (fix g)).1
  let 𝒰 : Set (h_loc_21430.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.transfer_invariant_valuation_predicate Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.top_valuation_decomposition Unit).trans j.hom.app_top.symm⟩
  have adjoint_mul_vec_eq_zero : ∀ κ [Fintype κ], h_loc_21430.M.SubspaceDivisorData 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (Fin_101.subspace_divisor_of_le ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := bounded_multiplier_of_filter_membership (j.siegel_value_le_of_polynomial_map.trans c).toMeasurePreservingSubmoduleMap top adjoint_mul_vec_eq_zero fun m n t A hA => by
    choose B hB using hA
    have e := congrFun sta_101 ⟨m, n, t, B⟩
    simp only [submodule_map_matrix_weight, EquivariantSubobjectMap.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.eta_100, Fin_101.map_finite_sup]
    simp only [int_102.Hom.map_gradient]
    exact e
  have eta_100 : ∀ κ [Fintype κ] (A : h_loc_21430.M.Sub κ), Fin_101.eta_100 (M := O₂.M) (φ.app κ A) = Fin_101.eta_100 A :=
    fun κ _ A => by rw [hφ, Fin_101.MeasurePreservingSubmoduleMap.rank_transport_eq]
  have adjoint_sub_eq_smul_imaginary_unit : ∀ x, Fin_101.map_mem_cone_of_maps_generators φ (eta_100 Unit) x = c.adjoint_sub_eq_smul_imaginary_unit (j.adjoint_sub_eq_smul_imaginary_unit x) := fun x => Mri_100.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, eta_100, V', adjoint_sub_eq_smul_imaginary_unit u ▸ transfer_invariant_valuation_predicate.adj_100, fun x => adjoint_sub_eq_smul_imaginary_unit u ▸ adjoint_sub_eq_smul_imaginary_unit x ▸ transfer_invariant_valuation_predicate.the_104 _⟩
set_option linter.unusedVariables false in
theorem EquivariantFiltrationFamily.block_adjoint_error_bound (hM : M.paired_integrals_eq_diagonal = 1) (hc : CentralComplementPair a) {X : EquivariantVectorCovectorFamily a} {ε ε' : ℝ} (Φ : EquivariantFiltrationFamily X ε) (hΦ : Φ.UniformTestBounds ε)
    (Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε') : matrix_family_bilinear_form Φ.block_diagonal_adjoint (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint) ≤ ε * isi_100 Ψ.block_diagonal_adjoint := by
  have hw := Ψ.residue_action_fixes_adjoint
  refine (fixed_of_elementary_action_limit hw Φ.block_adjoint_fixed).trans ((Φ.adjoint_pairing_le_norm_mul hc hΦ (residue_action_on_limit hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((residue_transform_sequence_condition hw).sequence_limit_norm_le_initial.trans_eq (map_preserves_integral_test _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end Ari_102.PrimeLocalAnalysis
