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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem equivariant_family_transport (O : ProbabilityAction K (residue_linear_subgroup p)) {ι : Type} (𝒢 : ι → EquivariantVectorCovectorFamily O.a)
    (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_loc_21430 : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O₁.a) (j : AdmissibleActionHom h_loc_21430.a O₁.a) (h_loc_21800 : ι → EquivariantVectorCovectorFamily h_loc_21430.a),
      CentralComplementPair h_loc_21430.a ∧ ∀ i, d.PrescribedLocalFactors (𝒢 i) ((h_loc_21800 i).coordinate_le_of_le j) := by
  obtain ⟨O₁, d, hd, stable_subspace_of_commuting_span⟩ := exists_equivariant_action_extension O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).adj_100
  let h_loc_2025 := fun i => (𝒢 i).map d (hd i)
  obtain ⟨h_loc_21430, j, h_loc_21800, heqv, nonvanishing_on_closed_ball_of_frequently, hgen⟩ := exists_compatible_action_inclusion O₁ h_loc_2025
  refine ⟨O₁, h_loc_21430, d, j, h_loc_21800, fun u hu => ?_, heqv⟩
  have hc k i : theta_transformation_law (h_loc_2025 k) (h_loc_2025 i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(transport_weighted_condition_and_pairings _ (hd i) h₁).1, (transport_weighted_condition_and_pairings _ (hd i) h₂).1, (transport_weighted_condition_and_pairings _ (hd i) h₃).1,
      (transport_weighted_condition_and_pairings _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.adjoint_sub_eq_smul_imaginary_unit g (j.adjoint_sub_eq_smul_imaginary_unit u) = j.adjoint_sub_eq_smul_imaginary_unit u := fun g => by rw [← j.map_action_1, hu]
  obtain ⟨O', c, V', dependent_of_height_axioms, -⟩ := exists_invariant_compatible_subspace O₁ (j.adjoint_sub_eq_smul_imaginary_unit u) hV
  have h_loc_21585 := stable_subspace_of_commuting_span O' c fun i => (weighted_matrix_of_compatible_pair dependent_of_height_axioms (hd i) fun t => filtration_pair_compatible_zero
    (fun k => hc k i) (nonvanishing_on_closed_ball_of_frequently (u.step t)) fun g => congrArg (Mri_100.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := bounded_multiplier_of_filter_membership (j.siegel_value_le_of_polynomial_map.trans c).toMeasurePreservingSubmoduleMap
    (𝒰 := {S | ∃ B, d.transfer_invariant_valuation_predicate Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.top_valuation_decomposition, int_102.Hom.app_top]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (Fin_101.subspace_divisor_of_le
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : Fin_101.eta_100 (paired_edge_weight t fun i => c.transfer_invariant_valuation_predicate Unit (d.transfer_invariant_valuation_predicate Unit (B i))) =
        Fin_101.eta_100 (paired_edge_weight t fun i => d.transfer_invariant_valuation_predicate Unit (B i)) := congrFun h_loc_21585 ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.eta_100, paired_edge_weight, Fin_101.is_measure_preserving.app_finite_sup j.eta_100]
      simp only [int_102.Hom.map_gradient]
  have hl : Fin_101.is_measure_preserving φ := fun ι _ A => by rw [hφ]; exact (j.siegel_value_le_of_polynomial_map.trans c).rank_transport_eq ι A
  have e x : Fin_101.map_mem_cone_of_maps_generators φ (hl Unit) x = c.adjoint_sub_eq_smul_imaginary_unit (j.adjoint_sub_eq_smul_imaginary_unit x) := Mri_100.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [dependent_of_height_axioms.adj_100, dependent_of_height_axioms.the_104 _]

set_option linter.unusedVariables false in
theorem EquivariantFiltrationFamily.block_adjoint_error_bound (hM : M.paired_integrals_eq_diagonal = 1) (hc : CentralComplementPair a) {X : EquivariantVectorCovectorFamily a} {ε ε' : ℝ} (Φ : EquivariantFiltrationFamily X ε)
    (hΦ : Φ.UniformTestBounds ε) (Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε') :
    matrix_family_bilinear_form Φ.block_diagonal_adjoint (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint) ≤ ε * isi_100 Ψ.block_diagonal_adjoint := by
  have hw := Ψ.residue_action_fixes_adjoint
  calc matrix_family_bilinear_form Φ.block_diagonal_adjoint (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint)
      ≤ matrix_family_bilinear_form Φ.block_diagonal_adjoint (transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) Ψ.block_diagonal_adjoint) := fixed_of_elementary_action_limit hw Φ.block_adjoint_fixed
    _ ≤ ε * isi_100 (transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) Ψ.block_diagonal_adjoint) :=
        Φ.adjoint_pairing_le_norm_mul hc hΦ (residue_action_on_limit hw)
    _ ≤ ε * isi_100 Ψ.block_diagonal_adjoint :=
        mul_le_mul_of_nonneg_left ((residue_transform_sequence_condition hw).sequence_limit_norm_le_initial.trans (map_preserves_integral_test _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end Ari_102.PrimeLocalAnalysis
