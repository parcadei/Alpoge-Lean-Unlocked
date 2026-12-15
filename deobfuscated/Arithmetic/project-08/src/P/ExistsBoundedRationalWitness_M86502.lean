module

public import P.EtaleSolutionProductRatio_M96269
public import P.WeightedMatrixRank_M42488
public import P.FiniteMatrixPresentation_M00948
public import P.BlockNormalForm_M99580

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace Ari_102.MatrixSubspace

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : WeightedMatrixRank R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def FiniteMatrixPresentation.sum_nat_abs_coeff_le (w : FiniteMatrixPresentation R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem FiniteMatrixPresentation.coefficient_sum_mono {w w' : FiniteMatrixPresentation R T ι} (h : w.val (general_position_coordinate_submodule R) ≤ w'.val (general_position_coordinate_submodule R)) : w.sum_nat_abs_coeff_le r ≤ w'.sum_nat_abs_coeff_le r := by
  obtain ⟨y, hy⟩ := exists_generic_evaluation w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := mem_solution_space_iff.1 (h (mem_solution_space_iff.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (zero_matrix_action y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.matrix_relation_of_intertwining hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def exists_bounded_rational_witness : int_102.{0} R :=
  int_102.reindex_bounded_family (GeneralPosition_1 R T) (fun ι => Set.range (FiniteMatrixPresentation.val (general_position_coordinate_submodule R) : FiniteMatrixPresentation R T ι → _)) (finite_matrix_presentation_range submodule_map_top)

def sum_nat_abs_coeff_le (A : (exists_bounded_rational_witness R T).Sub ι) : ℝ := A.2.choose.sum_nat_abs_coeff_le r

theorem coeff_nat_abs_sum_eq_of_support_subset (A : (exists_bounded_rational_witness R T).Sub ι) (w : FiniteMatrixPresentation R T ι) (h : w.val (general_position_coordinate_submodule R) = A.1) : sum_nat_abs_coeff_le r A = w.sum_nat_abs_coeff_le r :=
  le_antisymm (FiniteMatrixPresentation.coefficient_sum_mono r (A.2.choose_spec.trans h.symm).le) (FiniteMatrixPresentation.coefficient_sum_mono r (A.2.choose_spec.trans h.symm).ge)

theorem matrix_block_normal_form : BlockNormalForm (M := exists_bounded_rational_witness R T) (sum_nat_abs_coeff_le r) where
  mono {_ _ A B} h := FiniteMatrixPresentation.coefficient_sum_mono r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  matrix_map_compatibility t A := by
    obtain ⟨w, hw⟩ := A.2
    have exists_det_difference_representation : FiniteMatrixPresentation.val (general_position_coordinate_submodule R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ int_102.Sub.exi_108 t ⊥).1 := by
      rw [int_102.Sub.inf_val, int_102.Sub.transformed_submodule_carrier_eq_comap, int_102.Sub.bot_val, ← hw]
      exact (modular_solution_append_rows w.a w.k w.p t).symm
    have has_fderiv_at_im_of_has_deriv_at : FiniteMatrixPresentation.val (general_position_coordinate_submodule R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [int_102.Sub.coe_map_eq_map_arithmetic_action, ← hw]
      exact (paired_bounds_base_change w.a w.k w.p t).symm
    rw [coeff_nat_abs_sum_eq_of_support_subset r A w hw, coeff_nat_abs_sum_eq_of_support_subset r _ _ exists_det_difference_representation, coeff_nat_abs_sum_eq_of_support_subset r _ _ has_fderiv_at_im_of_has_deriv_at]
    simp only [FiniteMatrixPresentation.sum_nat_abs_coeff_le, r.row_norm_append_redundant]
    ring

variable (R) in
def extend_assignment (t : T) : (exists_bounded_rational_witness R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_extended_assignment_iff {t : T} {x : Unit → GeneralPosition_1 R T} : x ∈ (extend_assignment R t).1 ↔ x () ∈ general_position_coordinate_submodule R t := by
  refine mem_solution_space_iff.trans ⟨?_, fun h => ⟨x, fun _ => h, zero_matrix_action _, one_matrix_action _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [one_matrix_action]
  exact hy ()

theorem extend_assignment_monotone : Monotone (extend_assignment R : T → _) := fun _ _ h _ hx => mem_extended_assignment_iff.2 (general_position_submodule_monotone h (mem_extended_assignment_iff.1 hx))

theorem extend_assignment_top : extend_assignment R (⊤ : T) = ⊤ := top_unique fun _ _ => mem_extended_assignment_iff.2 (submodule_map_top (R := R) (T := T) ▸ trivial)

theorem norm_extend_assignment (a : ι → T) (t : Matrix κ ι R) :
    sum_nat_abs_coeff_le r (Finset.univ.sup fun i => int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (extend_assignment R (a i))) = r.N a t := by
  rw [coeff_nat_abs_sum_eq_of_support_subset r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [FiniteMatrixPresentation.sum_nat_abs_coeff_le, r.row_norm_zero_append, r.zero, sub_zero]
  · rw [int_102.Sub.finset_sup_val, Finset.sup_univ_eq_iSup]
    refine (modular_solution_eq_sup_images a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [int_102.Sub.mem_scalar_family_iff, mem_extended_assignment_iff, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem residue_matrix_rank_bound {M : Fin_101.{0} R} (A : ι → M.Sub κ) :
    Fin_101.eta_100 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem WeightedMatrixRank.exists_complete_strict_rank_quotient : ∃ (M : Fin_101.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) = r.N a t := by
  have h := matrix_block_normal_form r
  obtain ⟨N, φ, hφ⟩ := (RelativeSubmoduleMeasure.reindex_bounded_family (exists_bounded_rational_witness R T) _ h.transported_relation_axioms).exists_spanning_matrix_decomposition
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (exists_bounded_rational_witness R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (sum_nat_abs_coeff_le r A) := by
    intro ι _ A
    rw [← φ.app_bot, hφ]
    simp only [inf_bot_eq, h.box_parametrization_bot, sub_zero]
  have hfin : N.rel (⊤ : N.toint_102.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (extend_assignment R t), fun _ _ e => φ.mono (extend_assignment_monotone e), ?_, fun a t => ?_⟩
  · simp only [extend_assignment_top, φ.app_top]
  · rw [residue_matrix_rank_bound, ← norm_extend_assignment, ← ENNReal.toReal_ofReal (r := sum_nat_abs_coeff_le r _) (h.box_parametrization_bot.ge.trans (h.mono bot_le)), ← hlen,
      φ.map_finset_sup_2]
    simp only [φ.map_gradient]

end Ari_102.MatrixSubspace
