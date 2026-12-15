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

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : WeightedMatrixRank R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def FiniteMatrixPresentation.sum_nat_abs_coeff_le (w : FiniteMatrixPresentation R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem FiniteMatrixPresentation.coefficient_sum_mono {w w' : FiniteMatrixPresentation R T ι} (h : w.val (general_position_coordinate_submodule R) ≤ w'.val (general_position_coordinate_submodule R)) :
    w.sum_nat_abs_coeff_le r ≤ w'.sum_nat_abs_coeff_le r := by
  obtain ⟨y, hy⟩ := exists_generic_evaluation (R := R) w.a w.k
  have hmem : arithmeticAction_1 (GeneralPosition_1 R T) w.p y ∈ w'.val (general_position_coordinate_submodule R) :=
    h (mem_solution_space_iff.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, h_loc_22265, hpz⟩ := mem_solution_space_iff.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [h_loc_22265, zero_matrix_action])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.matrix_relation_of_intertwining hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def exists_bounded_rational_witness : int_102.{0} R :=
  int_102.reindex_bounded_family (GeneralPosition_1 R T) (fun ι => Set.range (FiniteMatrixPresentation.val (general_position_coordinate_submodule R) : FiniteMatrixPresentation R T ι → _)) (finite_matrix_presentation_range submodule_map_top)

def sum_nat_abs_coeff_le (A : (exists_bounded_rational_witness R T).Sub ι) : ℝ := A.2.choose.sum_nat_abs_coeff_le r

theorem coeff_nat_abs_sum_eq_of_support_subset (A : (exists_bounded_rational_witness R T).Sub ι) (w : FiniteMatrixPresentation R T ι) (h : w.val (general_position_coordinate_submodule R) = A.1) :
    sum_nat_abs_coeff_le r A = w.sum_nat_abs_coeff_le r :=
  le_antisymm (FiniteMatrixPresentation.coefficient_sum_mono r (A.2.choose_spec.trans h.symm).le)
    (FiniteMatrixPresentation.coefficient_sum_mono r (h.trans A.2.choose_spec.symm).le)

theorem matrix_block_normal_form : BlockNormalForm (M := exists_bounded_rational_witness R T) (sum_nat_abs_coeff_le r) where
  mono {ι} _ A B hAB := FiniteMatrixPresentation.coefficient_sum_mono r (by rwa [A.2.choose_spec, B.2.choose_spec])
  matrix_map_compatibility {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [coeff_nat_abs_sum_eq_of_support_subset r A w hw, coeff_nat_abs_sum_eq_of_support_subset r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [int_102.Sub.coe_map_eq_map_arithmetic_action, ← hw]; exact (paired_bounds_base_change _ _ _ _).symm),
      coeff_nat_abs_sum_eq_of_support_subset r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [int_102.Sub.inf_val, int_102.Sub.transformed_submodule_carrier_eq_comap, int_102.Sub.bot_val, ← hw]
        exact (modular_solution_append_rows _ _ _ _).symm)]
    simp only [FiniteMatrixPresentation.sum_nat_abs_coeff_le, r.row_norm_append_redundant]
    ring

variable (R) in
def extend_assignment (t : T) : (exists_bounded_rational_witness R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_extended_assignment_iff {t : T} {x : Unit → GeneralPosition_1 R T} : x ∈ (extend_assignment R t).1 ↔ x () ∈ general_position_coordinate_submodule R t := by
  change x ∈ exists_local_modular_solution _ _ _ _ ↔ _
  simpa [mem_solution_space_iff] using ⟨fun h => h (), fun h _ => h⟩

theorem extend_assignment_monotone : Monotone (extend_assignment R : T → _) := fun _ _ h =>
  int_102.Sub.le_iff_pointwise.2 fun _ hx => mem_extended_assignment_iff.2 (general_position_submodule_monotone h (mem_extended_assignment_iff.1 hx))

theorem extend_assignment_top : extend_assignment R (⊤ : T) = ⊤ :=
  int_102.Sub.ext fun x => by simp [mem_extended_assignment_iff, submodule_map_top]

theorem norm_extend_assignment (a : ι → T) (t : Matrix κ ι R) :
    sum_nat_abs_coeff_le r (Finset.univ.sup fun i => int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (extend_assignment R (a i))) = r.N a t := by
  rw [coeff_nat_abs_sum_eq_of_support_subset r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [FiniteMatrixPresentation.sum_nat_abs_coeff_le, r.row_norm_zero_append, r.zero, sub_zero]
  · change exists_local_modular_solution _ _ _ _ = _
    rw [modular_solution_eq_sup_images, int_102.Sub.finset_sup_val, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [int_102.Sub.homogeneous_gradient_estimate, mem_extended_assignment_iff, funext_iff, binary_map_apply_eq_sum]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem residue_matrix_rank_bound {M : Fin_101.{0} R} (A : ι → M.Sub κ) :
    Fin_101.eta_100 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [Fin_101.eta_100, Finset.sup_univ_eq_iSup]

theorem WeightedMatrixRank.exists_complete_strict_rank_quotient : ∃ (M : Fin_101.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := matrix_block_normal_form r
  obtain ⟨N, φ, hφ⟩ := RelativeSubmoduleMeasure.exists_spanning_matrix_decomposition (RelativeSubmoduleMeasure.reindex_bounded_family (exists_bounded_rational_witness R T) _ hx.transported_relation_axioms)
  have key : ∀ {ι : Type} [Fintype ι] (A : (exists_bounded_rational_witness R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (sum_nat_abs_coeff_le r A) := fun A => by
    rw [← φ.app_bot, hφ]
    change ENNReal.ofReal (_ - sum_nat_abs_coeff_le r (A ⊓ ⊥)) = _
    simp [hx.box_parametrization_bot]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (extend_assignment R s), fun _ _ h => φ.mono (extend_assignment_monotone h),
    by simp only [extend_assignment_top, φ.app_top], ?_⟩
  · rw [← φ.app_top, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [residue_matrix_rank_bound]
  change (N.rel _ ⊥).toReal = _
  simp only [← int_102.Hom.map_gradient, ← int_102.Hom.map_finset_sup_2]
  rw [key, ENNReal.toReal_ofReal (hx.box_parametrization_bot.symm.le.trans (hx.mono bot_le)), norm_extend_assignment]

end Ari_102.MatrixSubspace
