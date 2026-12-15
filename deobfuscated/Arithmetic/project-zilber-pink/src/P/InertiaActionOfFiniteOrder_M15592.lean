module

public import P.IsAlgebraicOfMemAdjoin_M64478
public import P.SublatticeShiftAndTailConditions_M25422

@[expose] public section

open Filter Topology
open scoped ENNReal Ari_102.ContinuousMatrixMaps_1
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub MatrixExpression

structure PointedSubmoduleFlow {R : Type} [CommRing R] (M : CompleteStrictRank.{u} R) (A : Type) where
  U : A → M.toint_102.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, subobject_family_relation U (U ∘ σ s)
  map_add_action : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  finite_matrix_identity_3 : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_action_origin : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace PointedSubmoduleFlow
variable {R : Type} [CommRing R] {M : CompleteStrictRank.{u} R} {A : Type} (X : PointedSubmoduleFlow M A) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toint_102.Sub ι) where
  carrier := is_algebraic_of_mem_adjoin_1 X.U ι
  supClosed' _ h _ h' := lattice_product_sup_mem h h'
  infClosed' _ h _ h' := lattice_product_comparison_inf h h'

def integer_shift (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_lattice_product_partner S.2).choose,
    mem_matrix_lift_of_comparison ((X.isom s).exists_lattice_product_partner S.2).choose_spec⟩

theorem translate_mem_correspondence (s : ℝ) (S : X.L ι) :
    (S.1, (X.integer_shift s S).1) ∈ lattice_product_comparison X.U (X.U ∘ X.σ s) ι := by
  exact ((X.isom s).exists_lattice_product_partner S.2).choose_spec
theorem integer_shift_val {s : ℝ} {S : X.L ι} {S' : M.toint_102.Sub ι}
    (h : (S.1, S') ∈ lattice_product_comparison X.U (X.U ∘ X.σ s) ι) :
    (X.integer_shift s S).1 = S' := by
  exact (X.isom s).plane_interpolation_bound (X.translate_mem_correspondence s S) h
theorem integer_shift_add (s t : ℝ) (S : X.L ι) :
    X.integer_shift (s + t) S = X.integer_shift s (X.integer_shift t S) := by
  have h := (X.isom s).lattice_product_comparison_comp (X.translate_mem_correspondence t S) (X.translate_mem_correspondence s _)
  exact Subtype.ext (X.integer_shift_val (by simpa only [Function.comp_def, X.map_add_action] using h))
theorem integer_shift_zero (S : X.L ι) : X.integer_shift 0 S = S := by
  exact Subtype.ext (X.integer_shift_val (by simp only [Function.comp_def, X.finite_matrix_identity_3]; exact S.2))
def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.integer_shift s
  invFun := X.integer_shift (-s)
  left_inv S := by rw [← integer_shift_add, neg_add_cancel, integer_shift_zero]
  right_inv S := by rw [← integer_shift_add, add_neg_cancel, integer_shift_zero]
  map_rel_iff' := (X.isom s).valuation_le_iff_inv_mul_mem_comap (X.translate_mem_correspondence s _) (X.translate_mem_correspondence s _)

theorem shift_pow_apply (s : ℝ) (a : A) :
    (X.integer_shift s ⟨(X.U a).pow ι, pow_pair_mem_comparison a⟩).1 = (X.U (X.σ s a)).pow ι := by
  exact X.integer_shift_val (pow_pair_mem_comparison a)
theorem rel_base_power_ne_top {S : M.toint_102.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := exists_matrix_expression_approximation hS one_pos
  have h₁ := rel_eval_ne_top (V := fun _ => X.U X.o) (fun a => (X.fin a).1) e
  have h₂ := rel_eval_ne_top (U := fun _ => X.U X.o) (fun a => (X.fin a).2) e
  rw [eval_constant_eq_power] at h₁ h₂
  exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(le_self_add.trans_lt he).ne_top, h₁⟩)
      (M.rel_triangle_1 _ _ _),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, (le_add_self.trans_lt he).ne_top⟩)
      (M.rel_triangle_1 _ _ _)⟩
theorem rel_shift_power_eq_mul_card {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.relative_measure_pow_1, X.rel_action_origin s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]
def canonical_sublattice_family : CommensurableSublatticeFamily.{u} R where
  toCompleteStrictRank := M
  o := X.U X.o
  L := X.L
  mem_valuation_subring_of_is_integral_2 _ _ := pow_pair_mem_comparison X.o
  fin _ h := X.rel_base_power_ne_top h
  inf_matrix_preimage t _ h _ h' := lattice_comparison_inf_preimage t h h'
  map_sup_mem t _ h _ h' := lattice_comparison_map_sup t h h'
  map_mem' _ s polynomial_criterion_of_level_bounds :=
    ⟨fun _ h => lattice_comparison_map (row_condition_iff_right_inverse.2 ⟨s, polynomial_criterion_of_level_bounds⟩) h, fun _ h => lattice_product_comparison_map polynomial_criterion_of_level_bounds h⟩
  sum_index_mem _ h _ h' := lattice_comparison_direct_sum h h'
  closed _ _ h hlim := is_closed_matrix_lift.mem_of_tendsto (ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.integer_shift_add s t
  rel_shift_shift s _ _ S T := (X.isom s).subspace_comparison_of_norm_scaling (X.translate_mem_correspondence s S) (X.translate_mem_correspondence s T)
  shift_bounds s _ _ hs :=
    ⟨le_of_lattice_product_comparison (X.chain s hs) (X.translate_mem_correspondence s ⟨_, pow_pair_mem_comparison X.o⟩),
      (congrArg (M.rel · _) (X.shift_pow_apply s X.o)).trans (X.rel_shift_power_eq_mul_card hs)⟩
  shift_map s _ _ _ _ t S B :=
    X.integer_shift_val (lattice_comparison_map_sup t (X.translate_mem_correspondence s S) (X.translate_mem_correspondence s B))
  matrix_family_compatibility s _ _ _ _ t S B :=
    X.integer_shift_val (lattice_comparison_inf_preimage t (X.translate_mem_correspondence s S) (X.translate_mem_correspondence s B))
  rectangular_matrix_relation r _ _ _ _ _ _ s polynomial_criterion_of_level_bounds S :=
    ⟨X.integer_shift_val (lattice_comparison_map (row_condition_iff_right_inverse.2 ⟨s, polynomial_criterion_of_level_bounds⟩) (X.translate_mem_correspondence r S)),
      X.integer_shift_val (lattice_product_comparison_map polynomial_criterion_of_level_bounds (X.translate_mem_correspondence r S))⟩
  scalar_family_compatibility r _ _ _ _ S B :=
    X.integer_shift_val (lattice_comparison_direct_sum (X.translate_mem_correspondence r S) (X.translate_mem_correspondence r B))

theorem canonical_sublattice_eq_pow (φ : ℝ) (ι : Type) [Fintype ι] : X.canonical_sublattice_family.sublattice_at_level φ ι = (X.U (X.σ (-φ) X.o)).pow ι := by
  exact X.shift_pow_apply (-φ) X.o
theorem gen : X.canonical_sublattice_family.GeneralPosition_1 X.U := by
  exact ⟨fun a => eval_pair_mem_lattice_comparison (MatrixExpression.gen a), fun _ _ _ hS _ hε => exists_matrix_expression_approximation hS hε⟩
theorem canonical_shift_unit (s : ℝ) (a : A) (h : X.U a ∈ X.canonical_sublattice_family.L Unit) :
    (X.canonical_sublattice_family.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := by
  exact X.integer_shift_val (S := ⟨_, h⟩) (eval_pair_mem_lattice_comparison (MatrixExpression.gen a))
theorem tendsto_rel_power {α : Type} {l : Filter α} {V V' : α → M.toint_102.Sub Unit}
    (h : ∀ a, M.SquareCornerBounds l (fun _ => X.U a) V) (h' : ∀ a, M.SquareCornerBounds l V' fun _ => X.U a) {S : M.toint_102.Sub ι}
    (hS : S ∈ X.L ι) :
    Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_matrix_expression_approximation hS (ENNReal.half_pos hε.ne')
  have h₁ := square_corner_bounds_eval_1 (U := fun _ => X.U) (V := fun x _ => V x) h e
  have h₂ := square_corner_bounds_eval_1 (U := fun x _ => V' x) (V := fun _ => X.U) h' e
  simp only [eval_constant_eq_power] at h₁ h₂
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (by simpa using h₁.add h₂) _
    (ENNReal.half_pos hε.ne')] with x hx
  refine le_trans ?_ ((add_le_add he.le hx).trans_eq (ENNReal.add_halves ε))
  exact (add_le_add (M.rel_triangle_1 _ (e.eval X.U) _)
    (M.rel_triangle_1 _ (e.eval X.U) _)).trans_eq (by rw [ContinuousMatrixMaps_1.edist_eq_rel_add_rel]; ring)
theorem inertia_action_of_finite_order (h : ∀ a, M.SquareCornerBounds atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.SquareCornerBounds atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.canonical_sublattice_family.SublatticeShiftAndTailConditions := by
  exact ⟨fun s hs ι _ A => le_of_lattice_product_comparison (X.chain s hs) (X.translate_mem_correspondence s A),
    fun A hA => by simp only [X.canonical_sublattice_eq_pow, neg_neg]; exact X.tendsto_rel_power h h' hA⟩
end PointedSubmoduleFlow

end Ari_102
