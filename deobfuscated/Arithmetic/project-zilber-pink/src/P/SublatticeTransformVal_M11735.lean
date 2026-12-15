module
public import P.AddMulMulLePow_M63571

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_99 : SubmoduleRankComparison T ω f} {B : PairedPrincipalPartBases T ω f}
  {κ : Type} [Fintype κ]

theorem transform_add (s t : ℝ) {A : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B κ) :
    add_mul_mul_le_pow h_ne_99 (s + t) A = add_mul_mul_le_pow h_ne_99 s (add_mul_mul_le_pow h_ne_99 t A) := by
  apply (h_ne_99.J κ).injective
  rw [submodule_invariant_scale hA, submodule_invariant_scale (scaled_matrix_mem hA t), submodule_invariant_scale hA, Closed_1.matrix_pow_prod_add_single _ _ hA.1]

theorem sublattice_shift_zero {A : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B κ) : add_mul_mul_le_pow h_ne_99 0 A = A := by
  apply (h_ne_99.J κ).injective
  rw [submodule_invariant_scale hA, Closed_1.zero_stage_eq_self hA.1]

theorem coordinate_transform_le_iff (r : ℝ) {A A' : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B κ) (hA' : A' ∈ coordinate_sublattice_2 h_ne_99 B κ) :
    add_mul_mul_le_pow h_ne_99 r A ≤ add_mul_mul_le_pow h_ne_99 r A' ↔ A ≤ A' := by
  rw [← (h_ne_99.J κ).le_iff_le, submodule_invariant_scale hA, submodule_invariant_scale hA', Closed_1.transform_le_transform_iff _ hA.1 hA'.1, (h_ne_99.J κ).le_iff_le]

theorem relative_power_ne_top (r : ℝ) : T.rel (B.u κ) (T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).rel_transform_eq hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ) := by
      have e : B.u κ = T.exists_uniform_valuation_bound_of_is_algebraic (-r) (T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ)) := by
        rw [← Closed_1.matrix_pow_prod_add_single _ _ B.mem_adjoin_and_derivation, neg_add_cancel, Closed_1.zero_stage_eq_self B.mem_adjoin_and_derivation]
      calc B.u κ = T.exists_uniform_valuation_bound_of_is_algebraic (-r) (T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ)) := e
        _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ) := T.ackermann_iterate_bound (-r) (by linarith) _ (T.iterate_mem_ratio_closure r _ B.mem_adjoin_and_derivation)
    rw [T.ree_100 hle]
    exact ENNReal.zero_ne_top

theorem sublattice_shift_mem {A : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_1 h_ne_99 B κ) (r : ℝ) : add_mul_mul_le_pow h_ne_99 r A ∈ coordinate_sublattice_1 h_ne_99 B κ := by
  refine ⟨scaled_matrix_mem hA.1 r, ?_⟩
  rw [submodule_invariant_scale hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨relative_power_ne_top r, ?_⟩)
    (T.rel_triangle_1 _ (T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ)) _)
  rw [Closed_1.rel_transform_eq r B.mem_adjoin_and_derivation hA.1.1]
  exact hA.2

variable (h_ne_99 B) in
def coordinate_sublattice_order_iso (s : ℝ) (κ : Type) [Fintype κ] : coordinate_sublattice_1 h_ne_99 B κ ≃o coordinate_sublattice_1 h_ne_99 B κ where
  toFun A := ⟨add_mul_mul_le_pow h_ne_99 (-s) A.1, sublattice_shift_mem A.2 _⟩
  invFun A := ⟨add_mul_mul_le_pow h_ne_99 s A.1, sublattice_shift_mem A.2 _⟩
  left_inv A := Subtype.ext (by
    change add_mul_mul_le_pow h_ne_99 s (add_mul_mul_le_pow h_ne_99 (-s) A.1) = A.1
    rw [← transform_add _ _ A.2.1, add_neg_cancel, sublattice_shift_zero A.2.1])
  right_inv A := Subtype.ext (by
    change add_mul_mul_le_pow h_ne_99 (-s) (add_mul_mul_le_pow h_ne_99 s A.1) = A.1
    rw [← transform_add _ _ A.2.1, neg_add_cancel, sublattice_shift_zero A.2.1])
  map_rel_iff' {A A'} := by
    change add_mul_mul_le_pow h_ne_99 (-s) A.1 ≤ add_mul_mul_le_pow h_ne_99 (-s) A'.1 ↔ A.1 ≤ A'.1
    exact coordinate_transform_le_iff _ A.2.1 A'.2.1

theorem sublattice_transform_val (s : ℝ) (A : coordinate_sublattice_1 h_ne_99 B κ) : (coordinate_sublattice_order_iso h_ne_99 B s κ A).1 = add_mul_mul_le_pow h_ne_99 (-s) A.1 := rfl

end SubmoduleMeasure

end com_125.Field
