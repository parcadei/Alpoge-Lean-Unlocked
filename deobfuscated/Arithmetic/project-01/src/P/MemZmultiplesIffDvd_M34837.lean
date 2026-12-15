import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.NsmulMemAdjointRepresentation_M72952
import P.WittCoordinateLift_M77920
import P.AdmissibleSubobjectAction_M57335

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K

def dvd_four_mul_digit_differences (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem mem_zmultiples_iff_dvd {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff tendsto_inv_pow_at_top_zero, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem mem_adjoint_iff_list_condition {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (exists_coordinate_slice_degree_lt_three ((reindex_sigma_of_admissible g r).symm b) - exists_coordinate_slice_degree_lt_three ((reindex_sigma_of_admissible g r).symm a)) ∈ NondegenerateAdjointRepresentation (Fin g) ↔ dvd_four_mul_digit_differences g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (mem_zmultiples_iff_dvd (((reindex_sigma_of_admissible g r).symm b).1 i) (((reindex_sigma_of_admissible g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (mem_zmultiples_iff_dvd (((reindex_sigma_of_admissible g r).symm b).2 i) (((reindex_sigma_of_admissible g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem computable_coordinate_relation : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => dvd_four_mul_digit_differences x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold dvd_four_mul_digit_differences
  refine val_166.computable_pred_forall_mem_list ?_ (by fun_prop)
  exact val_166.eventually_mono (val_166.computable_pred_dvd (by fun_prop) (by fun_prop)) (val_166.computable_pred_dvd (by fun_prop) (by fun_prop))

end finite_place_sum.K

end
