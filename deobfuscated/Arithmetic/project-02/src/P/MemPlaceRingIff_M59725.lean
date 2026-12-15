import P.GradedCoefficientSystem_M40050
import P.LieWordBoundOfInjectiveSumElim_M54676

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem derivation_product_eq_mul (f h : F) : exists_finite_valuation_test X f h = f * X.D h := rfl

theorem compatible_lift_add_test {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (f : F) :
    CompatibleReductionLift d (a + exists_finite_valuation_test X f) := fun c => by simp [ha c]

theorem derivation_smul_constant {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (u : k) :
    CompatibleReductionLift (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem divisor_sum_single_apply {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [IsCurveFunctionField k F]

theorem mem_place_ring_iff (cl : Bou_101) {n : ℤ} {E : CartierDivisor k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-E P - n * X.K P) q := by
  rw [Frame.R, cl.algebraic_extension_condition_1]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem local_bound_const_mul_1 (cl : Bou_101) {P : Place_1 k F} {n : ℤ} {f : F} (c : k) (h : P.finrank_le_sum_local_contributions n f) : P.finrank_le_sum_local_contributions n (c • f) := by
  simpa [Algebra.smul_def] using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place cl.field_algebra_condition c) h

theorem derivation_place_condition.add (cl : Bou_101) {a a' : Derivation ℤ F F} {D : Finset (Place_1 k F)} {z : Place_1 k F → F} {N : ℕ}
    (h : derivation_place_condition a D z N) (h' : derivation_place_condition a' D z N) : derivation_place_condition (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.to_add_valuation_1 k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.to_add_valuation_1 k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem derivation_place_condition.smul (cl : Bou_101) {a : Derivation ℤ F F} {D : Finset (Place_1 k F)} {z : Place_1 k F → F} {N : ℕ}
    (h : derivation_place_condition a D z N) (u : k) : derivation_place_condition (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using local_bound_const_mul_1 cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using local_bound_const_mul_1 cl u (h.2 P hP)⟩

theorem local_condition_shift_iff (co : local_expansion_and_residue_laws) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ) (w : F) :
    P.finrank_le_sum_local_contributions (i + X.K P) w ↔ P.finrank_le_sum_local_contributions i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem interpolation_iff_divisor_mem (cl : Bou_101) (co : local_expansion_and_residue_laws) {D : Finset (Place_1 k F)} {z : Place_1 k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) (w : F) :
    derivation_place_condition (exists_finite_valuation_test X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [mem_place_ring_iff cl]
  simp only [divisor_sum_single_apply, derivation_place_condition, derivation_product_eq_mul]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (local_condition_shift_iff co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (local_condition_shift_iff co (P.rec_101 cl.algebraic_extension_condition_3) _ w).2 (h.2 P hP)
  · exact (local_condition_shift_iff co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (local_condition_shift_iff co (P.rec_101 cl.algebraic_extension_condition_3) _ w).1 (by simpa [hP] using h P)

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
