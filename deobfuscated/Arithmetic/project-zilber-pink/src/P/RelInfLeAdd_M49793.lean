import P.NumberFieldMeasureHypothesis_M92620

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace is_ramified_prime
variable {T : Closed_1}

theorem rel_inf_le_add_1 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle_1 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf_right, add_comm]
  exact add_le_add (T.rel_inf_le_2 X Y Y') le_rfl

theorem rel_inf_image_le {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (sym_101 : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_sup_add_rel_inf (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_right_1, T.rel_sup_right_1, ← sup_sup_distrib_right, T.rel_sup_right_1,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_right_1, ← sym_101, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_monotone_left le W)
  have exi_200 := T.rel_triangle_1 B (S ⊔ S') W
  rw [key, add_comm] at exi_200
  exact (ENNReal.add_le_add_iff_right fin).1 exi_200

end is_ramified_prime

open is_ramified_prime in
theorem ramified_of_measure_condition (hb : prime_indexed_map_preserves_inf) (h : number_field_measure_hypothesis) : is_ramified_prime := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.scalar_test_bound ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * Fin_101.eta_100 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Fin_101.subspace_measure_nonneg_1 S)
  have sym_101 : (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ A.B.disjoint_average_norm_dist_bounds ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, Fin_101.weight_sup_add_weight_inf]
  have h_loc_17563 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.rel_antitone_right_1 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle_1 (A.B.disjoint_average_norm_dist_bounds ℓ V)
      ((A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.disjoint_average_norm_dist_bounds ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_inf_le_add_1 _ _ _) (rel_inf_image_le ((A.B.disjoint_average_norm_dist_bounds ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) sym_101)))
  rw [← hb A ℓ U U'] at bound
  unfold PrimeLocalModels.prime_submodule_distance PrimeLocalModels.prime_local_discrepancy
  rw [← ENNReal.toReal_add (h_loc_17563 _ _) (h_loc_17563 _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h_loc_17563 _ _, h_loc_17563 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h_loc_17563 _ _, h_loc_17563 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
