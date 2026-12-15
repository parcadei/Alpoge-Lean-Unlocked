import P.AssemblePadicTermsAppend_M84916
import P.MatrixBoundsOfEntrywiseApprox_M33362
import P.IntegralGeneratorModPrime_M48404
import P.ExistsTranslateDistSq_M62620
import P.EventuallyTransferToAlgClosedFields_M00731
import P.ReindexMul_M78471
import P.ExistsSurjectiveResidueMap_M01397
import P.LiftedBasisScaleColumn_M14970
import P.FinitePolynomialSystemEstimate_M12490
import P.ExistsSurjectiveResidueMap_M78430
import P.IndexedWeightNeZero_M34024
import P.IndexedWeightNeZero_M11907
import P.TranslatedFrame_M71539
import P.LiftedFieldBasisOne_M19389
import P.LiftedFieldBasisOne_M97292
import P.LiftedFieldBasisOne_M82011
import P.DistLeOfApproxMinimizers_M41287
import P.LiftedBasisOfIsUnitDet_M43590
import P.LeSpanUniqueBoundedVectors_M04258
import P.ExistsIndependentSubfamilySpanEq_M85496
import P.BoundedFamilyComparison_M71807
import P.SubmodulePreorder_M60356

namespace w_arith.AllDegreesForm_1
open ExactFibreBounds ExactFibreBounds.discriminant_error_bound

theorem prime_residue_condition_is_valid : congruence_lines_of_padic_word_evaluation :=
  prime_bound_of_digit_estimates prime_set_condition_holds prime_finset_condition_holds_4 square_corner_bound prime_finset_condition_holds_5 prime_list_of_finset_holds prime_set_bound_holds finite_prime_bound_holds_1 prime_subset_condition_holds
      prime_submodule_criterion_2
    finite_prime_bound_holds prime_power_submodule_criterion prime_finset_estimate_holds prime_residue_finiteness

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open ExactFibreBounds ExactFibreBounds.discriminant_error_bound

theorem residue_subgroup_condition_holds : residue_subgroup_condition :=
  prime_residue_conditions_combined prime_submodule_residue prime_residue_estimate_holds prime_residue_constraint_holds prime_congruence_condition_holds weighted_chart_criterion prime_bound_holds_3
      (residue_fiber_error_bound prime_set_condition_holds)
    residue_span_estimate_holds prime_residue_relation_holds prime_congruence prime_residue_compatibility_holds prime_residue_action_preserves_weight_condition prime_residue_bound_holds_1

end w_arith.AllDegreesForm_1

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1

theorem prime_modular_property : local_index_witness_of_congruence_lines :=
  prime_polynomial_system_estimate prime_modular_system_property prime_power_criterion modular_residue_property_1 finite_modular_property modular_matrix_estimate_1 residue_matrix_condition_holds_6 prime_residue_condition_holds_8
      residue_matrix_estimate prime_congruence_property
    prime_residue_bound_holds_2 prime_congruence_estimate modular_prime_property congruence_at_prime prime_congruence prime_matrix_residue_theorem

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

namespace w_arith.AllDegreesForm_1

theorem prime_modular_condition_holds : prime_congruence_condition_2 :=
  ExactFibreBounds.Fra_100.prime_residue_of_matrix_bounds ExactFibreBounds.Fra_100.translated_frame_mul_holds ExactFibreBounds.Fra_100.finite_matrix_condition_valid
    ExactFibreBounds.Fra_100.modular_matrix_estimate ExactFibreBounds.Fra_100.finite_matrix_condition_holds_2
        ExactFibreBounds.Fra_100.finite_matrix_bound_holds

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open ExactFibreBounds.Fra_100

theorem modular_compatibility_holds : modular_compatibility :=
  modular_compatibility_of_rank residue_matrix_condition_holds_3 modular_matrix_bound_holds residue_matrix_relation_holds arithmetic_elimination_holds residue_matrix_criterion modular_matrix_criterion_aux modular_matrix_condition_holds_8
      modular_matrix_bound_holds_1 residue_matrix_condition_holds_2
    residue_matrix_condition_holds_7 modular_rank_estimate

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open ExactFibreBounds ExactFibreBounds.Fra_100

theorem prime_residue_property_holds : modular_prime_condition_1 :=
  modular_transfer_of_reduction prime_set_condition_holds prime_residue_holds residue_entropy_distance_bound existence_condition_holds_2 modular_transfer_finite

end w_arith.AllDegreesForm_1

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace ResidueLinearMap
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

theorem uniformization_linear_combination {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    siegel_uniformization_1 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem lifted_field_basis_one : IntegralDifferentialBasis (1 : Matrix Unit Unit (witt_vector_ring p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

theorem unit_label_weight_identity (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : witt_vector_ring p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d int_109 (uniformization_linear_combination int_109 L ha) lifted_field_basis_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (uniformization_linear_combination int_109 L ha)] at h
  rw [h]
  rfl

end Rule

theorem eq_of_square_corner_bounds_1 (lim : prime_measure_square_corner_bounds) {M : Fin_101.{0} (padic_matrix_set_transform p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : filtration_converges_at_prime p x y) (hx' : filtration_converges_at_prime p x' y')
    (mab_100 : ∃ C : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := mab_100
  obtain ⟨c', hc'⟩ := hx'
  have hy' : filtration_converges_at_prime p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end ResidueLinearMap

end w_arith.AllDegreesForm_1

end

end
