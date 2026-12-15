import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.IntegerMatrixCertificateSpec_M43568

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index K

theorem rational_intertwiner_eq_at_base {D : IsHypersurfacePresentation} {R : ℕ} (hs : HeightGrowthBounds D R) :
    PointedDifferentialAlgebra (A 99 R) fun z : complex_coordinate_condition D.n ℝ => z ∈ homogeneous_system_of_integral_extension D.L ∧ N.exists_rational_intertwiner_of_weight_vanishing D z = N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing hs.1
  have : DomainScaleBound (coordinate_row_pairing hs.1) D 0 := ⟨hs⟩
  exact unary_relation_complexity_bound (coordinate_row_pairing hs.1) 99

theorem field_extension_of_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) : number_field_extension_condition_17 (mem_succ_of_bounded_iteration F) := fun D R b hs l => by
  have B : ContainsSpecialLinear_1 (A 99 R) := (coordinate_row_pairing hs.1).definable_vector_combination 99
  have c : smooth_transition_chain_rule ℝ (complex_coordinate_condition D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := exists_bounded_witness_and_card_bound B c (rational_intertwiner_eq_at_base hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ homogeneous_system_of_integral_extension D.L | N.exists_rational_intertwiner_of_weight_vanishing D z = N.exists_rational_intertwiner_of_weight_vanishing D D.y₀}.Finite := finite_scale_index.R.eventually_polynomial_condition D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.generated_subring_le g (n := 12) (by norm_num) R).trans ((J.iterate_le_succ_level g (by norm_num) R).trans l))

end PolynomialMethods.multivariate_polynomial_condition_29
