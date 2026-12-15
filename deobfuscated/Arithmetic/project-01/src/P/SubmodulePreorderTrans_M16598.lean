import P.LocalPrimeConditionOfGluing_M54798

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace word_point_eq_of_residue_preorder

theorem submodule_preorder_trans {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : prime_residue_space_3 p} (huv : u.SubmodulePreorder n v)
    (hvw : v.SubmodulePreorder n w) : u.SubmodulePreorder n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end word_point_eq_of_residue_preorder

theorem prime_set_bound_holds : word_point_eq_of_residue_preorder := by
  intro h_loc_23776 h_arg_3048 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_arg_3048 p m w hw
  exact (h_loc_23776 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (word_point_eq_of_residue_preorder.submodule_preorder_trans huw hc))

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
