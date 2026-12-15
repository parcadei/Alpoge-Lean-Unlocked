import P.BoundedAdjointLattice_M66795

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.Ari_102.Pri_101.BoundedLatticePairs.box_parametrization_principle.bounded_adjoint_lattice_of_intertwining {v : Option T.V} {x : BoundedLatticePairs (residue_space T)}
    (hx : x.box_parametrization_principle (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T v a)) :
    x.box_parametrization_principle (residue_space.BoundedAdjointLattice T m) :=
  hx.mono fun _ h => h.1

theorem AlmostSuperadditiveObservable.slope_eval_lower_bound (L : AlmostSuperadditiveObservable T s m dp w ε) (v : Option T.V)
    (x : BoundedLatticePairs (residue_space T))
    (hx : x.box_parametrization_principle (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T v a))
    (hw : matrix_list_prod_bound x ≤ w) :
    -((3 * (matrix_list_prod_bound x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.matrix_eq_zero v a hx.1 hx.2
    simp only [matrix_list_prod_bound, BoundedLatticePairs.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : matrix_list_prod_bound x + matrix_list_prod_bound y ≤ w := hw
    have := L.height_bound_of_mul_le v (x ⊓ y) ⟨hx.bounded_adjoint_lattice_of_intertwining, hy.bounded_adjoint_lattice_of_intertwining⟩ hw'
    have := L.matrix_bound_eq v x y
    have := L.lower_bound_eq x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [matrix_list_prod_bound, BoundedLatticePairs.eval, BoundedLatticePairs.eval_inf] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : matrix_list_prod_bound x + matrix_list_prod_bound y ≤ w := hw
    have := L.height_bound_of_mul_le v (x ⊔ y) ⟨hx.bounded_adjoint_lattice_of_intertwining, hy.bounded_adjoint_lattice_of_intertwining⟩ hw'
    have := L.matrix_bound_eq v x y
    have := L.lower_bound_eq x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [matrix_list_prod_bound, BoundedLatticePairs.eval, BoundedLatticePairs.eval_sup] at *
    push_cast
    linarith

theorem AlmostSuperadditiveObservable.bounded_frame_approximation_principle (L : AlmostSuperadditiveObservable T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : BoundedLatticePairs (residue_space T))
    (hx : x.box_parametrization_principle (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T v a))
    (hx' : x'.box_parametrization_principle (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T v a))
    (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ w) :
    L.input_output_data (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.height_bound_of_mul_le v (x ⊔ x') ⟨hx.bounded_adjoint_lattice_of_intertwining, hx'.bounded_adjoint_lattice_of_intertwining⟩ hw
  have hinf := L.height_bound_of_mul_le v (x ⊓ x') ⟨hx.bounded_adjoint_lattice_of_intertwining, hx'.bounded_adjoint_lattice_of_intertwining⟩ hw
  have := L.matrix_bound_eq v x x'
  have := L.slope_eval_lower_bound v x hx (by omega)
  have := L.slope_eval_lower_bound v x' hx' (by omega)
  have : ((matrix_list_prod_bound x : ℝ) + matrix_list_prod_bound x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf] at hsup hinf
  nlinarith

end ExplicitBounds_1.determinant_system_condition
