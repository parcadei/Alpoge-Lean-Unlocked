module
public import P.TwiceProductLeCube_M49663
public import P.PrimePowerWindowAuxBounds_M89177
public import P.FramePoleHypothesesHold_M87857

@[expose] public section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1

theorem height_one_bound_iterate {G : ℕ → ℕ} (h : polynomial_system_local_height_estimate G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    effective_shafarevich_bound g d (jump_1^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact height_one_bound_of_prime_power_window (h.1.prime_power_window_iterate_jump_1 9) (finite_index_bound_of_frame_poles h frame_pole_hypotheses_hold) hg d

theorem exists_computable_height_one_bound {G : ℕ → ℕ} (hG : Computable G) (h : polynomial_system_local_height_estimate G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → effective_shafarevich_bound g d (A g d) :=
  ⟨fun g d => jump_1^[15] G (g + d), (computable_iterated_faltings_bound hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => height_one_bound_iterate h hg d⟩

end w_arith.scalar_extension_condition_1
