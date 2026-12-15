import P.ModelLiftingPrinciples_M78841
import P.HeightOneBoundIterate_M46729
import P.ComputableSumRange_M44315
import P.PushoutPolynomialRepresentation_M27680
import P.IterateJumpLeAck_M17739

namespace w_arith.NatBounds.NumberFieldFinset_2

open w_arith.V.EffectiveForm_1

def genus_degree_bound (g d : ℕ) : ℕ := jump_1^[15] (jump_1^[8] (baseBound_1 E.constantZero_1 blockSize_1)) (g + d)

theorem height_one_bound_explicit {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    w_arith.scalar_extension_condition_1.effective_shafarevich_bound g d (genus_degree_bound g d : ℕ) :=
  w_arith.scalar_extension_condition_1.height_one_bound_iterate w_arith.scalar_extension_condition_1.EffectiveForm_1.polynomial_bound_of_iterated_jump.scalar_extension_of_polynomial_bound hg d

theorem computable_number_field_finset : Computable₂ genus_degree_bound :=
  (w_arith.scalar_extension_condition_1.computable_iterated_faltings_bound (w_arith.scalar_extension_condition_1.computable_iterated_faltings_bound w_arith.scalar_extension_condition_1.EffectiveForm_1.computable_base_bound 8) 15).comp
    Primrec.nat_add.to_comp

theorem exists_computable_height_one_bound :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → w_arith.scalar_extension_condition_1.effective_shafarevich_bound g d (A g d) :=
  ⟨genus_degree_bound, computable_number_field_finset, fun _ d hg => height_one_bound_explicit hg d⟩

theorem scalar_extension_integral_lattice_condition : w_arith.scalar_extension_condition_1.integral_lattice_condition :=
  w_arith.scalar_extension_condition_1.height_one_of_polynomial_bound w_arith.scalar_extension_condition_1.EffectiveForm_1.scalar_extension_polynomial_condition

theorem effective_shafarevich_bound_ackermann {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : w_arith.scalar_extension_condition_1.effective_shafarevich_bound g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := height_one_bound_explicit hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (w_arith.scalar_extension_condition_1.EffectiveForm_1.iterate_jump_le_ack_3 (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end w_arith.NatBounds.NumberFieldFinset_2
