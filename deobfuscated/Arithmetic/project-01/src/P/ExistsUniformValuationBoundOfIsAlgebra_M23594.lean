import P.FiniteRelationWitnesses_M99403

set_option autoImplicit false

namespace SmoothHypersurfaces_1.EffectiveForm_1
namespace uniformized_torsion_subgroup

theorem exists_uniform_valuation_bound_of_is_algebraic : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem factorial_mem_prime_of_log_norm_bound : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n ih : ℕ => (n + 1) * ih) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((n + 1) * ·) ih).trans (Nat.factorial_succ n).symm

end uniformized_torsion_subgroup

theorem matrix_submodule_of_algebra_and_matrix : primrec_computable_arithmetic_closure := fun _ _ =>
  ⟨fun hf hg => ⟨Primrec.nat_add.comp hf hg, Primrec.nat_mul.comp hf hg, uniformized_torsion_subgroup.exists_uniform_valuation_bound_of_is_algebraic.comp hf hg, uniformized_torsion_subgroup.factorial_mem_prime_of_log_norm_bound.comp hf⟩,
    fun hf hg => ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg, uniformized_torsion_subgroup.exists_uniform_valuation_bound_of_is_algebraic.to_comp.comp hf hg,
      uniformized_torsion_subgroup.factorial_mem_prime_of_log_norm_bound.to_comp.comp hf⟩⟩

end SmoothHypersurfaces_1.EffectiveForm_1
