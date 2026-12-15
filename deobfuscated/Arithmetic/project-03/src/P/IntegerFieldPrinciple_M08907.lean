module

public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

open Polynomial

variable {F : Type} [Field F]

private noncomputable def sequence_endomorphism : Module.End F (ℕ → F) :=
  LinearMap.funLeft F F fun k : ℕ => k + 1

private theorem shift_pow_apply_1 (n : ℕ) (s : ℕ → F) (k : ℕ) :
    ((sequence_endomorphism : Module.End F (ℕ → F)) ^ n) s k = s (k + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [sequence_endomorphism, LinearMap.funLeft_apply, add_assoc]

private def indexed_power_sequence (a : F) (j : ℕ) : ℕ → F := fun k => (k : F) ^ j * a ^ k

private theorem shift_binomial_sequence (a : F) (j : ℕ) :
    aeval (sequence_endomorphism : Module.End F (ℕ → F)) (X - C a) (indexed_power_sequence a j) =
      ∑ i ∈ Finset.range j, (a * (j.choose i : F)) • indexed_power_sequence a i := by
  funext k
  have h1 := shift_pow_apply_1 (F := F) 1 (indexed_power_sequence a j) k
  rw [pow_one] at h1
  simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_apply]
  have hsum : ∑ i ∈ Finset.range j, a * (j.choose i : F) * indexed_power_sequence a i k =
      a ^ (k + 1) * ∑ i ∈ Finset.range j, (k : F) ^ i * (j.choose i : F) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [indexed_power_sequence]
    ring
  rw [hsum]
  simp only [indexed_power_sequence, Nat.cast_add, Nat.cast_one]
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
  simp only [one_pow, mul_one, Nat.cast_one]
  ring

private theorem shift_sub_pow_annihilates (a : F) (m : ℕ) :
    ∀ j < m, aeval (sequence_endomorphism : Module.End F (ℕ → F)) ((X - C a) ^ m) (indexed_power_sequence a j) = 0 := by
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro j hj
    rw [pow_succ, map_mul, Module.End.mul_apply, shift_binomial_sequence, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, ih i (by simp at hi; omega), smul_zero]

private theorem recurrence_of_shift_annihilation (N : ℕ) (c : Fin N → ℤ) (s : ℕ → F)
    (h : aeval (sequence_endomorphism : Module.End F (ℕ → F))
      ((recurrence_polynomial N c).map (Int.castRingHom F)) s = 0) : satisfies_linear_recurrence N c s := by
  intro k
  have hk := congrFun h k
  simp only [recurrence_polynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_sub, map_pow, aeval_X,
    map_sum, map_mul, aeval_C, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hk
  simp only [eq_intCast, shift_pow_apply_1, sub_eq_zero] at hk
  exact hk

theorem integer_field_principle : recurrence_of_characteristic_root_multiplicity := by
  intro F _ N c a m _ hdvd j hj
  obtain ⟨g, hg⟩ := hdvd
  apply recurrence_of_shift_annihilation
  rw [hg, mul_comm, map_mul, Module.End.mul_apply]
  rw [show (fun k : ℕ => (k : F) ^ j * a ^ k) = indexed_power_sequence a j from rfl,
    shift_sub_pow_annihilates a m j hj, map_zero]

end w_arith.Roth_1.Subspace_1
