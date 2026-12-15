module
public import P.DerivationCharPowEqZero_M48385
public import P.DerivationCharPowEqZero_M10417

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

theorem pow_pred_add_derivation_ne_zero (hx : valuation_tuple_condition k x) (h : F) :
    x ^ (p - 1) + rat_func_derivation k x h ≠ 0 := by
  intro hsum
  have hneg : x ^ (p - 1) = rat_func_derivation k x (-h) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hsum
  have h1 := field_shift_pow_pred p hx
  rw [hneg, field_shift_derivation p hx] at h1
  exact zero_ne_one h1

theorem exists_pow_of_derivation_eq_zero (hx : valuation_tuple_condition k x) {f : F} (hf : rat_func_derivation k x f = 0) :
    ∃ c : F, f = c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, -⟩ := exists_unique_frobenius_expansion p hx f
  have hD : ∀ i : ℕ, x * rat_func_derivation k x (x ^ i) = (i : F) * x ^ i := by
    intro i
    cases i with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow, rat_func_derivation_self_1 hx, nsmul_eq_mul, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have h_loc_15541 : ∀ n : ℕ, (n : F) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hsum : x * rat_func_derivation k x f = ∑ i : Fin p, (((i : ℕ) : F) * c i) ^ p * x ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, derivation_char_pow_eq_zero p, smul_zero, add_zero, smul_eq_mul,
      mul_left_comm, hD, mul_pow, h_loc_15541]
    ring
  rw [hf, mul_zero] at hsum
  have house_zero_2 : (0 : F) = ∑ i : Fin p, (fun _ : Fin p => (0 : F)) i ^ p * x ^ (i : ℕ) := by
    simp [zero_pow hp.ne_zero]
  have h_loc_16179 := (exists_unique_frobenius_expansion p hx 0).unique hsum house_zero_2
  have hci : ∀ i : Fin p, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have h := congrFun h_loc_16179 i
    have eva_108 : ((i : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    exact (mul_eq_zero.mp h).resolve_left eva_108
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hp.pos⟩]
  · simp
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hci i hi', zero_pow hp.ne_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end w_arith.scalar_extension_condition_1
