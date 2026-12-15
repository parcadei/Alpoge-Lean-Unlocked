import P.ResidueChangeOfVariable_M31810

section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace ExplicitBounds_1.plane_coordinate_type

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

private theorem le_exp_neg_one_of_lt_one_2 {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem valuation_sub_residue_log_deriv_le_one (P : PadicComplexValuation k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (rat_func_derivation k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.uniformizer_spec.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have h_loc_5773 : P.valuation_pow_degree_le_of_total_degree_le r = 2 := by
    rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := rat_func_derivation k P.u r with h_arg_4937
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := valuation_derivative_le P hr0
    rw [h_loc_5773] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have transformed_vector_eigenvalue : rat_func_derivation k P.u f = 1 + s := by
    rw [hfu, map_add, rat_func_derivation_self_1 (padic_complex_valuation_bound P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (rat_func_derivation k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [transformed_vector_eigenvalue]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := le_exp_neg_one_of_lt_one_2 (P.from_spec_eval_of_is_affine_open hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact valuation_algebra_map_le_one_3 P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem valuation_smul_log_deriv_le_one (P : PadicComplexValuation k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (rat_func_derivation k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (valuation_algebra_map_le_one_3 P a) (valuation_derivation_le_one P hf.le)

theorem exists_log_derivative_approximation {w : F} (hw : valuation_tuple_condition k w) (S : Finset (PadicComplexValuation k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * rat_func_derivation k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : PadicComplexValuation k F → F) (a : PadicComplexValuation k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (rat_func_derivation k w (f Q) / f Q)) * rat_func_derivation k P.u
          w) ≤ 1 := by
  classical
  have h_loc_7358 : ∀ Q : PadicComplexValuation k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f h_mem_1557 hfP using h_loc_7358
  have h_ne_67 : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have wed_100 := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [wed_100, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have wed_100 := h_mem_1557 Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.uniformizer_spec.1] at wed_100
    have := congrArg WithZero.log wed_100
    simp at this
  refine ⟨f, fun Q => Q.ev (h * rat_func_derivation k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have h_loc_5629 : ∀ Q, algebraMap k F (Q.ev (h * rat_func_derivation k Q.u w * Q.u)) * (rat_func_derivation k w (f Q) / f Q) *
      rat_func_derivation k P.u w = algebraMap k F (Q.ev (h * rat_func_derivation k Q.u w * Q.u)) *
        (rat_func_derivation k P.u (f Q) / f Q) := fun Q => by
    rw [rat_func_derivation_chain_rule (padic_complex_valuation_bound P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => h_loc_5629 Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (valuation_sub_residue_log_deriv_le_one P (hh P hP) (h_mem_1557 P hP))
    (P.1.map_sum_le fun Q hQ => valuation_smul_log_deriv_le_one P _
      (h_ne_67 Q P hP (Finset.ne_of_mem_erase hQ).symm))

end ExplicitBounds_1.plane_coordinate_type
