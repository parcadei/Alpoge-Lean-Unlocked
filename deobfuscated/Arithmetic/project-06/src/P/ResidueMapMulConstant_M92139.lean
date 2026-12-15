module
public import P.ExistsSurjectiveResidueMap_M56551
public import P.ValuationExpansionEq_M64776

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem valuation_uniformizer_le_one (P : PadicComplexValuation k F) : P.1 P.u ≤ 1 := by
  rw [P.uniformizer_spec.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem evaluation_algebra_map (P : PadicComplexValuation k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.eval_eq_quadratic_remainder (by simp)

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem valuation_div_uniformizer_le_one (P : PadicComplexValuation k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.uniformizer_spec
  have hpos := (P.valuation_factor_pos_of_finite hy0).2 hy
  rw [← P.valuation_exponent_nonneg, div_eq_mul_inv, ← zpow_neg_one,
    P.valuation_exponent_mul hy0 (zpow_ne_zero _ hu.2.2), P.valuation_exponent_zpow_1, hu.2.1]
  omega

private theorem expansion_tail_integral (P : PadicComplexValuation k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (local_expansion_tail P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact valuation_div_uniformizer_le_one P (P.from_spec_eval_of_is_affine_open ih)

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem local_expansion_tail_add_1 (P : PadicComplexValuation k F) (g : F) (a b : ℕ) :
    local_expansion_tail P g (a + b) = local_expansion_tail P (local_expansion_tail P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [local_expansion_tail, ih]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem local_expansion_tail_zero (P : PadicComplexValuation k F) (n : ℕ) : local_expansion_tail P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (local_expansion_tail P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, evaluation_algebra_map]
    simp

private theorem local_expansion_tail_mul_uniformizer (P : PadicComplexValuation k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    local_expansion_tail P (r * P.u) (n + 1) = local_expansion_tail P r n := by
  have hu := P.uniformizer_spec
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : local_expansion_tail P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.ev_eq_zero_iff_valuation_lt_one hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, local_expansion_tail_add_1, h1]

private theorem local_expansion_tail_add (P : PadicComplexValuation k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : local_expansion_tail P (a + b) n = local_expansion_tail P a n + local_expansion_tail P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (local_expansion_tail P (a + b) n - _) / P.u =
      (local_expansion_tail P a n - _) / P.u + (local_expansion_tail P b n - _) / P.u
    rw [ih, P.ev_add (expansion_tail_integral P ha n) (expansion_tail_integral P hb n),
      map_add]
    ring

private theorem local_expansion_tail_const_mul (P : PadicComplexValuation k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    local_expansion_tail P (algebraMap k F c * a) n = algebraMap k F c * local_expansion_tail P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (local_expansion_tail P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((local_expansion_tail P a n - _) / P.u)
    rw [ih, P.ev_mul_congr (valuation_algebra_map_le_one_3 P c) (expansion_tail_integral P ha n), evaluation_algebra_map,
      map_mul]
    ring

private theorem tail_uniformizer_shift (P : PadicComplexValuation k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    local_expansion_tail P (g * P.u ^ (N + j + 1)) (N + j) = local_expansion_tail P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (valuation_uniformizer_le_one P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, local_expansion_tail_mul_uniformizer P hreg, ih]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem valuation_mul_uniformizer_pow_le_one (P : PadicComplexValuation k F) (g : F) :
    P.1 (g * P.u ^ ((-P.valuation_pow_degree_le_of_total_degree_le g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.uniformizer_spec
  rw [← P.valuation_exponent_nonneg, P.valuation_exponent_mul hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.valuation_exponent_zpow_1,
    hu.2.1]
  omega

private theorem local_value_eq_eval_tail (P : PadicComplexValuation k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    padic_scalar_value P g = P.ev (local_expansion_tail P (g * P.u ^ (M + 1)) M) := by
  have h0 := valuation_mul_uniformizer_pow_le_one P g
  change P.ev (local_expansion_tail P (g * P.u ^ ((-P.valuation_pow_degree_le_of_total_degree_le g).toNat + 1)) ((-P.valuation_pow_degree_le_of_total_degree_le g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.valuation_pow_degree_le_of_total_degree_le g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, tail_uniformizer_shift P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, tail_uniformizer_shift P h0 j]

private theorem pole_order_zero_of_integral (P : PadicComplexValuation k F) {g : F} (hg : P.1 g ≤ 1) :
    padic_scalar_value P g = 0 := by
  have hu := P.uniformizer_spec
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [local_value_eq_eval_tail P hlt.le]
  exact (P.ev_eq_zero_iff_valuation_lt_one hlt.le).2 hlt

theorem residue_factorization_add {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) (h h' : F) :
    exists_surjective_residue_map_1 k x P (h + h') = exists_surjective_residue_map_1 k x P h + exists_surjective_residue_map_1 k x P h' := by
  set D := rat_func_derivation k P.u x
  set M := max (-P.valuation_pow_degree_le_of_total_degree_le (h * D)).toNat (-P.valuation_pow_degree_le_of_total_degree_le (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuation_mul_uniformizer_pow_le_one P (h * D)
    rw [show M + 1 = (-P.valuation_pow_degree_le_of_total_degree_le (h * D)).toNat + 1 + (M - (-P.valuation_pow_degree_le_of_total_degree_le (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (valuation_uniformizer_le_one P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuation_mul_uniformizer_pow_le_one P (h' * D)
    rw [show M + 1 = (-P.valuation_pow_degree_le_of_total_degree_le (h' * D)).toNat + 1 + (M - (-P.valuation_pow_degree_le_of_total_degree_le (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (valuation_uniformizer_le_one P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change padic_scalar_value P ((h + h') * D) = padic_scalar_value P (h * D) + padic_scalar_value P (h' * D)
  rw [local_value_eq_eval_tail P h1, local_value_eq_eval_tail P h2, local_value_eq_eval_tail P h3, e,
    local_expansion_tail_add P h1 h2, P.ev_add (expansion_tail_integral P h1 M)
      (expansion_tail_integral P h2 M)]


theorem residue_map_mul_constant {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) (a : k) (h : F) :
    exists_surjective_residue_map_1 k x P (algebraMap k F a * h) = a * exists_surjective_residue_map_1 k x P h := by
  set D := rat_func_derivation k P.u x
  set M := (-P.valuation_pow_degree_le_of_total_degree_le (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := valuation_mul_uniformizer_pow_le_one P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (valuation_algebra_map_le_one_3 P a) h1
  change padic_scalar_value P (algebraMap k F a * h * D) = a * padic_scalar_value P (h * D)
  rw [local_value_eq_eval_tail P h1, local_value_eq_eval_tail P h2, e, local_expansion_tail_const_mul P a h1,
    P.ev_mul_congr (valuation_algebra_map_le_one_3 P a) (expansion_tail_integral P h1 M), evaluation_algebra_map]


theorem residue_eq_zero_of_derivative_bound {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) {h : F}
    (hh : P.1 (h * rat_func_derivation k P.u x) ≤ 1) : exists_surjective_residue_map_1 k x P h = 0 := by
  exact pole_order_zero_of_integral P hh


theorem residue_uniformizer_zpow (P : PadicComplexValuation k F) (n : ℤ) :
    exists_surjective_residue_map_1 k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.uniformizer_spec
  change padic_scalar_value P (P.u ^ n * rat_func_derivation k P.u P.u) = _
  rw [rat_func_derivation_self_1 (padic_complex_valuation_bound P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have eva_108 : n ≠ -1 := by omega
    simp only [eva_108, ↓reduceIte]
    apply pole_order_zero_of_integral
    rw [← P.valuation_exponent_nonneg, P.valuation_exponent_zpow_1,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [local_value_eq_eval_tail (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), evaluation_algebra_map]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have eva_108 : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [eva_108, ↓reduceIte]
  rw [local_value_eq_eval_tail (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    local_expansion_tail_add_1]
  have h1 : local_expansion_tail P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), evaluation_algebra_map, sub_self, zero_div]
  rw [h1, local_expansion_tail_zero, ← map_zero (algebraMap k F), evaluation_algebra_map]

end IntermediateFieldArithmetic
