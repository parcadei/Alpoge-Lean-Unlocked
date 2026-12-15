import Mathlib
import P.DualDerivationBasis_M66537

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace

open Polynomial IsLocalRing

section h_arg_14265
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

theorem valuation_sub_le_max (a b : ℂ) : v.ν (a - b) ≤ max (v.ν a) (v.ν b) := by
  have := v.nonarchimedean_sum_le_one_mul a (-b)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at this

theorem valuation_add_eq_right_of_lt {a b : ℂ} (h : v.ν a < v.ν b) : v.ν (a + b) = v.ν b := by
  apply le_antisymm
  · exact (v.nonarchimedean_sum_le_one_mul a b).trans (max_le h.le le_rfl)
  · have h1 := valuation_sub_le_max v (a + b) a
    rw [add_sub_cancel_left] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)

theorem valuation_eq_of_sub_lt {a b : ℂ} (h : v.ν (a - b) < v.ν a) : v.ν b = v.ν a := by
  have e : b = -(a - b) + a := by ring
  rw [e, valuation_add_eq_right_of_lt v (by rwa [AbsoluteValue.map_neg])]

include v in
theorem residue_prime : p.Prime := v.hp.1

include v in
theorem prime_cast_pos_1 : (0 : ℝ) < p := by exact_mod_cast (residue_prime v).pos

include v in
theorem one_lt_prime_real_2 : (1 : ℝ) < p := by exact_mod_cast (residue_prime v).one_lt

theorem valuation_nat_le_one_1 (n : ℕ) : v.ν n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ih (by rw [AbsoluteValue.map_one]))

theorem valuation_int_le_one_4 (n : ℤ) : v.ν n ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast valuation_nat_le_one_1 v m
  · push_cast; rw [AbsoluteValue.map_neg]; exact valuation_nat_le_one_1 v m

def valuation_subring : Subring ℂ where
  carrier := {x | v.ν x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ha hb => (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ha hb)
  neg_mem' := fun ha => by simpa using ha
  mul_mem' := fun {a b} ha hb => by
    show v.ν (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one₀ ha (by positivity) hb

theorem valuation_root_of_unity {ζ : ℂ} {j : ℕ} (hj : j ≠ 0) (h : ζ ^ j = 1) : v.ν ζ = 1 := by
  have : v.ν ζ ^ j = 1 := by rw [← map_pow, h, AbsoluteValue.map_one]
  exact (pow_eq_one_iff_of_nonneg (by positivity) hj).1 this

abbrev prime_complex_locus (p : ℕ) : Set ℂ := {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}

theorem valuation_prime_root_eq_one {ζ : ℂ} (h : ζ ∈ prime_complex_locus p) : v.ν ζ = 1 := by
  obtain ⟨j, hj, hz⟩ := h
  refine valuation_root_of_unity v ?_ hz
  rintro rfl
  exact (residue_prime v).one_lt.ne' (by simpa using hj)

theorem valuation_closure_le_one {x : ℂ} (hx : x ∈ Subring.closure (prime_complex_locus p)) : v.ν x ≤ 1 := by
  have : Subring.closure (prime_complex_locus p) ≤ valuation_subring v := Subring.closure_le.2 fun ζ h => by
    show v.ν ζ ≤ 1
    rw [valuation_prime_root_eq_one v h]
  exact this hx

theorem pow_iterate_eq_self {Q : Type} [CommRing Q] {a : Q} {q : ℕ} (h : a ^ q = a) : ∀ k, a ^ (q ^ k) = a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

include v in
theorem exists_frobenius_period_1 {ζ : ℂ} (h : ζ ∈ prime_complex_locus p) : ∃ f, 1 ≤ f ∧ ζ ^ (p ^ f) = ζ := by
  obtain ⟨j, hj, hz⟩ := h
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (residue_prime v).one_lt.ne' (by simpa using hj)
  refine ⟨j.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero hj0), ?_⟩
  have hm : p ^ j.totient ≡ 1 [MOD j] := Nat.ModEq.pow_totient hj.symm
  have key : ∀ n, ζ ^ n = ζ ^ (n % j) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n j, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [key, hm, ← key, pow_one]

end h_arg_14265

section h_arg_5721
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

include v in
theorem prime_mem_nonunits : ((p : Subring.closure (prime_complex_locus p))) ∈ nonunits (Subring.closure (prime_complex_locus p)) := by
  intro hu
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have h3 : (u : ℂ) * p = 1 := by simpa using congrArg Subtype.val hu
  have h4 := congrArg v.ν h3
  rw [map_mul, v.hp.2, AbsoluteValue.map_one] at h4
  have h1 : v.ν u ≤ 1 := valuation_closure_le_one v u.2
  have hp := one_lt_prime_real_2 v
  have : v.ν u * (p : ℝ)⁻¹ < 1 := by
    calc v.ν u * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp
  linarith

include v in
theorem exists_frobenius_congruence (x : ℂ) (hx : x ∈ Subring.closure (prime_complex_locus p)) :
    ∃ f, 1 ≤ f ∧ ∃ z ∈ Subring.closure (prime_complex_locus p), x ^ (p ^ f) - x = p * z := by
  haveI : Fact p.Prime := ⟨residue_prime v⟩
  have hp0 : p ≠ 0 := (residue_prime v).ne_zero
  haveI := CharP.quotient (Subring.closure (prime_complex_locus p)) p (prime_mem_nonunits v)
  let π := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Subring.closure (prime_complex_locus p))})
  have it : ∀ {c : Subring.closure (prime_complex_locus p) ⧸ Ideal.span {((p : ℕ) : Subring.closure (prime_complex_locus p))}} {f g : ℕ},
      c ^ (p ^ f) = c → c ^ (p ^ (f * g)) = c := fun h => by rw [pow_mul]; exact pow_iterate_eq_self h _
  have key : ∀ y (hy : y ∈ Subring.closure (prime_complex_locus p)), ∃ f, 1 ≤ f ∧ π ⟨y, hy⟩ ^ (p ^ f) = π ⟨y, hy⟩ := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem ζ hζ =>
      obtain ⟨f, hf, h⟩ := exists_frobenius_period_1 v hζ
      exact ⟨f, hf, by rw [← map_pow]; congr 1; exact Subtype.ext (by simpa using h)⟩
    | zero => exact ⟨1, le_rfl, by show π 0 ^ (p ^ 1) = π 0; rw [map_zero, zero_pow (pow_ne_zero _ hp0)]⟩
    | one => exact ⟨1, le_rfl, by show π 1 ^ (p ^ 1) = π 1; rw [map_one, one_pow]⟩
    | add a b ha hb iha ihb =>
      obtain ⟨f, hf, h1⟩ := iha
      obtain ⟨g, hg, h2⟩ := ihb
      refine ⟨f * g, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      show π (⟨a, ha⟩ + ⟨b, hb⟩) ^ _ = π (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, add_pow_char_pow, it h1, mul_comm, it h2]
    | neg a ha ih =>
      obtain ⟨f, hf, h⟩ := ih
      refine ⟨f, hf, ?_⟩
      show π (-⟨a, ha⟩) ^ _ = π (-⟨a, ha⟩)
      rw [map_neg, neg_eq_zero_sub, sub_pow_char_pow, h, zero_pow (pow_ne_zero _ hp0)]
    | mul a b ha hb iha ihb =>
      obtain ⟨f, hf, h1⟩ := iha
      obtain ⟨g, hg, h2⟩ := ihb
      refine ⟨f * g, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      show π (⟨a, ha⟩ * ⟨b, hb⟩) ^ _ = π (⟨a, ha⟩ * ⟨b, hb⟩)
      rw [map_mul, mul_pow, it h1, mul_comm f g, it h2]
  obtain ⟨f, hf, h⟩ := key x hx
  have h0 : π (⟨x, hx⟩ ^ (p ^ f) - ⟨x, hx⟩) = 0 := by rw [map_sub, map_pow, h, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  refine ⟨f, hf, z, z.2, ?_⟩
  have := congrArg Subtype.val hz
  push_cast at this
  linear_combination -this

theorem valuation_eq_inv_pow_of_lt (N : ℕ) : ∀ x ∈ Subring.closure (prime_complex_locus p), ((p : ℝ)⁻¹) ^ N < v.ν x →
    ∃ k : ℕ, v.ν x = ((p : ℝ)⁻¹) ^ k := by
  induction N with
  | zero =>
    intro x hx h
    rw [pow_zero] at h
    exact absurd (valuation_closure_le_one v hx) (not_le.2 h)
  | succ N ih =>
    intro x hx h
    rcases (valuation_closure_le_one v hx).lt_or_eq with hlt | heq
    · obtain ⟨f, hf, z, hz, he⟩ := exists_frobenius_congruence v x hx
      have hp1 := one_lt_prime_real_2 v
      have hpp := prime_cast_pos_1 v
      have hpos : 0 < v.ν x := lt_of_le_of_lt (by positivity) h
      have hq : 1 < p ^ f := lt_of_lt_of_le (residue_prime v).one_lt (Nat.le_self_pow (by omega) p)
      have h_loc_18716 : v.ν (x ^ (p ^ f)) < v.ν (-x) := by
        rw [map_pow, AbsoluteValue.map_neg]; exact pow_lt_self_of_lt_one₀ hpos hlt hq
      have h1 : v.ν (x ^ (p ^ f) - x) = v.ν x := by
        rw [sub_eq_add_neg, valuation_add_eq_right_of_lt v h_loc_18716, AbsoluteValue.map_neg]
      rw [he, map_mul, v.hp.2] at h1
      have hz' : v.ν z = p * v.ν x := by rw [← h1]; field_simp
      have h_loc_12698 : ((p : ℝ)⁻¹) ^ N < v.ν z := by
        rw [hz']
        calc ((p : ℝ)⁻¹) ^ N = p * ((p : ℝ)⁻¹) ^ (N + 1) := by rw [pow_succ]; field_simp
          _ < p * v.ν x := by gcongr
      obtain ⟨k, hk⟩ := ih z hz h_loc_12698
      exact ⟨k + 1, by rw [← h1, hk, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [heq, pow_zero]⟩

theorem valuation_eq_inv_prime_pow_of_mem_closure (x : ℂ) (hx : x ∈ Subring.closure (prime_complex_locus p)) (h0 : x ≠ 0) :
    ∃ k : ℕ, v.ν x = ((p : ℝ)⁻¹) ^ k := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (v.ν.pos h0) (inv_lt_one_of_one_lt₀ (one_lt_prime_real_2 v))
  exact valuation_eq_inv_pow_of_lt v N x hx hN

theorem valuation_eq_zpow (x : ℂ) (hx : x ∈ Subfield.closure (prime_complex_locus p)) (h0 : x ≠ 0) :
    ∃ k : ℤ, v.ν x = (p : ℝ) ^ k := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at h0
  have h_loc_8439 : z ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨a, ha⟩ := valuation_eq_inv_prime_pow_of_mem_closure v y hy hy0
  obtain ⟨b, hb⟩ := valuation_eq_inv_prime_pow_of_mem_closure v z hz h_loc_8439
  refine ⟨(b : ℤ) - a, ?_⟩
  rw [map_div₀, ha, hb, zpow_sub₀ (prime_cast_pos_1 v).ne', zpow_natCast, zpow_natCast, inv_pow, inv_pow, inv_div_inv]

end h_arg_5721

section power_series_valuation_extension_principle
variable {p : ℕ} (e : Loc p)

theorem valuation_eq_prime_zpow_1 (x : ℂ) (hx : x ∈ e.K) (h0 : x ≠ 0) : ∃ k : ℤ, e.v.ν x = (p : ℝ) ^ k := by
  obtain ⟨b, hb, hxb⟩ := (e.hK.2 x).1 hx (e.v.ν x) (e.v.ν.pos h0)
  have := valuation_eq_of_sub_lt e.v hxb
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at this
    exact h0 ((AbsoluteValue.eq_zero _).1 this.symm)
  obtain ⟨k, hk⟩ := valuation_eq_zpow e.v b hb analytic_polynomial_condition_of_special_linear
  exact ⟨k, by rw [← this, hk]⟩

theorem valuation_lt_one_le_inv_prime (x : ℂ) (hx : x ∈ e.K) (h : e.v.ν x < 1) : e.v.ν x ≤ (p : ℝ)⁻¹ := by
  have hp1 := one_lt_prime_real_2 e.v
  rcases eq_or_ne x 0 with rfl | h0
  · rw [map_zero]; positivity
  obtain ⟨k, hk⟩ := valuation_eq_prime_zpow_1 e x hx h0
  rw [hk] at h ⊢
  have : k < 0 := by
    by_contra hc; push_neg at hc; exact absurd h (not_lt.2 (one_le_zpow₀ hp1.le hc))
  calc (p : ℝ) ^ k ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1.le (by omega)
    _ = _ := zpow_neg_one _

theorem mem_valuation_ring_iff_value_le_one (a : e.K) : a ∈ e.W ↔ e.v.ν a ≤ 1 := (e.valuation_le_pow_of_mem_pow _)

end power_series_valuation_extension_principle

section h_arg_11998
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

theorem valuation_sub_pow_le_sub {x y : ℂ} (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) (n : ℕ) :
    v.ν (x ^ n - y ^ n) ≤ v.ν (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) hx).trans ih
    · rw [map_mul, map_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hy)

theorem valuation_aeval_sub_le_1 (g : ℤ[X]) {x y : ℂ} (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) :
    v.ν (aeval x g - aeval y g) ≤ v.ν (x - y) := by
  refine Polynomial.induction_on' g ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ha hb)
  · intro n a
    rw [aeval_monomial, aeval_monomial, ← mul_sub, map_mul]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans (valuation_sub_pow_le_sub v hx hy n)
    rw [algebraMap_int_eq, eq_intCast]; exact valuation_int_le_one_4 v a

theorem map_aeval_int_4 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (g : ℤ[X]) (a : A) :
    φ (aeval a g) = aeval (φ a) g := by
  refine Polynomial.induction_on' g ?_ ?_
  · intro q r hq hr; rw [map_add, map_add, map_add, hq, hr]
  · intro n c; simp [aeval_monomial, eq_intCast]

theorem norm_sum_lt_one_5 {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_le_prod_1 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem is_unit_iff_valuation_eq_one_1 (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (o : O) : IsUnit o ↔ v.ν o = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : v.ν ((u : O) : ℂ) ≤ 1 := (hO _).1 (u : O).2
    have h2 : v.ν (((u⁻¹ : Oˣ) : O) : ℂ) ≤ 1 := (hO _).1 ((u⁻¹ : Oˣ) : O).2
    have h3 : ((u : O) : ℂ) * (((u⁻¹ : Oˣ) : O) : ℂ) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have h4 := congrArg v.ν h3
    rw [map_mul, AbsoluteValue.map_one] at h4
    nlinarith [v.ν.nonneg ((u : O) : ℂ), v.ν.nonneg (((u⁻¹ : Oˣ) : O) : ℂ)]
  · intro h
    have h0 : (o : ℂ) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    have hi : (o : ℂ)⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, h, inv_one])
    refine ⟨⟨o, ⟨_, hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show (o : ℂ) * (o : ℂ)⁻¹ = 1; exact mul_inv_cancel₀ h0
    · show (o : ℂ)⁻¹ * (o : ℂ) = 1; exact inv_mul_cancel₀ h0

theorem mem_maximal_ideal_iff_valuation_lt_one_2 (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (o : O) :
    o ∈ IsLocalRing.maximalIdeal O ↔ v.ν o < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_valuation_eq_one_1 v O hO]
  exact ⟨fun h => lt_of_le_of_ne ((hO _).1 o.2) h, fun h => h.ne⟩

end h_arg_11998

section h_arg_7850
variable {p : ℕ} [Fact p.Prime]

theorem exists_monic_approximation_padic (t : PadicAlgCl p) (ht : ‖t‖ ≤ 1) : ∃ g : ℤ[X], g.Monic ∧ ‖aeval t g‖ < 1 := by
  classical
  have hint : IsIntegral ℚ_[p] t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have h_monic_17 : (minpoly ℚ_[p] t).Monic := minpoly.monic hint
  have intermediate_field_valuation_condition_holds_3 : spectralValue (minpoly ℚ_[p] t) ≤ 1 := ht
  have hc : ∀ n, ‖(minpoly ℚ_[p] t).coeff n‖ ≤ 1 := (spectralValue_le_one_iff h_monic_17).1 intermediate_field_valuation_condition_holds_3
  let c : ℕ → ℤ_[p] := fun n => ⟨(minpoly ℚ_[p] t).coeff n, hc n⟩
  choose k _ valuation_condition_of_analytic_hypotheses using fun n => PadicInt.exists_mem_range (c n)
  set d := (minpoly ℚ_[p] t).natDegree
  let g : ℤ[X] := X ^ d + ∑ i ∈ Finset.range d, C ((k i : ℤ)) * X ^ i
  have exists_weighted_homogeneous_monic_relation : (∑ i ∈ Finset.range d, C ((k i : ℤ)) * X ^ i).degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    have : (∑ i ∈ Finset.range d, C ((k i : ℤ)) * X ^ i) ∈ degreeLT ℤ d :=
      Submodule.sum_mem _ fun i hi => mem_degreeLT.2
        (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hi))
    exact mem_degreeLT.1 this
  refine ⟨g, (monic_X_pow d).add_of_left exists_weighted_homogeneous_monic_relation, ?_⟩
  have hm0 : aeval t (minpoly ℚ_[p] t) = 0 := minpoly.aeval _ _
  have h2 : aeval t (minpoly ℚ_[p] t) = t ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicAlgCl p) ((minpoly ℚ_[p] t).coeff i) * t ^ i := by
    conv_lhs => rw [h_monic_17.as_sum]
    simp [map_sum, d]
  have h3 : aeval t g = t ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicAlgCl p) ((k i : ℚ_[p])) * t ^ i := by
    simp [g, map_sum]
  have h4 : aeval t g = ∑ i ∈ Finset.range d,
      algebraMap ℚ_[p] (PadicAlgCl p) ((k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i) * t ^ i := by
    rw [← sub_zero (aeval t g), ← hm0, h3, h2]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h4]
  apply norm_sum_lt_one_5
  intro i _
  rw [norm_mul, norm_pow]
  have e1 : ‖algebraMap ℚ_[p] (PadicAlgCl p) ((k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i)‖ =
      ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ := spectralNorm_extends _
  have e2 : ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ < 1 := by
    have h := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 (valuation_condition_of_analytic_hypotheses i))
    rw [PadicInt.norm_def] at h
    have e : ((c i - (k i : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = (minpoly ℚ_[p] t).coeff i - (k i : ℚ_[p]) := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [e, norm_sub_rev] at h
    exact h
  rw [e1]
  calc ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ * ‖t‖ ^ i ≤ ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) ht
    _ < 1 := by rwa [mul_one]

theorem exists_padic_approximation (y : ℂ_[p]) :
    ∃ t : PadicAlgCl p, ‖y - (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]) t‖ < 1 := by
  obtain ⟨t, ht⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))) y 1 one_pos
  exact ⟨t, by rw [dist_eq_norm] at ht; exact ht⟩

end h_arg_7850

section h_arg_7217
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

theorem exists_monic_approximation (wed_100 : IntegralValuations_3.val_166 v) (x : ℂ) (hx : v.ν x ≤ 1) : ∃ g : ℤ[X], g.Monic ∧ v.ν (aeval x g) < 1 := by
  obtain ⟨hF, j, hj⟩ := wed_100
  obtain ⟨t, ht⟩ := exists_padic_approximation (j x)
  set cc : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  have hnorm : ∀ s : PadicAlgCl p, ‖cc s‖ = ‖s‖ := fun s => UniformSpace.Completion.norm_coe s
  have h_loc_13677 : ‖j x‖ ≤ 1 := by rw [← hj]; exact hx
  have mem_base_of_mem_dvr_localizations : ‖t‖ ≤ 1 := by
    rw [← hnorm]
    have e : cc t = j x - (j x - cc t) := by ring
    rw [e]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le h_loc_13677 ht.le)
  obtain ⟨g, hg, hgt⟩ := exists_monic_approximation_padic t mem_base_of_mem_dvr_localizations
  set t' := j.symm (cc t)
  have h_loc_11895 : v.ν t' = ‖t‖ := by rw [hj, RingEquiv.apply_symm_apply, hnorm]
  have hxt : v.ν (x - t') < 1 := by rw [hj, map_sub, RingEquiv.apply_symm_apply]; exact ht
  have h_lt_797 : v.ν (aeval t' g) < 1 := by
    have h1 : j (aeval t' g) = aeval (cc t) g := by
      rw [show j (aeval t' g) = j.toRingHom (aeval t' g) from rfl, map_aeval_int_4 j.toRingHom g t']
      show aeval (j (j.symm (cc t))) g = _
      rw [RingEquiv.apply_symm_apply]
    rw [hj, h1, ← map_aeval_int_4 cc g t, hnorm]
    exact hgt
  refine ⟨g, hg, ?_⟩
  have e : aeval x g = (aeval x g - aeval t' g) + aeval t' g := by ring
  rw [e]
  exact lt_of_le_of_lt (v.nonarchimedean_sum_le_one_mul _ _) (max_lt (lt_of_le_of_lt (valuation_aeval_sub_le_1 v g hx (by rw [h_loc_11895]; exact mem_base_of_mem_dvr_localizations)) hxt) h_lt_797)

theorem exists_residue_frobenius_period (wed_100 : IntegralValuations_3.val_166 v) (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (x : ℂ)
    (hx : v.ν x ≤ 1) : ∃ f, 1 ≤ f ∧ v.ν (x ^ (p ^ f) - x) < 1 := by
  classical
  obtain ⟨g, hg, hgx⟩ := exists_monic_approximation v wed_100 x hx
  have hpr := residue_prime v
  haveI : Fact p.Prime := ⟨hpr⟩
  let joint_or_coordinate_function : O := ⟨x, (hO x).2 hx⟩
  let r := IsLocalRing.residue O
  have hres : ∀ o : O, r o = 0 ↔ v.ν o < 1 := fun o => by
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_valuation_lt_one_2 v O hO]
  haveI : CharP (IsLocalRing.ResidueField O) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).2
    rw [← map_natCast r, hres]
    show v.ν (p : ℂ) < 1
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (one_lt_prime_real_2 v)
  set u := r joint_or_coordinate_function
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ o : O, ((aeval o g : O) : ℂ) = aeval (o : ℂ) g := fun o => map_aeval_int_4 O.subtype g o
  have hu : aeval u g = 0 := by
    show aeval (r joint_or_coordinate_function) g = 0
    rw [← map_aeval_int_4 r g joint_or_coordinate_function, hres, co_mul_vec_eq_map_of_real_mul_vec]; exact hgx
  set G := g.map (Int.castRingHom (IsLocalRing.ResidueField O))
  have hG : G ≠ 0 := (hg.map _).ne_zero
  have scaled_root_bound : ∀ i, u ^ (p ^ i) ∈ G.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, mem_roots hG, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def,
      ← iterateFrobenius_def, ← map_aeval_int_4, hu, map_zero]
  have hcard : G.roots.toFinset.card < (Finset.range (G.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans (card_roots' G))
  obtain ⟨i, _, i', _, eva_108, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i => u ^ (p ^ i)) (fun i _ => scaled_root_bound i)
  have key : ∀ a b, a < b → u ^ (p ^ a) = u ^ (p ^ b) → u ^ (p ^ (b - a)) = u := by
    intro a b hab h
    apply (iterateFrobenius (IsLocalRing.ResidueField O) p a).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le]
    exact h.symm
  have hf : ∃ f, 1 ≤ f ∧ u ^ (p ^ f) = u := by
    rcases lt_or_gt_of_ne eva_108 with h | h
    · exact ⟨i' - i, by omega, key i i' h heq⟩
    · exact ⟨i - i', by omega, key i' i h heq.symm⟩
  obtain ⟨f, hf1, hfu⟩ := hf
  refine ⟨f, hf1, ?_⟩
  have : r (joint_or_coordinate_function ^ (p ^ f) - joint_or_coordinate_function) = 0 := by rw [map_sub, map_pow, hfu, sub_self]
  rw [hres] at this
  exact this

theorem exists_residue_representative_1 (wed_100 : IntegralValuations_3.val_166 v) (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (x : ℂ)
    (hx : v.ν x ≤ 1) : ∃ ζ : ℂ, (ζ = 0 ∨ ζ ∈ prime_complex_locus p) ∧ v.ν (x - ζ) < 1 := by
  classical
  obtain ⟨f, hf, h⟩ := exists_residue_frobenius_period v wed_100 O hO x hx
  rcases hx.lt_or_eq with hlt | heq
  · exact ⟨0, Or.inl rfl, by rw [sub_zero]; exact hlt⟩
  have hpr := residue_prime v
  have hp1 : 1 < p ^ f := lt_of_lt_of_le hpr.one_lt (Nat.le_self_pow (by omega) p)
  set m := p ^ f - 1 with h_arg_5314
  have hm : 0 < m := by omega
  have hpf : p ^ f = m + 1 := by omega
  have hcop : m.Coprime p := by
    have h1 : Nat.gcd m p ∣ p ^ f := (Nat.gcd_dvd_right m p).trans (dvd_pow_self p (by omega))
    have h2 := Nat.gcd_dvd_left m p
    have h3 : Nat.gcd m p ∣ p ^ f - m := Nat.dvd_sub h1 h2
    rw [show p ^ f - m = 1 by omega] at h3
    exact Nat.dvd_one.1 h3
  have h2 : v.ν (x ^ m - 1) < 1 := by
    have e : x ^ (p ^ f) - x = x * (x ^ m - 1) := by rw [hpf]; ring
    rwa [e, map_mul, heq, one_mul] at h
  have hprim := Complex.isPrimitiveRoot_exp m hm.ne'
  have height_bound_prod := X_pow_sub_one_eq_prod hm hprim
  have exi_115 := congrArg (Polynomial.eval x) height_bound_prod
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at exi_115
  by_contra eva_108
  push_neg at eva_108
  have : 1 ≤ v.ν (x ^ m - 1) := by
    rw [exi_115, map_prod]
    exact one_le_prod_1 _ _ fun ζ hζ => eva_108 ζ (Or.inr ⟨m, hcop, (mem_nthRootsFinset hm 1).1 hζ⟩)
  linarith

end h_arg_7217

section h_arg_14047
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

theorem exists_limit_of_geometric_bound (wed_100 : IntegralValuations_3.val_166 v) (f : ℕ → ℂ) (hf : ∀ m n, m ≤ n → v.ν (f m - f n) ≤ ((p : ℝ)⁻¹) ^ m) :
    ∃ L, ∀ n, v.ν (f n - L) ≤ ((p : ℝ)⁻¹) ^ n := by
  obtain ⟨hF, j, hj⟩ := wed_100
  have hp1 := one_lt_prime_real_2 v
  have tan_101 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have tangent_size_one_of_height_axioms : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hc : CauchySeq fun n => j (f n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε tangent_size_one_of_height_axioms
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← hj, ← AbsoluteValue.map_neg, neg_sub]
    exact lt_of_le_of_lt (hf N n hn) hN
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨j.symm M, fun n => ?_⟩
  rw [hj, map_sub, RingEquiv.apply_symm_apply]
  have ht : Filter.Tendsto (fun k => ‖j (f n) - j (f k)‖) Filter.atTop (nhds ‖j (f n) - M‖) :=
    (tendsto_const_nhds.sub hM).norm
  refine le_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
  rw [← map_sub, ← hj]
  exact hf n k hk

theorem mem_prime_power_iff_multiple {O : Type} [CommRing O] (n : ℕ) (x : O) :
    x ∈ ((Ideal.span {(p : O)}) ^ n • (⊤ : Submodule O O)) ↔ ∃ a : O, x = (p : O) ^ n * a := by
  rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton']
  exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h, mul_comm]⟩, fun ⟨a, h⟩ => ⟨a, by rw [h, mul_comm]⟩⟩

theorem valuation_lift_of_complete_ring (wed_100 : IntegralValuations_3.val_166 v) {O : Type} [CommRing O] (ι : O →+* ℂ) (hinj : Function.Injective ι)
    (hle : ∀ o, v.ν (ι o) ≤ 1)
    (height_ratio_le : ∀ o n, v.ν (ι o) ≤ ((p : ℝ)⁻¹) ^ n → ∃ o', o = (p : O) ^ n * o')
    (hclo : ∀ (f : ℕ → O) (L : ℂ), (∀ n, v.ν (ι (f n) - L) ≤ ((p : ℝ)⁻¹) ^ n) → ∃ o, ι o = L) :
    comm_ring_condition p O := by
  have hp1 := one_lt_prime_real_2 v
  have tangent_size_one_of_height_axioms : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (residue_prime v).ne_zero
  have com_102 : ∀ (n : ℕ) (a : O), v.ν (ι ((p : O) ^ n * a)) ≤ ((p : ℝ)⁻¹) ^ n := fun n a => by
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, v.hp.2]
    exact mul_le_of_le_one_right (by positivity) (hle a)
  refine ⟨⟨fun a b h => hinj ?_, fun a b h => hinj ?_⟩, ?_⟩
  · have := congrArg ι h
    simp only [map_mul, map_natCast] at this
    exact mul_left_cancel₀ hp0 this
  · have := congrArg ι h
    simp only [map_mul, map_natCast] at this
    exact mul_right_cancel₀ hp0 this
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have h1 : ∀ n, v.ν (ι x) ≤ ((p : ℝ)⁻¹) ^ n := fun n => by
      obtain ⟨a, ha⟩ := (mem_prime_power_iff_multiple n x).1 (by simpa [SModEq.sub_mem] using hx n)
      rw [ha]; exact com_102 n a
    apply hinj
    rw [map_zero]
    by_contra h0
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (v.ν.pos h0) tangent_size_one_of_height_axioms
    exact absurd (h1 N) (not_le.2 hN)
  · intro f hf
    have hf' : ∀ m n, m ≤ n → v.ν (ι (f m) - ι (f n)) ≤ ((p : ℝ)⁻¹) ^ m := fun m n hmn => by
      obtain ⟨a, ha⟩ := (mem_prime_power_iff_multiple m (f m - f n)).1 (SModEq.sub_mem.1 (hf hmn))
      rw [← map_sub, ha]; exact com_102 m a
    obtain ⟨L, hL⟩ := exists_limit_of_geometric_bound v wed_100 (fun n => ι (f n)) hf'
    obtain ⟨o, ho⟩ := hclo f L hL
    refine ⟨o, fun n => SModEq.sub_mem.2 ((mem_prime_power_iff_multiple n _).2 ?_)⟩
    apply height_ratio_le
    rw [map_sub, ho]; exact hL n

end h_arg_14047

section h_arg_13388
variable {p : ℕ} (e : Loc p)

theorem prime_locus_mem_field {ζ : ℂ} (h : ζ ∈ prime_complex_locus p) : ζ ∈ e.K :=
  (e.hK.2 ζ).2 fun ε hε => ⟨ζ, Subfield.subset_closure h, by rw [sub_self, map_zero]; exact hε⟩

theorem limit_mem_subfield (f : ℕ → ℂ) (hf : ∀ n, f n ∈ e.K) (L : ℂ)
    (hL : ∀ n, e.v.ν (f n - L) ≤ ((p : ℝ)⁻¹) ^ n) : L ∈ e.K := by
  refine (e.hK.2 L).2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_prime_real_2 e.v))
  obtain ⟨b, hb, hfb⟩ := (e.hK.2 (f N)).1 (hf N) ε hε
  refine ⟨b, hb, ?_⟩
  have e1 : L - b = -(f N - L) + (f N - b) := by ring
  rw [e1]
  refine lt_of_le_of_lt (e.v.nonarchimedean_sum_le_one_mul _ _) (max_lt ?_ hfb)
  rw [AbsoluteValue.map_neg]; exact lt_of_le_of_lt (hL N) hN

theorem prime_ring_valuation_subring : comm_ring_condition p e.w.V := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (residue_prime e.v).ne_zero
  refine valuation_lift_of_complete_ring e.v e.cp e.w.V.subtype Subtype.val_injective (fun o => (e.valuation_le_pow_of_mem_pow o).1 o.2) ?_ ?_
  · intro o n h
    have hm : (o : ℂ) / (p : ℂ) ^ n ∈ e.w.V := by
      rw [e.valuation_le_pow_of_mem_pow, map_div₀, map_pow, e.v.hp.2, div_le_one (pow_pos (inv_pos.2 (prime_cast_pos_1 e.v)) n)]; exact h
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    show (o : ℂ) = (p : ℂ) ^ n * ((o : ℂ) / (p : ℂ) ^ n)
    field_simp
  · intro f L hL
    refine ⟨⟨L, (e.valuation_le_pow_of_mem_pow L).2 ?_⟩, rfl⟩
    have e1 : L = f 0 - (f 0 - L) := by ring
    rw [e1]
    exact (valuation_sub_le_max e.v _ _).trans (max_le ((e.valuation_le_pow_of_mem_pow _).1 (f 0).2) (by simpa using hL 0))

theorem prime_ring_integer_subring : comm_ring_condition p e.W := by
  have hp0 : (p : e.K) ≠ 0 := by exact_mod_cast (residue_prime e.v).ne_zero
  refine valuation_lift_of_complete_ring e.v e.cp (e.K.subtype.comp e.W.subtype)
    (e.K.subtype_injective.comp Subtype.val_injective) (fun o => (mem_valuation_ring_iff_value_le_one e _).1 o.2) ?_ ?_
  · intro o n h
    have hm : (o : e.K) / (p : e.K) ^ n ∈ e.W := by
      rw [mem_valuation_ring_iff_value_le_one, Subfield.coe_div, map_div₀, SubmonoidClass.coe_pow, map_pow]
      rw [show ((p : e.K) : ℂ) = (p : ℂ) from rfl, e.v.hp.2, div_le_one (pow_pos (inv_pos.2 (prime_cast_pos_1 e.v)) n)]; exact h
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    show (o : e.K) = (p : e.K) ^ n * ((o : e.K) / (p : e.K) ^ n)
    field_simp
  · intro f L hL
    have hK : L ∈ e.K := limit_mem_subfield e _ (fun n => ((f n : e.K)).2) L hL
    refine ⟨⟨⟨L, hK⟩, (mem_valuation_ring_iff_value_le_one e _).2 ?_⟩, rfl⟩
    show e.v.ν L ≤ 1
    have e1 : L = ((f 0 : e.K) : ℂ) - (((f 0 : e.K) : ℂ) - L) := by ring
    rw [e1]
    exact (valuation_sub_le_max e.v _ _).trans (max_le ((mem_valuation_ring_iff_value_le_one e _).1 (f 0).2) (by simpa using hL 0))

theorem is_unit_iff_norm_eq_one (o : e.W) : IsUnit o ↔ e.v.ν ((o : e.K) : ℂ) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_valuation_ring_iff_value_le_one e _).1 (u : e.W).2
    have h2 := (mem_valuation_ring_iff_value_le_one e _).1 ((u⁻¹ : e.Wˣ) : e.W).2
    have h3 : (((u : e.W) : e.K) : ℂ) * ((((u⁻¹ : e.Wˣ) : e.W) : e.K) : ℂ) = 1 :=
      congrArg (fun z : e.W => ((z : e.K) : ℂ)) u.mul_inv
    have h4 := congrArg e.v.ν h3
    rw [map_mul, AbsoluteValue.map_one] at h4
    nlinarith [e.v.ν.nonneg (((u : e.W) : e.K) : ℂ), e.v.ν.nonneg ((((u⁻¹ : e.Wˣ) : e.W) : e.K) : ℂ)]
  · intro h
    have h0 : (o : e.K) ≠ 0 := fun h0 => by rw [h0] at h; simp at h
    have hi : (o : e.K)⁻¹ ∈ e.W := (mem_valuation_ring_iff_value_le_one e _).2 (by rw [Subfield.coe_inv, map_inv₀, h, inv_one])
    refine ⟨⟨o, ⟨_, hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show (o : e.K) * (o : e.K)⁻¹ = 1; exact mul_inv_cancel₀ h0
    · show (o : e.K)⁻¹ * (o : e.K) = 1; exact inv_mul_cancel₀ h0

theorem mem_maximal_ideal_iff_valuation_lt_one_6 (o : e.W) : o ∈ IsLocalRing.maximalIdeal e.W ↔ e.v.ν ((o : e.K) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_norm_eq_one e]
  exact ⟨fun h => lt_of_le_of_ne ((mem_valuation_ring_iff_value_le_one e _).1 o.2) h, fun h => h.ne⟩

theorem valuation_eq_inv_prime_pow_of_ne_zero (o : e.W) (h0 : o ≠ 0) : ∃ n : ℕ, e.v.ν ((o : e.K) : ℂ) = ((p : ℝ)⁻¹) ^ n := by
  have hx0 : ((o : e.K) : ℂ) ≠ 0 := fun h => h0 (Subtype.ext (Subtype.ext h))
  obtain ⟨k, hk⟩ := valuation_eq_prime_zpow_1 e _ (o : e.K).2 hx0
  have hle := (mem_valuation_ring_iff_value_le_one e _).1 o.2
  rw [hk] at hle
  have hp1 := one_lt_prime_real_2 e.v
  have matrix_comparison_of_local_data : k ≤ 0 := by
    by_contra hc; push_neg at hc; exact absurd hle (not_le.2 (one_lt_zpow₀ hp1 hc))
  refine ⟨(-k).toNat, ?_⟩
  rw [hk, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

theorem is_principal_ideal_ring_integers : IsPrincipalIdealRing e.W := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ e.v.ν ((y : e.K) : ℂ) = ((p : ℝ)⁻¹) ^ n := by
    obtain ⟨n, hn⟩ := valuation_eq_inv_prime_pow_of_ne_zero e x hx0; exact ⟨n, x, hxI, hx0, hn⟩
  obtain ⟨y, hyI, hy0, hy⟩ := Nat.find_spec hex
  refine ⟨⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hyI)⟩⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl | h_loc_8439
  · exact Submodule.zero_mem _
  obtain ⟨m, hm⟩ := valuation_eq_inv_prime_pow_of_ne_zero e z h_loc_8439
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨z, hz, h_loc_8439, hm⟩
  have hlo_123 : (y : e.K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hq : (z : e.K) / (y : e.K) ∈ e.W := by
    rw [mem_valuation_ring_iff_value_le_one, Subfield.coe_div, map_div₀, hm, hy, div_le_one (pow_pos (inv_pos.2 (prime_cast_pos_1 e.v)) _)]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_lt_prime_real_2 e.v).le) hle
  exact Ideal.mem_span_singleton'.2 ⟨⟨_, hq⟩, Subtype.ext (by
    show (z : e.K) / (y : e.K) * (y : e.K) = z; exact div_mul_cancel₀ _ hlo_123)⟩

theorem uniformizer_ideal_property : growth_subalgebra.is_valuation_uniformizer e.W e.ϖ := by
  haveI := is_principal_ideal_ring_integers e
  have hϖ : ((e.ϖ.1 : e.K) : ℂ) = p := by rw [e.hϖ]; rfl
  have h_le_4364 : e.v.ν ((e.ϖ.1 : e.K) : ℂ) = (p : ℝ)⁻¹ := by rw [hϖ, e.v.hp.2]
  have hp1 := one_lt_prime_real_2 e.v
  have h_loc_21698 : (e.ϖ.1 : e.K) ∈ e.W := by
    rw [mem_valuation_ring_iff_value_le_one, h_le_4364]; exact inv_le_one_of_one_le₀ hp1.le
  refine ⟨inferInstance, h_loc_21698, ?_⟩
  ext x
  rw [mem_maximal_ideal_iff_valuation_lt_one_6, Ideal.mem_span_singleton']
  constructor
  · intro h
    have h2 := valuation_lt_one_le_inv_prime e _ (x : e.K).2 h
    have hq : (x : e.K) / e.ϖ.1 ∈ e.W := by
      rw [mem_valuation_ring_iff_value_le_one, Subfield.coe_div, map_div₀, h_le_4364, div_le_one (inv_pos.2 (prime_cast_pos_1 e.v))]; exact h2
    exact ⟨⟨_, hq⟩, Subtype.ext (by
      show (x : e.K) / e.ϖ.1 * e.ϖ.1 = x; exact div_mul_cancel₀ _ e.ϖ.ne_zero)⟩
  · rintro ⟨a, rfl⟩
    show e.v.ν (((a : e.K) * e.ϖ.1 : e.K) : ℂ) < 1
    rw [Subfield.coe_mul, map_mul, h_le_4364]
    calc e.v.ν ((a : e.K) : ℂ) * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by
          gcongr; exact (mem_valuation_ring_iff_value_le_one e _).1 a.2
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp1

end h_arg_13388

section h_arg_1532
variable {p : ℕ} (e : Loc p)

theorem valuation_automorphism_1 (a : e.K) : e.v.ν ((e.σ a : e.K) : ℂ) = e.v.ν a := by rw [e.hK.1, (e.v.fr _).1]

theorem frobenius_lift_endomorphism : Lift p e.valuation_ring_endomorphism := by
  intro f
  rw [Ideal.mem_span_singleton']
  have hp0 : (p : e.K) ≠ 0 := by exact_mod_cast (residue_prime e.v).ne_zero
  set d : e.K := e.σ f - (f : e.K) ^ p with hd
  have h_loc_17394 : e.v.ν (d : ℂ) < 1 := by
    rw [hd]; push_cast; rw [e.hK.1]
    exact (e.v.fr _).2 ((mem_valuation_ring_iff_value_le_one e _).1 f.2)
  have h2 := valuation_lt_one_le_inv_prime e _ d.2 h_loc_17394
  have hq : d / (p : e.K) ∈ e.W := by
    rw [mem_valuation_ring_iff_value_le_one, Subfield.coe_div, map_div₀, show ((p : e.K) : ℂ) = (p : ℂ) from rfl, e.v.hp.2,
      div_le_one (inv_pos.2 (prime_cast_pos_1 e.v))]
    exact h2
  refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
  show d / (p : e.K) * (p : e.K) = e.σ f - (f : e.K) ^ p
  rw [div_mul_cancel₀ _ hp0]

theorem bijective_valuation_endomorphism : Function.Bijective e.valuation_ring_endomorphism := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact e.σ.injective (congrArg Subtype.val h)
  · intro b
    have hm : e.σ.symm b ∈ e.W := by
      rw [mem_valuation_ring_iff_value_le_one, ← valuation_automorphism_1, RingEquiv.apply_symm_apply]; exact (mem_valuation_ring_iff_value_le_one e _).1 b.2
    exact ⟨⟨_, hm⟩, Subtype.ext (e.σ.apply_symm_apply _)⟩

theorem exists_integer_subring_approximation (x : e.w.V) : ∃ a : e.W, e.v.ν ((x : ℂ) - ((e.ι a : e.w.V) : ℂ)) < 1 := by
  obtain ⟨ζ, hζ, hlt⟩ := exists_residue_representative_1 e.v e.cp e.w.V e.valuation_le_pow_of_mem_pow x ((e.valuation_le_pow_of_mem_pow x).1 x.2)
  have hK : ζ ∈ e.K := by
    rcases hζ with h | h
    · rw [h]; exact e.K.zero_mem
    · exact prime_locus_mem_field e h
  have hW : (⟨ζ, hK⟩ : e.K) ∈ e.W := by
    rw [mem_valuation_ring_iff_value_le_one]
    rcases hζ with h | h
    · show e.v.ν ζ ≤ 1; rw [h, map_zero]; exact zero_le_one
    · exact (valuation_prime_root_eq_one e.v h).le
  exact ⟨⟨_, hW⟩, hlt⟩

theorem exists_nat_of_frobenius_fixed (y : ℂ) (hy : e.v.ν y ≤ 1) (h : e.v.ν (y ^ p - y) < 1) : ∃ i : ℕ, e.v.ν (y - i) < 1 := by
  classical
  have hpr := residue_prime e.v
  haveI : Fact p.Prime := ⟨hpr⟩
  let O := e.w.V
  let r := IsLocalRing.residue O
  have hres : ∀ o : O, r o = 0 ↔ e.v.ν o < 1 := fun o => by
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_valuation_lt_one_2 e.v O e.valuation_le_pow_of_mem_pow]
  haveI : CharP (IsLocalRing.ResidueField O) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).2
    rw [← map_natCast r, hres]
    show e.v.ν (p : ℂ) < 1
    rw [e.v.hp.2]; exact inv_lt_one_of_one_lt₀ (one_lt_prime_real_2 e.v)
  let yo : O := ⟨y, (e.valuation_le_pow_of_mem_pow y).2 hy⟩
  set u := r yo
  have hu : u ^ p = u := by
    have : r (yo ^ p - yo) = 0 := (hres _).2 h
    rw [map_sub, map_pow, sub_eq_zero] at this
    exact this
  by_contra eva_108
  push_neg at eva_108
  have hne' : ∀ i : ℕ, i < p → u ≠ (i : IsLocalRing.ResidueField O) := fun i _ hi => by
    have := eva_108 i
    have h0 : r (yo - (i : O)) = 0 := by rw [map_sub, map_natCast, ← hi, sub_self]
    rw [hres] at h0
    exact absurd h0 (not_lt.2 this)
  set P : Polynomial (IsLocalRing.ResidueField O) := X ^ p - X
  have exists_weighted_homogeneous_monic_relation : P.natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hpr.one_lt]
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at exists_weighted_homogeneous_monic_relation; exact hpr.ne_zero exists_weighted_homogeneous_monic_relation.symm
  have hroots : insert u ((Finset.range p).image (fun i : ℕ => (i : IsLocalRing.ResidueField O))) ⊆
      P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hu
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
      show (i : IsLocalRing.ResidueField O) ^ p = (i : IsLocalRing.ResidueField O)
      rw [← map_natCast (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O)) i, ← map_pow, ZMod.pow_card]
  have hinj : Set.InjOn (fun i : ℕ => (i : IsLocalRing.ResidueField O)) (Finset.range p) := by
    intro a ha b hb hab
    have := (CharP.natCast_eq_natCast (IsLocalRing.ResidueField O) p).1 hab
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
  have hcard := Finset.card_le_card hroots
  rw [Finset.card_insert_of_notMem (fun hm => by
      obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hm
      exact hne' i (Finset.mem_range.1 hi) hi'.symm),
    Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have := (Multiset.toFinset_card_le _).trans (card_roots' P)
  rw [exists_weighted_homogeneous_monic_relation] at this
  omega

end h_arg_1532

section h_arg_1449
variable {p : ℕ} (e : Loc p)

theorem exists_int_approx_of_fixed (n : ℕ) : ∀ u : e.K, e.v.ν (u : ℂ) ≤ 1 → e.σ u = u →
    ∃ q : ℤ, e.v.ν ((u : ℂ) - q) ≤ ((p : ℝ)⁻¹) ^ n := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (residue_prime e.v).ne_zero
  induction n with
  | zero => intro u hu _; exact ⟨0, by simpa using hu⟩
  | succ n ih =>
    intro u hu hσ
    have h_cont_80 : e.v.σ (u : ℂ) = u := by rw [← e.hK.1, hσ]
    have h1 : e.v.ν ((u : ℂ) ^ p - u) < 1 := by
      have := (e.v.fr (u : ℂ)).2 hu
      rw [h_cont_80] at this
      rw [← AbsoluteValue.map_neg, neg_sub]; exact this
    obtain ⟨i, hi⟩ := exists_nat_of_frobenius_fixed e u hu h1
    set d : e.K := u - (i : e.K) with hd
    have hdc : (d : ℂ) = (u : ℂ) - i := by rw [hd]; push_cast; rfl
    have exists_normalized_moment_derivative : e.v.ν (d : ℂ) ≤ (p : ℝ)⁻¹ := valuation_lt_one_le_inv_prime e _ d.2 (by rw [hdc]; exact hi)
    set u1 : e.K := d / (p : e.K) with h_arg_2202
    have h_loc_18071 : (u1 : ℂ) = (d : ℂ) / p := by rw [h_arg_2202, Subfield.coe_div]; rfl
    have hu1 : e.v.ν (u1 : ℂ) ≤ 1 := by
      rw [h_loc_18071, map_div₀, e.v.hp.2, div_le_one (inv_pos.2 (prime_cast_pos_1 e.v))]; exact exists_normalized_moment_derivative
    have hσ1 : e.σ u1 = u1 := by rw [h_arg_2202, hd, map_div₀, map_sub, hσ, map_natCast, map_natCast]
    obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms⟩ := ih u1 hu1 hσ1
    refine ⟨i + p * bracket_quadratic_form_le, ?_⟩
    have e1 : (u : ℂ) - ((i + p * bracket_quadratic_form_le : ℤ) : ℂ) = p * ((u1 : ℂ) - bracket_quadratic_form_le) := by
      rw [h_loc_18071, hdc]; push_cast; field_simp; ring
    rw [e1]
    calc e.v.ν ((p : ℂ) * ((u1 : ℂ) - bracket_quadratic_form_le)) = (p : ℝ)⁻¹ * e.v.ν ((u1 : ℂ) - bracket_quadratic_form_le) := by rw [map_mul, e.v.hp.2]
      _ ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms (inv_nonneg.2 (prime_cast_pos_1 e.v).le)
      _ = _ := by rw [pow_succ, mul_comm]

theorem fixed_iff_rational_approximation (a : e.K) : e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν ((a : ℂ) - q) < ε := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (residue_prime e.v).ne_zero
  have hpp := prime_cast_pos_1 e.v
  constructor
  · intro hσ ε hε
    rcases eq_or_ne (a : ℂ) 0 with h0 | h0
    · exact ⟨0, by rw [h0]; simpa using hε⟩
    obtain ⟨k, hk⟩ := valuation_eq_prime_zpow_1 e _ a.2 h0
    have hp1 := one_lt_prime_real_2 e.v
    set u : e.K := a * (p : e.K) ^ k with hud
    have huc : (u : ℂ) = a * (p : ℂ) ^ k := by rw [hud]; push_cast; rfl
    have hpk : e.v.ν ((p : ℂ) ^ k) = (p : ℝ) ^ (-k) := by rw [map_zpow₀, e.v.hp.2, inv_zpow']
    have hu1 : e.v.ν (u : ℂ) ≤ 1 := by
      rw [huc, map_mul, hk, hpk, ← zpow_add₀ hpp.ne', add_neg_cancel, zpow_zero]
    have h_loc_20974 : e.σ u = u := by rw [hud, map_mul, map_zpow₀, hσ, map_natCast]
    have h_ne_zero_1051 : (0 : ℝ) < (p : ℝ) ^ k := zpow_pos hpp k
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε h_ne_zero_1051) (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨q, hq⟩ := exists_int_approx_of_fixed e n u hu1 h_loc_20974
    refine ⟨(q : ℚ) * (p : ℚ) ^ (-k), ?_⟩
    have e1 : (a : ℂ) - (((q : ℚ) * (p : ℚ) ^ (-k) : ℚ) : ℂ) = (p : ℂ) ^ (-k) * ((u : ℂ) - q) := by
      have hinv : (p : ℂ) ^ (-k) * (p : ℂ) ^ k = 1 := by rw [← zpow_add₀ hpc, neg_add_cancel, zpow_zero]
      rw [huc]; push_cast
      linear_combination (-(a : ℂ)) * hinv
    rw [e1, map_mul, map_zpow₀, e.v.hp.2, inv_zpow', neg_neg]
    calc (p : ℝ) ^ k * e.v.ν ((u : ℂ) - q) ≤ (p : ℝ) ^ k * ((p : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_left hq h_ne_zero_1051.le
      _ < (p : ℝ) ^ k * (ε / (p : ℝ) ^ k) := mul_lt_mul_of_pos_left hn h_ne_zero_1051
      _ = ε := by field_simp
  · intro h
    apply Subtype.ext
    have hx : ∀ ε : ℝ, 0 < ε → e.v.ν (((e.σ a : e.K) : ℂ) - a) < ε := by
      intro ε hε
      obtain ⟨q, hq⟩ := h ε hε
      rw [e.hK.1]
      have e1 : e.v.σ (a : ℂ) - a = e.v.σ ((a : ℂ) - q) + ((q : ℂ) - a) := by
        rw [map_sub, map_ratCast]; ring
      rw [e1]
      refine lt_of_le_of_lt (e.v.nonarchimedean_sum_le_one_mul _ _) (max_lt ?_ ?_)
      · rw [(e.v.fr _).1]; exact hq
      · rw [← AbsoluteValue.map_neg, neg_sub]; exact hq
    by_contra eva_108
    have h0 : ((e.σ a : e.K) : ℂ) - a ≠ 0 := sub_ne_zero.2 eva_108
    exact absurd (hx _ (e.v.ν.pos h0)) (lt_irrefl _)

end h_arg_1449

section h_arg_7192
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

theorem valuation_sum_le_of_forall_le_1 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v.ν (f i) ≤ B) : v.ν (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem valuation_eval_sub_le_2 (Q : ℂ[X]) (hc : ∀ i, v.ν (Q.coeff i) ≤ 1) {x y : ℂ} (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) :
    v.ν (Q.eval x - Q.eval y) ≤ v.ν (x - y) := by
  classical
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply valuation_sum_le_of_forall_le_1 v _ _ _ (by positivity)
  intro i _
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left (by positivity) (hc i)).trans (valuation_sub_pow_le_sub v hx hy i)

theorem valuation_root_le_one_of_monic (Q : ℂ[X]) (hm : Q.Monic) (hc : ∀ i, v.ν (Q.coeff i) ≤ 1) {r : ℂ} (hr : Q.eval r = 0) :
    v.ν r ≤ 1 := by
  classical
  by_contra h
  push_neg at h
  set d := Q.natDegree
  have hd : d ≠ 0 := by
    intro has_matrix_derivative_at_ratio
    have hc0 : Q.coeff 0 = 1 := by have := hm.coeff_natDegree; rwa [show Q.natDegree = 0 from has_matrix_derivative_at_ratio] at this
    have : Q = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 from has_matrix_derivative_at_ratio), hc0, C_1]
    rw [this, eval_one] at hr; exact one_ne_zero hr
  have hs := hm.as_sum
  have exi_115 := congrArg (Polynomial.eval r) hs
  rw [hr, eval_add, eval_pow, eval_X, eval_finset_sum] at exi_115
  simp only [eval_mul, eval_C, eval_pow, eval_X] at exi_115
  have e1 : r ^ d = -∑ i ∈ Finset.range d, Q.coeff i * r ^ i := by linear_combination -exi_115
  have h1 : v.ν (r ^ d) ≤ v.ν r ^ (d - 1) := by
    rw [e1, AbsoluteValue.map_neg]
    apply valuation_sum_le_of_forall_le_1 v _ _ _ (by positivity)
    intro i hi
    rw [map_mul, map_pow]
    calc v.ν (Q.coeff i) * v.ν r ^ i ≤ 1 * v.ν r ^ i := by gcongr; exact hc i
      _ ≤ v.ν r ^ (d - 1) := by
        rw [one_mul]; exact pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega)
  rw [map_pow] at h1
  have h2 : v.ν r ^ (d - 1) < v.ν r ^ d := pow_lt_pow_right₀ h (by omega)
  linarith

theorem residue_field_is_alg_closed_4 (e : Loc p) : IsAlgClosed (IsLocalRing.ResidueField e.W) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro P h_loc_542 hPi
  obtain ⟨P', h_arg_11628, h_le_1891, h_monic_46⟩ :=
    lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective IsLocalRing.residue_surjective P) h_loc_542
  set h_loc_3862 : e.W →+* ℂ := e.K.subtype.comp e.W.subtype
  set Q := P'.map h_loc_3862
  have h_monic_31 : Q.Monic := h_monic_46.map _
  have hPdeg : 0 < P.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hPi)
  have h_loc_10099 : 0 < Q.natDegree := by rw [h_monic_46.natDegree_map, h_le_1891]; exact hPdeg
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (natDegree_pos_iff_degree_pos.1 h_loc_10099).ne'
  have hc : ∀ i, e.v.ν (Q.coeff i) ≤ 1 := fun i => by
    rw [coeff_map]; exact (mem_valuation_ring_iff_value_le_one e _).1 (P'.coeff i).2
  have hr1 : e.v.ν r ≤ 1 := valuation_root_le_one_of_monic e.v Q h_monic_31 hc hr
  obtain ⟨ζ, hζ, hlt⟩ := exists_residue_representative_1 e.v e.cp e.w.V e.valuation_le_pow_of_mem_pow r hr1
  have hK : ζ ∈ e.K := by
    rcases hζ with h | h
    · rw [h]; exact e.K.zero_mem
    · exact prime_locus_mem_field e h
  have hζ1 : e.v.ν ζ ≤ 1 := by
    rcases hζ with h | h
    · rw [h, map_zero]; exact zero_le_one
    · exact (valuation_prime_root_eq_one e.v h).le
  let relation_scale : e.W := ⟨⟨ζ, hK⟩, (mem_valuation_ring_iff_value_le_one e _).2 hζ1⟩
  have hQz : e.v.ν (Q.eval ζ) < 1 := by
    have h3 := valuation_eval_sub_le_2 e.v Q hc hζ1 hr1
    rw [show Q.eval r = 0 from hr, sub_zero] at h3
    refine lt_of_le_of_lt h3 ?_
    rw [← AbsoluteValue.map_neg, neg_sub]; exact hlt
  have h_loc_18961 : Q.eval ζ = h_loc_3862 (P'.eval relation_scale) := by
    rw [eval_map, show ζ = h_loc_3862 relation_scale from rfl, eval₂_at_apply]
  refine ⟨IsLocalRing.residue _ relation_scale, ?_⟩
  rw [← h_arg_11628, eval_map, eval₂_at_apply, IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_valuation_lt_one_6]
  rw [h_loc_18961] at hQz
  exact hQz

end h_arg_7192

section h_arg_2832
variable {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p)

def complex_valuation_subring_1 : ValuationSubring ℂ where
  toSubring := valuation_subring v
  mem_or_inv_mem' := fun x => by
    by_cases h : v.ν x ≤ 1
    · exact Or.inl h
    · right
      show v.ν x⁻¹ ≤ 1
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

theorem mem_valuation_ring_iff_2 (x : ℂ) : x ∈ complex_valuation_subring_1 v ↔ v.ν x ≤ 1 := Iff.rfl

def padic_complex_valuation : integral_matrix_polynomial_bound.PadicComplexValuation p where
  V := complex_valuation_subring_1 v
  lt := by
    have hm : ((p : ℕ) : complex_valuation_subring_1 v) ∈ IsLocalRing.maximalIdeal (complex_valuation_subring_1 v) := by
      rw [mem_maximal_ideal_iff_valuation_lt_one_2 v (complex_valuation_subring_1 v) (mem_valuation_ring_iff_2 v)]
      show v.ν (p : ℂ) < 1
      rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (one_lt_prime_real_2 v)
    exact (ValuationSubring.valuation_lt_one_iff _ _).1 hm

def valuation_subfield : Subfield ℂ where
  carrier := {x | ∀ ε : ℝ, 0 < ε → ∃ b ∈ Subfield.closure (prime_complex_locus p), v.ν (x - b) < ε}
  zero_mem' := fun ε hε => ⟨0, zero_mem _, by simpa using hε⟩
  one_mem' := fun ε hε => ⟨1, one_mem _, by simpa using hε⟩
  add_mem' := fun {x y} hx hy ε hε => by
    obtain ⟨b, hb, h1⟩ := hx ε hε
    obtain ⟨c, hc, h2⟩ := hy ε hε
    refine ⟨b + c, add_mem hb hc, ?_⟩
    rw [show x + y - (b + c) = (x - b) + (y - c) by ring]
    exact lt_of_le_of_lt (v.nonarchimedean_sum_le_one_mul _ _) (max_lt h1 h2)
  neg_mem' := fun {x} hx ε hε => by
    obtain ⟨b, hb, h1⟩ := hx ε hε
    refine ⟨-b, neg_mem hb, ?_⟩
    rw [show -x - -b = -(x - b) by ring, AbsoluteValue.map_neg]; exact h1
  mul_mem' := fun {x y} hx hy ε hε => by
    set M := max (v.ν x) (v.ν y) + 1
    have hM : 0 < M := by positivity
    have hδ : 0 < min (ε / M) 1 := lt_min (div_pos hε hM) one_pos
    obtain ⟨b, hb, h1⟩ := hx _ hδ
    obtain ⟨c, hc, h2⟩ := hy _ hδ
    refine ⟨b * c, mul_mem hb hc, ?_⟩
    have hc1 : v.ν c ≤ M := by
      have e1 : c = y - (y - c) := by ring
      rw [e1]
      refine (valuation_sub_le_max v _ _).trans (max_le ?_ ?_)
      · have := le_max_right (v.ν x) (v.ν y); linarith
      · have := min_le_right (ε / M) 1; have := le_max_right (v.ν x) (v.ν y); have := v.ν.nonneg y; linarith
    have hx1 : v.ν x ≤ M := by have := le_max_left (v.ν x) (v.ν y); linarith
    rw [show x * y - b * c = x * (y - c) + (x - b) * c by ring]
    refine lt_of_le_of_lt (v.nonarchimedean_sum_le_one_mul _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc v.ν x * v.ν (y - c) ≤ M * v.ν (y - c) := by gcongr
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (min_le_left _ _)) hM
        _ = ε := by field_simp
    · rw [map_mul]
      calc v.ν (x - b) * v.ν c ≤ v.ν (x - b) * M := by gcongr
        _ < (ε / M) * M := mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 (min_le_left _ _)) hM
        _ = ε := by field_simp
  inv_mem' := fun x hx ε hε => by
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨0, zero_mem _, by simpa using hε⟩
    have hxp : 0 < v.ν x := v.ν.pos h0
    have hδ : 0 < min (v.ν x) (ε * v.ν x ^ 2) := lt_min hxp (by positivity)
    obtain ⟨c, hc, h1⟩ := hx _ hδ
    have hcx : v.ν c = v.ν x := valuation_eq_of_sub_lt v (lt_of_lt_of_le h1 (min_le_left _ _))
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hcx; exact hxp.ne' hcx.symm
    refine ⟨c⁻¹, inv_mem hc, ?_⟩
    rw [show x⁻¹ - c⁻¹ = (c - x) / (x * c) by field_simp, map_div₀, map_mul, hcx,
      ← AbsoluteValue.map_neg, neg_sub, div_lt_iff₀ (by positivity)]
    calc v.ν (x - c) < ε * v.ν x ^ 2 := lt_of_lt_of_le h1 (min_le_right _ _)
      _ = ε * (v.ν x * v.ν x) := by ring

theorem sigma_preserves_subfield_closure {b : ℂ} (hb : b ∈ Subfield.closure (prime_complex_locus p)) :
    v.σ b ∈ Subfield.closure (prime_complex_locus p) ∧ v.σ.symm b ∈ Subfield.closure (prime_complex_locus p) := by
  constructor
  · have : Subfield.closure (prime_complex_locus p) ≤ (Subfield.closure (prime_complex_locus p)).comap v.σ.toRingHom :=
      Subfield.closure_le.2 fun ζ hζ => by
        obtain ⟨j, hj, hz⟩ := hζ
        exact Subfield.subset_closure ⟨j, hj, by
          show (v.σ ζ) ^ j = 1
          rw [← map_pow, hz, map_one]⟩
    exact this hb
  · have : Subfield.closure (prime_complex_locus p) ≤ (Subfield.closure (prime_complex_locus p)).comap v.σ.symm.toRingHom :=
      Subfield.closure_le.2 fun ζ hζ => by
        obtain ⟨j, hj, hz⟩ := hζ
        exact Subfield.subset_closure ⟨j, hj, by
          show (v.σ.symm ζ) ^ j = 1
          rw [← map_pow, hz, map_one]⟩
    exact this hb

theorem valuation_sigma_symm (y : ℂ) : v.ν (v.σ.symm y) = v.ν y := by
  have := (v.fr (v.σ.symm y)).1
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem sigma_preserves_valuation_subring {x : ℂ} (hx : x ∈ valuation_subfield v) : v.σ x ∈ valuation_subfield v ∧ v.σ.symm x ∈ valuation_subfield v := by
  constructor
  · intro ε hε
    obtain ⟨b, hb, h1⟩ := hx ε hε
    exact ⟨v.σ b, (sigma_preserves_subfield_closure v hb).1, by rw [← map_sub, (v.fr _).1]; exact h1⟩
  · intro ε hε
    obtain ⟨b, hb, h1⟩ := hx ε hε
    exact ⟨v.σ.symm b, (sigma_preserves_subfield_closure v hb).2, by rw [← map_sub, valuation_sigma_symm]; exact h1⟩

def valuation_ring_equiv_1 : valuation_subfield v ≃+* valuation_subfield v where
  toFun x := ⟨v.σ x, (sigma_preserves_valuation_subring v x.2).1⟩
  invFun x := ⟨v.σ.symm x, (sigma_preserves_valuation_subring v x.2).2⟩
  left_inv x := Subtype.ext (v.σ.symm_apply_apply _)
  right_inv x := Subtype.ext (v.σ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul v.σ _ _)
  map_add' x y := Subtype.ext (map_add v.σ _ _)

def localization_of_circuit (wed_100 : IntegralValuations_3.val_166 v) (s : HomogeneousMonomialCircuit) : Loc p where
  toHomogeneousMonomialCircuit := s
  v := v
  cp := wed_100
  w := padic_complex_valuation v
  valuation_le_pow_of_mem_pow := fun x => Iff.rfl
  K := valuation_subfield v
  σ := valuation_ring_equiv_1 v
  hK := ⟨fun x => rfl, fun x => Iff.rfl⟩
  ϖ := Units.mk0 (p : valuation_subfield v) (by
    intro h
    have := congrArg (fun z : valuation_subfield v => (z : ℂ)) h
    simp only [Subfield.coe_zero] at this
    exact (residue_prime v).ne_zero (by exact_mod_cast this))
  hϖ := rfl

end h_arg_2832

theorem automorphic_norm_bound : automorphic_norm_condition_1 := by
  refine ⟨fun p v s wed_100 => ⟨localization_of_circuit v wed_100 s, rfl, rfl⟩, fun p e => ?_⟩
  exact ⟨uniformizer_ideal_property e, prime_ring_integer_subring e, prime_ring_valuation_subring e, frobenius_lift_endomorphism e, bijective_valuation_endomorphism e, residue_field_is_alg_closed_4 e, exists_integer_subring_approximation e,
    fun a => fixed_iff_rational_approximation e a⟩

end finite_scale_index.RankedValueSpace
