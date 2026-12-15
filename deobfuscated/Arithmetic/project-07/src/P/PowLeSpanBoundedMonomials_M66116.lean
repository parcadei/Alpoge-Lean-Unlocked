module
public import P.TorusFourierSum_M54818
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2

namespace fourth_moment_count_bound

open w_arith.PolynomialMeasure_10 Finset

private def integer_pair_count (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((integer_box 4 n ×ˢ integer_box 4 n).filter fun q => q.1 + q.2 = v).card

private def integer_quadruples (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (integer_box 4 n ×ˢ integer_box 4 n).image fun q => q.1 + q.2

private theorem sum_sq_repr_eq_sum_pairs (n : ℕ) :
    ∑ v ∈ integer_quadruples n, integer_pair_count n v ^ 2 =
      ∑ p ∈ integer_box 4 n ×ˢ integer_box 4 n, integer_pair_count n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := integer_quadruples n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem lattice_weight_one_eq_energy (n : ℕ) :
    lattice_weight_sum 4 n (fun _ => 1) = ((∑ v ∈ integer_quadruples n, integer_pair_count n v ^ 2 : ℕ) : ℝ) := by
  rw [sum_sq_repr_eq_sum_pairs]
  simp only [lattice_weight_sum, quartic_relation_sum, norm_one, mul_one, integer_pair_count, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem card_box_sq_eq_sum_repr (n : ℕ) :
    (integer_box 4 n).card ^ 2 = ∑ v ∈ integer_quadruples n, integer_pair_count n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem nat_abs_le_sqrt_of_mem_box {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ integer_box 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, complex_family_size, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem card_box_sumset_le (n : ℕ) : (integer_quadruples n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : integer_quadruples n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v wed_100
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 wed_100
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := nat_abs_le_sqrt_of_mem_box hx i
    have h₂ := nat_abs_le_sqrt_of_mem_box hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (integer_quadruples n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem pow_le_span_bounded_monomials (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end fourth_moment_count_bound

open fourth_moment_count_bound Finset in
theorem fourth_moment_count_estimate : fourth_moment_count_bound := by
  intro n hn
  have hcs : ((integer_box 4 n).card ^ 2) ^ 2 ≤ (integer_quadruples n).card * ∑ v ∈ integer_quadruples n, integer_pair_count n v ^ 2 := by
    rw [card_box_sq_eq_sum_repr]
    exact sq_sum_le_card_mul_sum_sq
  have log_height_nat_cast_le_finrank_mul : (integer_box 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ integer_quadruples n, integer_pair_count n v ^ 2 := by
    calc (integer_box 4 n).card ^ 4 = ((integer_box 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ integer_quadruples n, integer_pair_count n v ^ 2 :=
        Nat.mul_le_mul_right _ ((card_box_sumset_le n).trans (pow_le_span_bounded_monomials n hn))
  rw [lattice_weight_one_eq_energy]
  exact_mod_cast log_height_nat_cast_le_finrank_mul

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
