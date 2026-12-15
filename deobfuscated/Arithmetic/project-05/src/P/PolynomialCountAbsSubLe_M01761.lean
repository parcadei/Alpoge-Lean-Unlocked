module
public import P.SieveCountBound_M28414

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

private theorem periodic_dvd_polynomial_eval (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem card_roots_interval_eq_complexity (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = polynomial_complexity f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (periodic_dvd_polynomial_eval f n), polynomial_complexity,
    Nat.count_eq_card_filter_range]

private theorem polynomial_count_add_period (f : ℤ[X]) (n X : ℕ) :
    polynomial_count_bound_2 f n (X + n) = polynomial_count_bound_2 f n X + polynomial_complexity f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [polynomial_count_bound_2, polynomial_count_bound_2, hI, hI, ← card_roots_interval_eq_complexity f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem polynomial_count_add_blocks (f : ℤ[X]) (n Q R : ℕ) :
    polynomial_count_bound_2 f n (n * Q + R) = Q * polynomial_complexity f n + polynomial_count_bound_2 f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, polynomial_count_add_period, ih]
    ring

private theorem polynomial_count_le_complexity (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : polynomial_count_bound_2 f n X ≤ polynomial_complexity f n := by
  have h := polynomial_count_add_blocks f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : polynomial_count_bound_2 f n 0 = 0 := by simp [polynomial_count_bound_2]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem polynomial_count_abs_sub_le : polynomial_count_error_bound := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := polynomial_count_le_complexity f n R hR
  have hc : polynomial_count_bound_2 f n X = Q * polynomial_complexity f n + polynomial_count_bound_2 f n R := by
    rw [hX]; exact polynomial_count_add_blocks f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h_loc_24704 : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * polynomial_complexity f n / n = Q * polynomial_complexity f n + R * polynomial_complexity f n / n := by
    rw [h_loc_24704]; field_simp
  have hρ : (0 : ℝ) ≤ polynomial_complexity f n := by positivity
  have h_loc_5131 : (R : ℝ) * polynomial_complexity f n / n ≤ polynomial_complexity f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have hlo_118 : (0 : ℝ) ≤ R * polynomial_complexity f n / n := by positivity
  have hD' : (polynomial_count_bound_2 f n R : ℝ) ≤ polynomial_complexity f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (polynomial_count_bound_2 f n R) : (0 : ℝ) ≤ _)]

end w_arith.FinitePolynomialEstimates
