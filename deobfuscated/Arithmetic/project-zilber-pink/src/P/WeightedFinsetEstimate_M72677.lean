module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_7

theorem one_add_pow_le_linear_1 {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    push_cast at h ⊢
    have h' : 2 * n * x ≤ 1 := by nlinarith
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (ih h') (by linarith : (0 : ℝ) ≤ 1 + x),
      mul_le_mul_of_nonneg_right h' hx]

theorem add_pow_le_linear_error {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ)
    (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n := by
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := by gcongr; linarith
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ _ := by gcongr; exact one_add_pow_le_linear_1 hε      n hn

theorem linear_error_le_sub_pow {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n := by
  have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) n
  simp only [mul_neg, ← sub_eq_add_neg] at h3
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by gcongr
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n

section Cells
variable {B : Type} [Fintype B] [DecidableEq B]

def eli_100 (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊

variable {q : B → ℝ} {a Δ : ℝ}

theorem mem_combined_iff (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ eli_100 q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  have tan_101 : ∀ β, 0 < q β := fun β => by linarith [hq β]
  simp [eli_100, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, tan_101]

theorem ceil_interval_card_error_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith : x ≤ x + y)), abs_le]
  have := Nat.ceil_lt_add_one hx
  have := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith [Nat.le_ceil x, Nat.le_ceil (x + y)]

theorem card_elimination_set_le (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((eli_100 q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  have tan_101 : ∀ β, 0 ≤ q β := fun β => by linarith [hq β]
  rw [eli_100, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const (Δ + 1),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => by positivity) fun β _ => ?_
  have := (abs_le.1 (ceil_interval_card_error_le_one (mul_nonneg ha (tan_101 β)) (mul_nonneg hΔ (tan_101 β)))).2
  rw [← add_mul] at this
  nlinarith [hq β]

theorem product_le_box_card (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((eli_100 q a Δ).card : ℝ) := by
  have tan_101 : ∀ β, 0 ≤ q β := fun β => by linarith [hq β]
  rw [eli_100, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const (Δ - 1),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (tan_101 β) (by linarith)) fun β _ => ?_
  have := (abs_le.1 (ceil_interval_card_error_le_one (mul_nonneg ha (tan_101 β))
    (mul_nonneg (by linarith) (tan_101 β)))).1
  rw [← add_mul] at this
  nlinarith [hq β]
end Cells

section PlaceAveragingData
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}

end PlaceAveragingData

theorem weighted_finset_estimate {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V)
    (hr : 0 < r)
    (hη : 0 ≤ η) (complex_coordinates : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (local_condition_1 : T₁.card ≤ (1 + η) * V) (h_arg_13822 : (1 - η) * V ≤ T₂.card)
    (h_loc_12865 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (h_arg_3732 : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (h_arg_10142 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have h_loc_13140 : 0 ≤ η * r := mul_nonneg hη hr.le
  have hT₂ : T₂.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < T₂.card := by nlinarith
    exact_mod_cast this
  obtain ⟨t', h_arg_9048, ht'⟩ := Finset.exists_le_of_sum_le hT₂ (f := m)
    (g := fun _ => (1 + 4 * η) * r) (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right h_arg_13822 (by positivity : 0 ≤ (1 + 4 * η) * r),
        mul_nonneg (mul_nonneg (mul_nonneg hV.le hr.le) hη) (by linarith : (0 : ℝ) ≤ 2 - 4 * η)])
  obtain ⟨t, htT, ht⟩ := Finset.exists_le_of_sum_le ne (f := fun _ => ε * (1 - 3 * η) * r)
    (g := fun t => ε * m t - k t) (by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : 0 ≤ ε * (1 - 3 * η) * r := mul_nonneg (mul_nonneg hε.le (by linarith)) hr.le
      nlinarith [mul_le_mul_of_nonneg_right local_condition_1 h0, mul_le_mul_of_nonneg_left h_loc_12865 hε.le,
        mul_nonneg (mul_nonneg (mul_nonneg hε.le hV.le) hr.le) (mul_self_nonneg η)])
  have ht : ε * (1 - 3 * η) * r ≤ ε * m t - k t := ht
  have ht' : m t' ≤ (1 + 4 * η) * r := ht'
  have hst := step t htT t' h_arg_9048
  have hm : (1 - 3 * η) * r ≤ m t := by
    by_contra hc
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) hε, hk t]
  have h7 : m t - (1 - 3 * η) * r ≤ 7 * η * r + k t := by linarith
  have prime_condition_of_integral_matrix : k t ≤ η * r := by
    nlinarith [mul_le_mul_of_nonneg_left h7 hε.le, mul_le_mul_of_nonneg_right hε' (hk t),
      mul_le_mul_of_nonneg_right hε' h_loc_13140]
  exact ⟨t, htT, abs_le.2 ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_7
