import P.WittPolynomialWitness_M39600

noncomputable section

namespace ExplicitBounds_1.Curves_1

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (derivation_triple : Derivation K B B)

private theorem derivation_triple_mul (a b : B) : derivation_triple (a * b) = a * derivation_triple b + b * derivation_triple a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem weighted_derivative_recurrence_1 (g u : B) (j : ℕ) :
    weighted_derivative_seq derivation_triple g u (j + 2) = g * derivation_triple (weighted_derivative_seq derivation_triple g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (derivation_triple g * weighted_derivative_seq derivation_triple g u (j + 1)) := rfl

private theorem weighted_derivative_seq_mul_const {c : B} (hc : derivation_triple c = 0) (g u : B) :
    ∀ j, weighted_derivative_seq derivation_triple g (c * u) j = c * weighted_derivative_seq derivation_triple g u j
  | 0 => rfl
  | 1 => by simp [weighted_derivative_seq, hc]
  | j + 2 => by
    rw [weighted_derivative_recurrence_1, weighted_derivative_recurrence_1, weighted_derivative_seq_mul_const hc g u (j + 1),
      derivation_triple_mul, hc]
    ring

private theorem weighted_derivative_seq_add (g u v : B) :
    ∀ j, weighted_derivative_seq derivation_triple g (u + v) j = weighted_derivative_seq derivation_triple g u j + weighted_derivative_seq derivation_triple g v j
  | 0 => rfl
  | 1 => map_add derivation_triple u v
  | j + 2 => by
    rw [weighted_derivative_recurrence_1, weighted_derivative_recurrence_1, weighted_derivative_recurrence_1,
      weighted_derivative_seq_add g u v (j + 1), map_add]
    ring

theorem weighted_operator_mul_const (p : ℕ) (g wei_121 : B) {c : B} (hc : derivation_triple c = 0) (u : B) :
    derivation_combination p derivation_triple g wei_121 (c * u) = c * derivation_combination p derivation_triple g wei_121 u := by
  simp only [derivation_combination, weighted_derivative_seq_mul_const derivation_triple hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem weighted_operator_add_1 (p : ℕ) (g wei_121 u v : B) :
    derivation_combination p derivation_triple g wei_121 (u + v) = derivation_combination p derivation_triple g wei_121 u + derivation_combination p derivation_triple g wei_121 v := by
  simp only [derivation_combination, weighted_derivative_seq_add, mul_add, Finset.sum_add_distrib]
  ring

theorem transform_sub_pow_mul_mem_span (p : ℕ) (g wei_121 u : B) :
    derivation_combination p derivation_triple g wei_121 u - g ^ (2 * p) * u ∈ Ideal.span {wei_121} := by
  rw [derivation_combination, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem derivation_mem_span_power {wei_121 x : B} (n : ℕ) (hx : x ∈ Ideal.span {wei_121 ^ n}) :
    derivation_triple x ∈ Ideal.span {wei_121 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [derivation_triple_mul, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * derivation_triple wei_121, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow wei_121 (Nat.sub_le n 1))

private theorem weighted_derivative_product_first (g wei_121 E : B) (hw0 : derivation_triple wei_121 = g) :
    weighted_derivative_seq derivation_triple g (wei_121 * E) 1 = wei_121 * weighted_derivative_seq derivation_triple g E 1 + g * E := by
  simp only [weighted_derivative_seq, derivation_triple_mul, hw0]
  ring

private theorem weighted_derivative_seq_mul (g wei_121 E : B) (hw0 : derivation_triple wei_121 = g) :
    ∀ j, weighted_derivative_seq derivation_triple g (wei_121 * E) (j + 2) =
      wei_121 * weighted_derivative_seq derivation_triple g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * weighted_derivative_seq derivation_triple g E (j + 1)
  | 0 => by
    rw [weighted_derivative_recurrence_1, weighted_derivative_recurrence_1, weighted_derivative_product_first derivation_triple g wei_121 E hw0]
    simp only [weighted_derivative_seq, map_add, derivation_triple_mul, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := weighted_derivative_recurrence_1 derivation_triple g E j
    rw [weighted_derivative_recurrence_1, weighted_derivative_recurrence_1 derivation_triple g E (j + 1),
      weighted_derivative_seq_mul g wei_121 E hw0 j]
    simp only [map_add, derivation_triple_mul, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem weighted_derivative_seq_divisibility (p : ℕ) (g wei_121 tez_100 E : B)
    (hw1 : derivation_triple tez_100 = -(wei_121 ^ (p - 1) * g)) :
    ∀ j, weighted_derivative_seq derivation_triple g (tez_100 * E) j - tez_100 * weighted_derivative_seq derivation_triple g E j ∈
      Ideal.span {wei_121 ^ (p - j)}
  | 0 => by simp [weighted_derivative_seq]
  | 1 => by
    rw [weighted_derivative_seq, weighted_derivative_seq, derivation_triple_mul, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := weighted_derivative_seq_divisibility p g wei_121 tez_100 E hw1 (j + 1)
    have hD := derivation_mem_span_power derivation_triple _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {wei_121 ^ (p - (j + 1))} ≤ Ideal.span {wei_121 ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow wei_121 (by omega))
    have hw : derivation_triple tez_100 ∈ Ideal.span {wei_121 ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow wei_121 (by omega))))
    have heq : weighted_derivative_seq derivation_triple g (tez_100 * E) (j + 2) - tez_100 * weighted_derivative_seq derivation_triple g E (j + 2) =
        g * derivation_triple (weighted_derivative_seq derivation_triple g (tez_100 * E) (j + 1) - tez_100 * weighted_derivative_seq derivation_triple g E (j + 1)) +
          g * weighted_derivative_seq derivation_triple g E (j + 1) * derivation_triple tez_100 - ((2 * j + 1 : ℕ) : B) * derivation_triple g *
          (weighted_derivative_seq derivation_triple g (tez_100 * E) (j + 1) - tez_100 * weighted_derivative_seq derivation_triple g E (j + 1)) := by
      rw [weighted_derivative_recurrence_1, weighted_derivative_recurrence_1, map_sub, derivation_triple_mul derivation_triple tez_100]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem weighted_derivative_factorial_expansion (p : ℕ) [CharP K p] (g wei_121 E : B) (hw0 : derivation_triple wei_121 = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (wei_121 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-wei_121) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          weighted_derivative_seq derivation_triple g (wei_121 * E) j =
      (-wei_121) ^ (n + 1) * wei_121 * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * weighted_derivative_seq derivation_triple g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      weighted_derivative_product_first derivation_triple g wei_121 E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      weighted_derivative_factorial_expansion p g wei_121 E hw0 n (by omega), weighted_derivative_seq_mul derivation_triple g wei_121 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem transform_mem_span_pow (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g wei_121 E : B)
    (hw0 : derivation_triple wei_121 = g) :
    derivation_combination p derivation_triple g wei_121 (wei_121 * E) ∈ Ideal.span {wei_121 ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [derivation_combination, weighted_derivative_factorial_expansion derivation_triple (q + 2) g wei_121 E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * weighted_derivative_seq derivation_triple g E (q + 1), by ring⟩

theorem transform_mem_pair_span (p : ℕ) (g wei_121 tez_100 E : B) (hw1 : derivation_triple tez_100 = -(wei_121 ^ (p - 1) * g)) :
    derivation_combination p derivation_triple g wei_121 (tez_100 * E) ∈ Ideal.span {wei_121 ^ p, tez_100} := by
  have h1 : tez_100 ∈ Ideal.span ({wei_121 ^ p, tez_100} : Set B) := Ideal.subset_span (by simp)
  have h0 : wei_121 ^ p ∈ Ideal.span ({wei_121 ^ p, tez_100} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (weighted_derivative_seq_divisibility derivation_triple p g wei_121 tez_100 E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have ten_101 : wei_121 ^ p = wei_121 ^ j * wei_121 ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [ten_101, neg_pow]
  ring

end ExplicitBounds_1.Curves_1
