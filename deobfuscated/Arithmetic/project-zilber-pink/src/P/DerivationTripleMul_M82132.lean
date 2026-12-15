import P.TripleSubOneMulEqZero_M98518

noncomputable section

namespace w_arith.D

namespace projection_ideal_membership

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (derivation_triple : Derivation K B B)

theorem derivation_triple_mul (a b : B) : derivation_triple (a * b) = a * derivation_triple b + b * derivation_triple a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem weighted_derivative_one (g u : B) : weighted_derivative_sequence derivation_triple g u 1 = derivation_triple u := rfl

theorem weighted_derivative_recurrence_2 (g u : B) (j : ℕ) :
    weighted_derivative_sequence derivation_triple g u (j + 2) =
      g * derivation_triple (weighted_derivative_sequence derivation_triple g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (derivation_triple g * weighted_derivative_sequence derivation_triple g u (j + 1)) := rfl

theorem weighted_derivative_succ (g u : B) (j : ℕ) :
    weighted_derivative_sequence derivation_triple g u (j + 1 + 1) =
      g * derivation_triple (weighted_derivative_sequence derivation_triple g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (derivation_triple g * weighted_derivative_sequence derivation_triple g u (j + 1)) := rfl

theorem weighted_derivative_sequence_smul {c : B} (hc : derivation_triple c = 0) (g u : B) (j : ℕ) :
    weighted_derivative_sequence derivation_triple g (c * u) j = c * weighted_derivative_sequence derivation_triple g u j := by
  have key : ∀ j, weighted_derivative_sequence derivation_triple g (c * u) j = c * weighted_derivative_sequence derivation_triple g u j ∧
      weighted_derivative_sequence derivation_triple g (c * u) (j + 1) = c * weighted_derivative_sequence derivation_triple g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, weighted_derivative_one, weighted_derivative_one, derivation_triple_mul, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [weighted_derivative_succ, weighted_derivative_succ, ih.2, derivation_triple_mul, hc]
      ring
  exact (key j).1

theorem weighted_derivative_sequence_add (g u v : B) (j : ℕ) : weighted_derivative_sequence derivation_triple g (u + v) j = weighted_derivative_sequence derivation_triple g u j + weighted_derivative_sequence derivation_triple g v j := by
  have key : ∀ j, weighted_derivative_sequence derivation_triple g (u + v) j = weighted_derivative_sequence derivation_triple g u j + weighted_derivative_sequence derivation_triple g v j ∧
      weighted_derivative_sequence derivation_triple g (u + v) (j + 1) = weighted_derivative_sequence derivation_triple g u (j + 1) + weighted_derivative_sequence derivation_triple g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, weighted_derivative_one, weighted_derivative_one, weighted_derivative_one, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [weighted_derivative_succ derivation_triple g (u + v), weighted_derivative_succ derivation_triple g u, weighted_derivative_succ derivation_triple g v, ih.2, map_add]
      ring
  exact (key j).1

theorem projection_smul (p : ℕ) (g wei_121 : B) {c : B} (hc : derivation_triple c = 0) (u : B) :
    proj p derivation_triple g wei_121 (c * u) = c * proj p derivation_triple g wei_121 u := by
  simp only [proj, weighted_derivative_sequence_smul derivation_triple hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem projection_add (p : ℕ) (g wei_121 u v : B) :
    proj p derivation_triple g wei_121 (u + v) = proj p derivation_triple g wei_121 u + proj p derivation_triple g wei_121 v := by
  simp only [proj, weighted_derivative_sequence_add, mul_add, Finset.sum_add_distrib]
  ring

theorem projection_congr_mod_linear_factor (p : ℕ) (g wei_121 u : B) :
    proj p derivation_triple g wei_121 u - g ^ (2 * p) * u ∈ Ideal.span {wei_121} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem derivation_mem_span_power {wei_121 x : B} (n : ℕ) (hx : x ∈ Ideal.span {wei_121 ^ n}) :
    derivation_triple x ∈ Ideal.span {wei_121 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [derivation_triple_mul, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * derivation_triple wei_121, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow wei_121 (Nat.sub_le n 1))

theorem weighted_derivative_mul_linear (g wei_121 E : B) (hw0 : derivation_triple wei_121 = g) :
    weighted_derivative_sequence derivation_triple g (wei_121 * E) 1 = wei_121 * weighted_derivative_sequence derivation_triple g E 1 + g * E := by
  rw [weighted_derivative_one, weighted_derivative_one, derivation_triple_mul, hw0]
  ring

theorem weighted_derivative_recurrence (g wei_121 E : B) (hw0 : derivation_triple wei_121 = g) (i : ℕ) :
    weighted_derivative_sequence derivation_triple g (wei_121 * E) (i + 2) =
      wei_121 * weighted_derivative_sequence derivation_triple g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * weighted_derivative_sequence derivation_triple g E (i + 1) := by
  induction i with
  | zero =>
    rw [weighted_derivative_recurrence_2 derivation_triple g (wei_121 * E) 0, weighted_derivative_recurrence_2 derivation_triple g E 0]
    simp only [zero_add, weighted_derivative_mul_linear derivation_triple g wei_121 E hw0, weighted_derivative_one, map_add, derivation_triple_mul, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := weighted_derivative_recurrence_2 derivation_triple g E i
    rw [weighted_derivative_recurrence_2 derivation_triple g (wei_121 * E) (i + 1), weighted_derivative_recurrence_2 derivation_triple g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, derivation_triple_mul, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem weighted_derivative_mem_ideal_power (p : ℕ) (g wei_121 tez_100 E : B) (hw1 : derivation_triple tez_100 = -(wei_121 ^ (p - 1) * g)) (j : ℕ) :
    weighted_derivative_sequence derivation_triple g (tez_100 * E) j - tez_100 * weighted_derivative_sequence derivation_triple g E j ∈ Ideal.span {wei_121 ^ (p - j)} := by
  have key : ∀ j, (weighted_derivative_sequence derivation_triple g (tez_100 * E) j - tez_100 * weighted_derivative_sequence derivation_triple g E j ∈ Ideal.span {wei_121 ^ (p - j)}) ∧
      (weighted_derivative_sequence derivation_triple g (tez_100 * E) (j + 1) - tez_100 * weighted_derivative_sequence derivation_triple g E (j + 1) ∈ Ideal.span {wei_121 ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show tez_100 * E - tez_100 * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, weighted_derivative_one, weighted_derivative_one, derivation_triple_mul, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := derivation_mem_span_power derivation_triple _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : weighted_derivative_sequence derivation_triple g (tez_100 * E) (j + 1 + 1) - tez_100 * weighted_derivative_sequence derivation_triple g E (j + 1 + 1) =
          g * derivation_triple (weighted_derivative_sequence derivation_triple g (tez_100 * E) (j + 1) - tez_100 * weighted_derivative_sequence derivation_triple g E (j + 1)) +
            g * (weighted_derivative_sequence derivation_triple g E (j + 1) * derivation_triple tez_100) -
            ((2 * j + 1 : ℕ) : B) * derivation_triple g * (weighted_derivative_sequence derivation_triple g (tez_100 * E) (j + 1) - tez_100 * weighted_derivative_sequence derivation_triple g E (j + 1)) := by
        rw [weighted_derivative_succ derivation_triple g (tez_100 * E) j, weighted_derivative_succ derivation_triple g E j, map_sub, derivation_triple_mul derivation_triple tez_100]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow wei_121 (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow wei_121 (by omega))))
  exact (key j).1

theorem projection_taylor_expansion (p : ℕ) [CharP K p] (g wei_121 v E : B) (hw0 : derivation_triple wei_121 = g)
    (wed_100 : v = -wei_121) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (wei_121 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * weighted_derivative_sequence derivation_triple g (wei_121 * E) j =
      v ^ (n + 1) * wei_121 * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        weighted_derivative_sequence derivation_triple g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, weighted_derivative_mul_linear derivation_triple g wei_121 E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (wei_121 * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * wed_100
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, weighted_derivative_recurrence derivation_triple g wei_121 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * weighted_derivative_sequence derivation_triple g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * weighted_derivative_sequence derivation_triple g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * weighted_derivative_sequence derivation_triple g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * wed_100

theorem projection_mul_mem_ideal_power (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g wei_121 E : B) (hw0 : derivation_triple wei_121 = g) :
    proj p derivation_triple g wei_121 (wei_121 * E) ∈ Ideal.span {wei_121 ^ p} := by
  have h2 := hp.out.two_le
  have key := projection_taylor_expansion derivation_triple p g wei_121 (-wei_121) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * weighted_derivative_sequence derivation_triple g E (p - 2 + 1), ?_⟩
  have hw : wei_121 ^ p = wei_121 ^ (p - 2 + 1) * wei_121 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem projection_mem_two_generator_ideal (p : ℕ) (g wei_121 tez_100 E : B) (hw1 : derivation_triple tez_100 = -(wei_121 ^ (p - 1) * g)) :
    proj p derivation_triple g wei_121 (tez_100 * E) ∈ Ideal.span {wei_121 ^ p, tez_100} := by
  have h1 : tez_100 ∈ Ideal.span ({wei_121 ^ p, tez_100} : Set B) := Ideal.subset_span (by simp)
  have h0 : wei_121 ^ p ∈ Ideal.span ({wei_121 ^ p, tez_100} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm tez_100 E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have h_le_639 : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (weighted_derivative_mem_ideal_power derivation_triple p g wei_121 tez_100 E hw1 j)
    have hX : weighted_derivative_sequence derivation_triple g (tez_100 * E) j = weighted_derivative_sequence derivation_triple g E j * tez_100 + z * wei_121 ^ (p - j) := by
      rw [hz]
      ring
    have ten_101 : wei_121 ^ p = wei_121 ^ j * wei_121 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' h_le_639]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * wei_121 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (weighted_derivative_sequence derivation_triple g E j * tez_100 + z * wei_121 ^ (p - j)) =
        ((-1) ^ j * wei_121 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * weighted_derivative_sequence derivation_triple g E j) * tez_100 +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * wei_121 ^ p := by
      rw [ten_101]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end projection_ideal_membership

theorem derivation_combination : projection_ideal_membership := by
  unfold projection_ideal_membership
  intro p _ K _ _ B _ _ _ derivation_triple g wei_121 tez_100 _ hw0 hw1
  refine ⟨fun c u hc => projection_ideal_membership.projection_smul derivation_triple p g wei_121 hc u, fun u v => projection_ideal_membership.projection_add derivation_triple p g wei_121 u v,
    fun u => projection_ideal_membership.projection_congr_mod_linear_factor derivation_triple p g wei_121 u, fun E => ⟨?_, projection_ideal_membership.projection_mem_two_generator_ideal derivation_triple p g wei_121 tez_100 E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (projection_ideal_membership.projection_mul_mem_ideal_power derivation_triple p g wei_121 E hw0)

end w_arith.D
