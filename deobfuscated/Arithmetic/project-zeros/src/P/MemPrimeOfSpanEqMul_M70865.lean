module

public import P.NatCastMemOfDvdSpan_M84483
public import P.HouseLeIff_M35004

@[expose] public section

namespace com_125.complex_realization_condition

open NumberField

variable {L : Type*} [Field L] [NumberField L]

theorem mem_prime_of_span_eq_mul {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h : Ideal.span {π} = 𝔓 * 𝔪) :
    π ∈ 𝔓 := by
  have hle : Ideal.span {π} ≤ 𝔓 := h ▸ (Ideal.mul_le_left : 𝔓 * 𝔪 ≤ 𝔓)
  exact (Ideal.span_singleton_le_iff_mem 𝔓).mp hle

theorem not_mem_of_span_factorization {P m₀ : ℕ} (hP : P.Prime) (hm : 0 < m₀) (h_loc_19757 : m₀ < P)
    {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h_prime_20 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L))
    (h : Ideal.span {π} = 𝔓 * 𝔪) (h_ne_224 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : π ∉ 𝔓 ^ 2 := by
  intro hπ
  have eva_108 : 𝔓 ≠ ⊥ := prime_over_ne_bot hP h_prime_20
  have h1 : 𝔓 ^ 2 ∣ 𝔓 * 𝔪 := by
    rw [Ideal.dvd_iff_le, ← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  rw [pow_two, mul_dvd_mul_iff_left eva_108] at h1
  exact nat_cast_not_mem_prime_over hP h_prime_20 hm h_loc_19757 (Ideal.le_of_dvd h1 (nat_cast_mem_of_dvd_span h_ne_224))

theorem prime_norm_factorization_estimate {P Q m₀ : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hm : 0 < m₀)
    (h_loc_19757 : m₀ < P) (hPQ : P ≠ Q) {𝔓 𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h_prime_20 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) (h_arg_7956 : Ideal.absNorm 𝔓 = P)
    (h_arg_12172 : 𝔔.IsPrime) (h_arg_14205 : Ideal.absNorm 𝔔 = Q) (h : Ideal.span {H} = 𝔔 * 𝔪)
    (h_ne_224 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : H ∉ 𝔓 := by
  intro hH
  have hp : 𝔓.IsPrime := h_prime_20.1
  have hle : 𝔔 * 𝔪 ≤ 𝔓 := by
    rw [← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hH
  rcases hp.mul_le.mp hle with h1 | h1
  · have h_ne_zero_368 : 𝔔 ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at h_arg_14205
      exact hQ.ne_zero h_arg_14205.symm
    have heq : 𝔔 = 𝔓 := (h_arg_12172.isMaximal h_ne_zero_368).eq_of_le hp.ne_top h1
    rw [heq, h_arg_7956] at h_arg_14205
    exact hPQ h_arg_14205
  · exact nat_cast_not_mem_prime_over hP h_prime_20 hm h_loc_19757 (h1 (nat_cast_mem_of_dvd_span h_ne_224))

theorem generator_dvd_mul_of_mem {m₀ : ℕ} {𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h : Ideal.span {H} = 𝔔 * 𝔪) (h_ne_224 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) :
    ∀ x ∈ 𝔔, H ∣ (m₀ : 𝓞 L) * x := by
  intro x hx
  rw [← Ideal.mem_span_singleton, h, mul_comm 𝔔 𝔪]
  exact Ideal.mul_mem_mul (nat_cast_mem_of_dvd_span h_ne_224) hx

theorem exists_small_quotient_of_congruent {m₀ : ℕ} (hm : 0 < m₀) {π H : 𝓞 L} {t : ℝ}
    (hq : Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) π =
      Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) H)
    (hh : house ((π - H : 𝓞 L) : L) ≤ m₀ * t) :
    ∃ w : 𝓞 L, π = H + m₀ * w ∧ house (w : L) ≤ t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, by rw [← hw]; ring, ?_⟩
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hm').mp ((house_nonneg _).trans hh)
  rw [com_125.house_le_iff ht]
  intro φ
  have h2 := (com_125.house_le_iff (by positivity)).mp hh φ
  rw [hw] at h2
  push_cast at h2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hm'

end com_125.complex_realization_condition
