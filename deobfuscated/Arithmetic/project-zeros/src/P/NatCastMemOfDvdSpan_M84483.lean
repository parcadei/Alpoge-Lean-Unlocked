module

public import P.AbsNormEqPrimeAndUnramified_M44806
public import P.ConvexBodyVolumeBound_M64554

@[expose] public section

namespace com_125

open NumberField

variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem nat_cast_mem_of_dvd_span {𝔪 : Ideal (𝓞 L)} {m : ℕ}
    (h : 𝔪 ∣ Ideal.span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  Ideal.le_of_dvd h (Ideal.subset_span rfl)

theorem nat_cast_not_mem_prime_over {Q m : ℕ} (hQ : Q.Prime) {𝔓 : Ideal (𝓞 L)}
    (h_prime_20 : 𝔓 ∈ (Ideal.span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (h_loc_17958 : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := h_prime_20.2
  have h := Ideal.over_def 𝔓 (Ideal.span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]
    exact hmem
  rw [← h, Ideal.mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

variable (L) in
theorem exists_prime_principal_multiple [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ exceptional_primes L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ Ideal.absNorm 𝔓 = P ∧
      Ideal.span {π} = 𝔓 * 𝔪 ∧ Ideal.absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := com_125.Field.exists_balanced_ideal_representatives L
  refine ⟨c, C, hc, hC, fun P hP => ?_⟩
  have hPp : P.Prime := hP.1
  have := prime_span_is_maximal hPp
  obtain ⟨𝔓, h_prime_20⟩ : ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (abs_norm_eq_prime_and_unramified hP h_prime_20).1
  obtain ⟨π, -, -, hσ, 𝔪, hlo_136, hnorm, hdvd⟩ := h 𝔓 (prime_over_ne_bot hPp h_prime_20)
  refine ⟨𝔓, 𝔪, π, h_prime_20, hn, hlo_136, Nat.le_floor hnorm, hdvd, fun σ => ?_⟩
  rw [← hn]
  exact hσ σ

end com_125
