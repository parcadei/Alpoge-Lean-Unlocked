module
public import P.ExistsPrimeSupportLogBound_M39336
public import P.DiscriminantEstimateLeHeightBound_M67238

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sum_union_le_of_nonneg (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)
  linarith

private lemma false_of_distinct_primes_mem_proper_ideal {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊤)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (eva_108 : l ≠ l') (h : (l : 𝓞 K) ∈ I)
    (h' : (l' : 𝓞 K) ∈ I) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 eva_108)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply hI
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma logarithmic_constants_le_linear (d : ℝ) (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have par_101 : 3 * Real.log 2 ≤ 3 * d * Real.log 2 := by nlinarith
  nlinarith

theorem prime_le_weierstrass_height_bound (h_loc_7162 : modular_integrality_condition) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, finite_place_order q (x k) = 0 := by
  classical
  choose S hSp h_loc_24510 h_mem_2445 using fun k => exists_prime_support_log_bound (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_mem_894 : ∀ l ∈ T, l.Prime := by
    intro l hl
    rw [hT, Finset.mem_union] at hl
    rcases hl with hl | hl
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.1 hl]; exact Nat.prime_three
    · simp only [Finset.mem_union] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · exact hSp 0 l hl
      · exact hSp 1 l hl
      · exact hSp 2 l hl
      · exact hSp 3 l hl
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have exh_100 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have h_loc_14135 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K * (h + 9) := by
    have h_mem_1088 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_union_le_of_nonneg {2, 3} (S 0 ∪ S 1 ∪ S 2 ∪ S 3) exh_100
    have hu1 := sum_union_le_of_nonneg (S 0 ∪ S 1 ∪ S 2) (S 3) exh_100
    have hu2 := sum_union_le_of_nonneg (S 0 ∪ S 1) (S 2) exh_100
    have hu3 := sum_union_le_of_nonneg (S 0) (S 1) exh_100
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := logarithmic_constants_le_linear (finrank ℚ K) exists_normalized_moment_derivative
    have h0 := h_mem_2445 0
    have h1 := h_mem_2445 1
    have h2 := h_mem_2445 2
    have h3 := h_mem_2445 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_loc_4601, hlb, q, h_loc_19374, hlq, module_condition_of_extension⟩ :=
    h_loc_7162 K T (8 * finrank ℚ K * (h + 9)) h_mem_894 hS0 h_loc_14135
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hB := discriminant_estimate_le_height_bound (finrank ℚ K) (discr K).natAbs h Module.finrank_pos hD hh
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at hB
  have hle_127 : (l : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have exc_100 : l ≠ 2 := fun e => h_loc_4601 (by rw [hT, e]; simp)
  have h_loc_12444 : l ≠ 3 := fun e => h_loc_4601 (by rw [hT, e]; simp)
  have h_mem_945 : 5 ≤ l := by
    by_contra hlt
    have h_loc_3173 := hl.two_le
    interval_cases l
    · exact exc_100 rfl
    · exact h_loc_12444 rfl
    · exact absurd hl (by norm_num)
  by_cases mul_map_div_of_fixed : l = p
  · left
    rw [← mul_map_div_of_fixed]
    exact hle_127
  · right
    have h_ne_9 : q ≠ ⊥ := by
      intro e
      rw [e, Ideal.absNorm_bot] at module_condition_of_extension
      exact hl.ne_zero module_condition_of_extension.symm
    refine ⟨l, ⟨q, h_loc_19374.isPrime, h_ne_9⟩, hl, h_mem_945, mul_map_div_of_fixed, hle_127, module_condition_of_extension, fun k => ?_⟩
    by_contra hk
    obtain ⟨l', h_arg_1337, h_arg_2132⟩ := h_loc_24510 k ⟨q, h_loc_19374.isPrime, h_ne_9⟩ hk
    have h_loc_9066 := hsub k h_arg_1337
    exact false_of_distinct_primes_mem_proper_ideal h_loc_19374.ne_top hl (h_mem_894 l' h_loc_9066) (fun e => h_loc_4601 (e ▸ h_loc_9066)) hlq h_arg_2132

end Corollaries_1
