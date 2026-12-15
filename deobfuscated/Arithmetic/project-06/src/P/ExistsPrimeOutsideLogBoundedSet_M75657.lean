module
public import P.ExistsIntegerInIntervalOfPrimeBound_M61744
public import P.ExistsMaximalIdealOfDvdNorm_M92290
public import P.ExponentMemConductor_M28787
public import P.LogExponentLe_M05293
public import P.HouseLeOfForallInfinitePlace_M18232

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def integer_ring_height_cutoff (d : ℕ) (S₀ B : ℝ) : ℕ := ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊

noncomputable def analytic_cutoff (d : ℕ) (S₀ B : ℝ) : ℕ := (3 * integer_ring_height_cutoff d S₀ B) ^ d

theorem exists_prime_outside_log_bounded_set (θ : 𝓞 K) {B : ℝ} (h_mem_2112 : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ l, l.Prime → l ∣ RingOfIntegers.exponent θ → l ∈ S) {S₀ : ℝ} (h_loc_5334 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ l ≤ analytic_cutoff (finrank ℚ K) S₀ B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set N := integer_ring_height_cutoff d S₀ B with h_loc_22791
  have hceil : 1000 * (d : ℝ) * S₀ ^ 2 + 2 * B ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := (house_nonneg _).trans h_mem_2112
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have h_mem_842 : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
  have h1 : 2 * B ≤ (N : ℝ) := by nlinarith
  have h2 : 1000 * (d : ℝ) * S₀ ^ 2 ≤ N := by linarith
  have lie_103 : (0 : ℝ) < N := by nlinarith
  obtain ⟨n, hn, l, hl, h_mem_1551, hdvd⟩ := exists_integer_in_interval_of_prime_bound θ h_mem_2112 hS h_loc_5334 hsum h1 h2
  have hb := norm_sub_house_bounds θ h_mem_2112 h1 hn
  have habs : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
    have : (0 : ℝ) < ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := by
      rw [habs]
      exact lt_of_lt_of_le (by positivity) hb.1
    exact_mod_cast this
  have hle : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≤ (3 * N) ^ d := by
    have : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ d := by
      rw [habs]
      push_cast
      exact hb.2
    exact_mod_cast this
  obtain ⟨q, hq, hlq, hxq⟩ := exists_maximal_ideal_of_dvd_norm hl hdvd
  have h_le_873 : ¬ l ∣ RingOfIntegers.exponent θ := fun h => h_mem_1551 (parabolic_lie_automorphism_exp_of_nilpotent_ad l hl h)
  exact ⟨l, hl, h_mem_1551, (Nat.le_of_dvd hpos hdvd).trans hle, q, hq, hlq,
    abs_norm_eq_prime_of_congruence θ hl hlq h_le_873 hxq, n, hxq⟩

theorem exists_prime_avoiding_set_and_integer (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (h_mem_2112 : house (θ : K) ≤ B) {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (h_loc_5334 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
      l ≤ analytic_cutoff (finrank ℚ K) (S₀ + finrank ℚ K ^ 2 * Real.log (2 * B)) B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set m := RingOfIntegers.exponent θ with hm
  obtain ⟨hm0, h_le_3717⟩ := log_exponent_le θ hθ hB h_mem_2112
  set S' := S ∪ m.primeFactors with h_arg_2607
  have hS' : ∀ l ∈ S', l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · exact Nat.prime_of_mem_primeFactors h
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ l, l.Prime → l ∣ m → l ∈ S' := fun l hl h =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hm0.ne'⟩)
  have hfac : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    have height_bound_prod : ∑ p ∈ m.primeFactors, Real.log p =
        Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [height_bound_prod]
    have hpp : 0 < ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpp)
      (by exact_mod_cast Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hsum' : ∑ l ∈ S', Real.log l ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := m.primeFactors)
      (f := fun l : ℕ => Real.log l)
    have h_exists_36 : 0 ≤ ∑ l ∈ S ∩ m.primeFactors, Real.log (l : ℝ) :=
      Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith
  have h_le_3737 : 1 ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ d ^ 2 * Real.log (2 * B) := by positivity
    linarith
  obtain ⟨l, hl, h_loc_785, hlb, h_mem_588⟩ :=
    exists_prime_outside_log_bounded_set θ h_mem_2112 hS' parabolic_lie_automorphism_exp_of_nilpotent_ad h_le_3737 hsum'
  refine ⟨l, hl, fun h => h_loc_785 (Finset.mem_union_left _ h), fun h => h_loc_785 (parabolic_lie_automorphism_exp_of_nilpotent_ad l hl h), hlb, h_mem_588⟩

theorem discriminant_bound_and_prime_avoidance {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ}
    (h_loc_5334 : 1 ≤ S₀) (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ discriminant_bound_2 (discr K).natAbs ∧
      ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
        l ≤ analytic_cutoff (finrank ℚ K)
          (S₀ + finrank ℚ K ^ 2 * Real.log (2 * discriminant_bound_2 (discr K).natAbs))
          (discriminant_bound_2 (discr K).natAbs) ∧
        ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
          ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  obtain ⟨θ, hθ, h_mem_2112⟩ := exists_integral_generator_house_le (K := K)
  have hB : 1 ≤ discriminant_bound_2 (discr K).natAbs := by
    rw [discriminant_bound_2, Real.one_le_sqrt]
    nlinarith [sq_nonneg (NumberField.hermiteTheorem.boundOfDiscBdd (discr K).natAbs : ℝ)]
  exact ⟨θ, hθ, h_mem_2112, exists_prime_avoiding_set_and_integer θ hθ hB h_mem_2112 hS h_loc_5334 hsum⟩
