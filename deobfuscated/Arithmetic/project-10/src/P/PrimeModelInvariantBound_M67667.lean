module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma curve_of_invariants_c_four (A B : ℤ) : (curve_of_invariants A B).c₄ = -48 * A := by
  simp [curve_of_invariants, c₄, b₂, b₄]
  ring

private lemma curve_of_invariants_c_six (A B : ℤ) : (curve_of_invariants A B).c₆ = -864 * B := by
  simp [curve_of_invariants, c₆, b₂, b₄, b₆]
  ring

private lemma curve_of_invariants_discriminant (A B : ℤ) : (curve_of_invariants A B).Δ = -16 * weierstrass_invariant A B := by
  simp [curve_of_invariants, weierstrass_invariant, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma padic_norm_two_mul_three_pow (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma padic_norm_le_inv_of_lt_one {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma padic_pow_dvd_of_norm_le {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma int_pow_dvd_of_padic_norm_le {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma exists_scaling_of_model_invariants {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : IsModelOf_1 W ((curve_of_invariants A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * weierstrass_invariant A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, curve_of_invariants_c_four] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, curve_of_invariants_c_six] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, curve_of_invariants_discriminant] at h
    simpa using h.symm

private lemma local_prime_count_of_reduction_type (h_arg_13648 : curve_prime_divisibility_condition) (hp : 5 ≤ p) {A B : ℤ}
    (h_loc_10644 : prime_pair_condition p A B) (hD : weierstrass_invariant A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : SzpiroCase} (hW : IsModelOf_1 W ((curve_of_invariants A B).baseChange ℚ_[p]))
    (hκ : has_reduction_type W κ) : local_prime_count p A B + κ.reduction_multiplicity = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, h_loc_21644, hΔ⟩ := exists_scaling_of_model_invariants hW
  have h_loc_20836 : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have h_loc_18535 : ‖(48 : ℚ_[p])‖ = 1 := by simpa using padic_norm_two_mul_three_pow hp 4 1
  have h_loc_10105 : ‖(864 : ℚ_[p])‖ = 1 := by simpa using padic_norm_two_mul_three_pow hp 5 3
  have h_loc_9707 : ‖(16 : ℚ_[p])‖ = 1 := by simpa using padic_norm_two_mul_three_pow hp 4 0
  have h_loc_8080 : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, h_loc_18535]
  have h_loc_8830 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [h_loc_21644, h_loc_10105]
  have h_ne_zero_1140 : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(weierstrass_invariant A B : ℚ_[p])‖ := by simp [hΔ, h_loc_9707]
  obtain ⟨-, h₀, h₁, h₂⟩ := h_arg_13648 p hp W κ h_loc_20836 hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := padic_norm_le_inv_of_lt_one hlt
    refine absurd ⟨padic_pow_dvd_of_norm_le ?_, padic_pow_dvd_of_norm_le ?_⟩ (h_arg_13648 p hp W κ h_loc_20836 hκ).1
    · rw [h_loc_8080]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [h_ne_zero_1140]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have h_loc_22085 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ weierstrass_invariant A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_ne_zero_1140, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h_loc_13618 : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_loc_8080, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [local_prime_count, h₅, ↓reduceIte]
    split_ifs with h_loc_6066 h_loc_15843
    · exact h₂ (h_loc_22085.2 h_loc_6066) (h_loc_13618.2 h_loc_15843)
    · exact h₁ (h_loc_22085.2 h_loc_6066) (mt h_loc_13618.1 h_loc_15843)
    · exact (zero_add _).trans (h₀ (mt h_loc_22085.1 h_loc_6066))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      padic_norm_le_inv_of_lt_one (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (h_loc_10644 ⟨int_pow_dvd_of_padic_norm_le (hbound (PadicInt.norm_le_one W.c₄) h_loc_8080),
      int_pow_dvd_of_padic_norm_le (hbound (PadicInt.norm_le_one W.c₆) h_loc_8830)⟩).elim

theorem prime_model_invariant_bound : prime_model_condition := by
  intro h_arg_9474 h_arg_13648 p hp five_le_prime_1 A B h_loc_10644 hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : SzpiroCase} :=
    local_prime_count_of_reduction_type (W := W) (κ := κ) h_arg_13648 five_le_prime_1 h_loc_10644 hD
  have hE : ((curve_of_invariants A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, curve_of_invariants_discriminant]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := h_arg_9474 p _ hE
  have hmem : local_prime_count p A B ∈ oggValues_1 ((curve_of_invariants A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [local_discriminant_exponent, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end Corollaries_1.ConductorCount_1
