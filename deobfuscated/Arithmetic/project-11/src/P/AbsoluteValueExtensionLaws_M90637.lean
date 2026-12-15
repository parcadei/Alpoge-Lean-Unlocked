import P.ExistsAlgClosedValuationExtension_M94603

section

noncomputable section
namespace ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime.MarkedSubalgebraFamily

private lemma factorization_eq_zero_of_not_mem_prime_factors {m p : ℕ} (h : p ∉ m.primeFactors) :
    m.factorization p = 0 :=
  Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])

private lemma sum_factorization_mul_log_1 {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact (Finset.sum_subset hS fun p _ hp => by simp [factorization_eq_zero_of_not_mem_prime_factors hp]).symm

private lemma log_rational_norm_eq_factorization_sub_mul (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log (rational_place_norm (some q) x) =
      ((x.den.factorization q : ℝ) - (x.num.natAbs.factorization q : ℝ)) * Real.log (q : ℕ) := by
  have hq : (q : ℕ).Prime := q.2
  simp only [rational_place_norm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat_def, Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  simp only [padicValInt]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

end ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime.MarkedSubalgebraFamily

namespace ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime
open MarkedSubalgebraFamily

theorem absolute_value_extension_laws : AbsoluteValueExtensionLaws := by
  refine ⟨fun w x => ?_, fun q => ?_, fun x hx => ?_⟩
  · cases w with
    | none => simp [exists_alg_closed_valuation_extension, rational_place_norm]
    | some q => simp [exists_alg_closed_valuation_extension, rational_place_norm]
  · haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    intro a b
    simp only [exists_alg_closed_valuation_extension, Option.elim, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  · set n := x.num.natAbs with h_arg_13580
    set d := x.den with h_arg_11332
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
    have hd : d ≠ 0 := x.den_nz
    have hnd : n * d ≠ 0 := mul_ne_zero hn hd
    set S := (n * d).primeFactors with h_arg_6805
    set T : Finset Nat.Primes := S.subtype Nat.Prime with h_arg_13751
    have hnS : n.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right n d) hnd
    have h_mem_842 : d.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left d n) hnd
    set g : ℕ → ℝ := fun p => ((d.factorization p : ℝ) - (n.factorization p : ℝ)) * Real.log
        p with h_arg_10410
    have hsome : ∀ q : Nat.Primes, Real.log (rational_place_norm (some q) x) = g q := fun q => log_rational_norm_eq_factorization_sub_mul q hx
    have h_loc_17422 : Real.log (rational_place_norm none x) = Real.log n - Real.log d := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      have hnum : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hx)
      have hden : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
      have habs : (n : ℝ) = |(x.num : ℝ)| := by
        rw [h_arg_13580, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simp only [rational_place_norm, Option.elim, Real.log_abs]
      rw [hcast, Real.log_div hnum hden, habs, Real.log_abs]
    have h_loc_17137 : ∀ h : ℕ → ℝ, ∑ q ∈ T, h q = ∑ p ∈ S, h p := fun h => by
      rw [h_arg_13751]
      exact Finset.sum_subtype_of_mem h fun p hp => Nat.prime_of_mem_primeFactors hp
    have house_zero_2 : ∀ p ∉ S, g p = 0 := fun p hp => by
      simp [h_arg_10410, factorization_eq_zero_of_not_mem_prime_factors (fun h => hp (hnS h)),
        factorization_eq_zero_of_not_mem_prime_factors (fun h => hp (h_mem_842 h))]
    have hsupp : (Function.support fun w => Real.log (rational_place_norm w x)) ⊆ ↑(Finset.insertNone T) := by
      intro w hw
      cases w with
      | none => simp
      | some q =>
        rw [Finset.mem_coe, Finset.some_mem_insertNone, h_arg_13751]
        exact Finset.mem_subtype.mpr (by_contra fun h => hw ((hsome q).trans (house_zero_2 q h)))
    have h_loc_24556 : (Function.support fun w => |Real.log (rational_place_norm w x)|) ⊆ ↑(Finset.insertNone T) :=
        fun w hw =>
      hsupp (by simpa [Function.mem_support] using hw)
    refine ⟨(Finset.insertNone T).finite_toSet.subset hsupp, ?_, ?_⟩
    · rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insertNone, h_loc_17422]
      simp_rw [hsome]
      rw [h_loc_17137 g, h_arg_10410]
      simp only [sub_mul, Finset.sum_sub_distrib, sum_factorization_mul_log_1 hnS,
          sum_factorization_mul_log_1 h_mem_842]
      ring
    · rw [finsum_eq_sum_of_support_subset _ h_loc_24556, Finset.sum_insertNone, h_loc_17422]
      simp_rw [hsome]
      rw [h_loc_17137 fun p => |g p|]
      have hbound : ∑ p ∈ S, |g p| ≤ Real.log d + Real.log n := by
        rw [← sum_factorization_mul_log_1 h_mem_842, ← sum_factorization_mul_log_1 hnS,
            ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hL : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have ha : (0 : ℝ) ≤ d.factorization p := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
        rw [h_arg_10410, abs_mul, abs_of_nonneg hL, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hL
      have h_loc_19600 : AbcStatement_1.ht x = Real.log (max (n : ℝ) (d : ℝ)) := by
        rw [h_arg_13580, h_arg_11332, AbcStatement_1.ht, Module.finrank_self, Nat.cast_one, div_one,
          Rat.logHeight₁_eq_log_max, Nat.cast_max]
      have hn1 : Real.log n ≤ AbcStatement_1.ht x := by
        rw [h_loc_19600]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (le_max_left _ _)
      have exists_normalized_moment_derivative : Real.log d ≤ AbcStatement_1.ht x := by
        rw [h_loc_19600]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (le_max_right _ _)
      rcases abs_cases (Real.log n - Real.log d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime
