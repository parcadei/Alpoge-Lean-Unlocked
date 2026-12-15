module
public import P.RingBifiltration_M69999

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.RingBifiltration
open Polynomial
variable {T : Type*} [CommRing T] (Φ : RingBifiltration T)

private theorem division_in_polynomial_bifiltration [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polynomial_bifiltration w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.polynomial_bifiltration w).F a b →
      ∃ q r : T[X], q ∈ (Φ.polynomial_bifiltration w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.polynomial_bifiltration w).F a b ∧
        r + D * q = N ∧ r.degree < D.degree := by
  induction n with
  | zero =>
    intro a b N hN hNF
    have h0 : N = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp hN
    subst h0
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by
      rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hm.ne_zero⟩
  | succ n ih =>
    intro a b N hN hNF
    by_cases hlt : N.degree < D.degree
    · exact ⟨0, N, zero_mem _, hNF, by simp, hlt⟩
    rw [not_lt] at hlt
    have lie_103 : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr lie_103
    have h_loc_5735 : P ∈ (Φ.polynomial_bifiltration w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.polynomial_bifiltration w).mul_mem (Φ.constant_mem_polynomial_bifiltration w ((Φ.mem_polynomial_bifiltration_iff.1 hNF) N.natDegree))
        ((Φ.polynomial_bifiltration w).pow_mem_witt_evaluation_submodule (Φ.variable_mem_polynomial_bifiltration w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have h_loc_22298 : P * D ∈ (Φ.polynomial_bifiltration w).F a b := by
      convert (Φ.polynomial_bifiltration w).mul_mem h_loc_5735 hD using 2
      simp
    have exists_weighted_homogeneous_monic_relation : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree lie_103,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left exists_weighted_homogeneous_monic_relation.symm lie_103
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree lie_103] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF h_loc_22298)
    refine ⟨q + P, r, add_mem hq h_loc_5735, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem mod_by_monic_mem_bifiltration {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polynomial_bifiltration w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.polynomial_bifiltration w).F a b) :
    N %ₘ D ∈ (Φ.polynomial_bifiltration w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have exists_weighted_homogeneous_monic_relation : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.division_in_polynomial_bifiltration hm hD (N.natDegree + 1) exists_weighted_homogeneous_monic_relation hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem div_monic_mem_bifiltration {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polynomial_bifiltration w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.polynomial_bifiltration w).F a b) :
    N /ₘ D ∈ (Φ.polynomial_bifiltration w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have exists_weighted_homogeneous_monic_relation : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.division_in_polynomial_bifiltration hm hD (N.natDegree + 1) exists_weighted_homogeneous_monic_relation hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end w_arith.scalar_extension_condition_1.RingBifiltration
