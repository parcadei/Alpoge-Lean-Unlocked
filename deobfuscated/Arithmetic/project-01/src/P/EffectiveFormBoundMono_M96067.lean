module
public import P.Cone_M91212
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

namespace cone_jacobian_level_of_degree_bound

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) := (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_flatten_polynomial {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g k : ℕ} (hq : q.natDegree ≤ k)
    (hc : ∀ i, Bounded_1 g (q.coeff i)) : Bounded_1 (g + k + (k + 1)) (flatten_polynomial_1 q) := by
  rw [flatten_polynomial_1, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
  have h := ((bombieri_lang_height_conjecture_holds_1 (σ ⊕ Unit) ℕ (g + k) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (k + 1))
    (fun i => (rename Sum.inl).toRingHom (q.coeff i) * X (Sum.inr ()) ^ i) fun i hi => ?_).1
  · rwa [Finset.card_range] at h
  · rw [Finset.mem_range] at hi
    exact mv_polynomial_mul_bounded_add ((bombieri_lang_height_conjecture_holds_1 σ (σ ⊕ Unit) g g (q.coeff i) (q.coeff i)).2.2.2.2.2.2.2.2.2.1 (hc i) Sum.inl)
      (effective_form_bound_mono (by omega) (bounded_pow_1 ((bombieri_lang_height_conjecture_holds_1 (σ ⊕ Unit) (σ ⊕ Unit) 0 0 0 0).2.2.1 (Sum.inr ())) i))

theorem degree_and_coeff_le_of_bounded {σ : Type} {g L N : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hg : g ≤ L)
    (hN : 2 ^ L ≤ N) : P.totalDegree ≤ N ∧ ∀ a, |P.coeff a| ≤ N := by
  have h2 : 2 ^ g ≤ N := (Nat.pow_le_pow_right (by norm_num) hg).trans hN
  have hL : L < 2 ^ L := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self L | exact Nat.lt_two_pow_2 L
  refine ⟨hP.1.trans (hg.trans (hL.le.trans hN)), fun a => ?_⟩
  by_cases h0 : P.coeff a = 0
  · simp [h0]
  · have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 h0
    have : (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs :=
      Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hP.2).trans h2

end cone_jacobian_level_of_degree_bound

open cone_jacobian_level_of_degree_bound in
public theorem projective_polynomial_condition_17 : cone_jacobian_level_of_degree_bound := by
  intro ι α β γ K _ _ _ _ _ s ρ n m N w θ u v π hN
  obtain ⟨log_height_le_of_size_bound, hF, hΔ, hnum, -, -, -⟩ := π.size
  have hlo_146 : 2 ^ ((m + 1) * (3 * s + 3) ^ 2) ≤ N := le_trans (Nat.le_add_left _ _) hN
  have hle_103 : card γ * card α ≤ N := le_trans (Nat.le_add_right _ _) hN
  have h_le_7039 : (m + 1) * (3 * s + 3) ^ 2 < 2 ^ ((m + 1) * (3 * s + 3) ^ 2) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.lt_two_pow_2 _
  have hsq : 6 * s + 2 ≤ (3 * s + 3) ^ 2 := by nlinarith
  have h_loc_22077 : m * (6 * s + 2) ≤ (m + 1) * (3 * s + 3) ^ 2 := Nat.mul_le_mul (Nat.le_succ m) hsq
  have hsL : 5 * s + 1 ≤ (m + 1) * (3 * s + 3) ^ 2 := by nlinarith
  have hA := bounded_flatten_polynomial hF.1 hF.2
  have hnA := fun o => bounded_flatten_polynomial (hnum o).1 (hnum o).2
  have h_lt_600 : (Polynomial.derivative π.F).natDegree ≤ s :=
    (Polynomial.natDegree_derivative_le _).trans (by have := hF.1; omega)
  have h_cont_98 : ∀ i, Bounded_1 (s + s) ((Polynomial.derivative π.F).coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i + 1 ≤ s
    · have hC : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1) = C ((i : ℤ) + 1) := by simp
      rw [hC]
      refine mv_polynomial_mul_bounded_add (hF.2 (i + 1)) ((bombieri_lang_height_conjecture_holds_1 (Fin (n + 2)) (Fin (n + 2))         s s 0 0).2.2.2.1 _ ?_)
      have : i + 1 < 2 ^ s := lt_of_le_of_lt hi (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self s | exact Nat.lt_two_pow_2 s)
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega), zero_mul]
      exact (bombieri_lang_height_conjecture_holds_1 (Fin (n + 2)) (Fin (n + 2)) (s + s) (s + s) 0 0).2.1
  have hD := mv_polynomial_mul_bounded_add ((bombieri_lang_height_conjecture_holds_1 (Fin (n + 2)) (Fin (n + 2) ⊕ Unit) s s π.Δ π.Δ).2.2.2.2.2.2.2.2.2.1 hΔ Sum.inl)
    (bounded_flatten_polynomial h_lt_600 h_cont_98)
  refine ⟨{flatten_polynomial_1 π.F}, fun _ => π.F, by
      show Ideal.span (({flatten_polynomial_1 π.F} : Finset (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) :
        Set (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) = Ideal.span {flatten_polynomial_1 π.F}
      rw [Finset.coe_singleton],
    (Finset.card_singleton _).le.trans (Nat.one_le_two_pow.trans hlo_146), fun G hG => ?_, fun y => ?_, ?_, ?_, ?_,
    ?_, fun _ => ?_, ?_, fun f => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · have hG' : G = flatten_polynomial_1 π.F := Finset.mem_singleton.1 hG
    subst hG'
    exact degree_and_coeff_le_of_bounded hA (by omega) hlo_146
  · refine ⟨π.monic.1, by cases y; exact Ideal.subset_span rfl, hF.1.trans (by omega),
      fun k => degree_and_coeff_le_of_bounded (hF.2 k) (by omega) hlo_146⟩
  · show Fintype.card (Fin (n + 2)) ≤ N
    rw [Fintype.card_fin]; omega
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show Fintype.card (γ × α) ≤ N
    rw [Fintype.card_prod]; exact hle_103
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show π.wt ≤ N
    omega
  · show 2 * m * π.Δ.totalDegree ≤ N
    have h1 : 2 * m * π.Δ.totalDegree ≤ 2 * m * s := Nat.mul_le_mul_left _ hΔ.1
    have h2 : 2 * m * s ≤ m * (6 * s + 2) := by nlinarith
    omega
  · exact degree_and_coeff_le_of_bounded (bounded_pow_1 (mv_polynomial_mul_bounded_add (hnA _) (hnA _)) m) (by nlinarith) hlo_146
  · exact degree_and_coeff_le_of_bounded hD (by omega) hlo_146
  · exact degree_and_coeff_le_of_bounded hA (by omega) hlo_146

end w_arith.AbelianHeights_1.GradedOperatorExpansion
