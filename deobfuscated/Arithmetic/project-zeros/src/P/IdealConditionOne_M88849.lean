import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.InertiaEqBot_M46765

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem ideal_condition_one (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K)) : ideal_element_condition_3 K F m 1 :=
  ⟨one_ne_zero, by simp, fun v _ => by simp⟩

private theorem exists_coprime_prime_over {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p)
    (I : Ideal (𝓞 K)) : I ≠ ⊥ → IsCoprime I m → ∃ A : Ideal (𝓞 F), A ≠ ⊥ ∧
      IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) A = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd Ideal.zero_eq_bot h0
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨⊤, top_ne_bot, ?_, Ideal.relNorm_top (𝓞 K)⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  | h₃ a p ha hp ih =>
    intro eva_108 hcop
    have hp0 : p ≠ ⊥ := fun e => eva_108 (by rw [e, Ideal.bot_mul])
    have ha0 : a ≠ ⊥ := fun e => eva_108 (by rw [e, Ideal.mul_bot])
    have projection_intertwines_matrix : IsCoprime p m := hcop.of_mul_left_left
    have ham : IsCoprime a m := hcop.of_mul_left_right
    have h_loc_6878 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
    obtain ⟨P, hP0, hPc, h_mem_1963⟩ := h p h_loc_6878 projection_intertwines_matrix
    obtain ⟨A, h_ne_zero_861, h_loc_13737, hAn⟩ := ih ha0 ham
    refine ⟨P * A, fun e => (Ideal.mul_eq_bot.mp e).elim hP0 h_ne_zero_861, hPc.mul_left h_loc_13737, ?_⟩
    rw [map_mul, h_mem_1963, hAn]

theorem exists_coprime_ideal_above {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p) :
    ideal_index_2 K F m ≤ 1 := by
  have htop : IsCoprime (⊤ : Ideal (𝓞 F)) (m.map (algebraMap (𝓞 K) (𝓞 F))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have h_loc_2910 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  let T : ideal_galois_type K m := ⟨⊤, top_ne_bot, h_loc_2910⟩
  have key : ∀ I : ideal_galois_type K m,
      Quot.mk (fun I J : ideal_galois_type K m => ideal_congruent K F m I.1 J.1) I = Quot.mk _ T := by
    intro I
    apply Quot.sound
    obtain ⟨A, h_ne_zero_861, h_loc_13737, hAn⟩ := exists_coprime_prime_over m h I.1 I.2.1 I.2.2
    refine ⟨1, 1, ⊤, A, ideal_condition_one K F m, ideal_condition_one K F m, top_ne_bot, h_ne_zero_861, htop,
      h_loc_13737, ?_⟩
    simp [Ideal.relNorm_top (𝓞 K), hAn, T]
  have hsub : Subsingleton (Quot fun I J : ideal_galois_type K m => ideal_congruent K F m I.1 J.1) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quot.ind with
    | mk a =>
      induction y using Quot.ind with
      | mk b => exact (key a).trans (key b).symm
  have : Finite (Quot fun I J : ideal_galois_type K m => ideal_congruent K F m I.1 J.1) := Finite.of_subsingleton
  exact Finite.card_le_one_iff_subsingleton.2 hsub

theorem frobenius_scaling_unique {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (hab : ∀ a b : Gal(F/K), a * b = b * a)
    {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_loc_2301 : ¬ ideal_galois_condition K F p) (h1 : frobenius_scaling_of_pow_mem_subring K F p = 1) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ P.under (𝓞 K) = p ∧ Ideal.relNorm (𝓞 K) P = p := by
  obtain ⟨Q, h_monic_31, h_loc_1754⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p
  have h_loc_16678 : Q.under (𝓞 K) = p := h_loc_1754.1.symm
  have := h_monic_31
  have := h_loc_1754
  have := hp
  have hfr := exists_prime_above hab hp h_loc_2301 Q h_loc_16678
  rw [h1] at hfr
  have hfin : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hfr
  have hx : ∀ x : 𝓞 F ⧸ Q, x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := hfr y
    simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hy
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact hy
  rw [h_loc_16678] at hx hfin
  set q := Nat.card (𝓞 K ⧸ p) with hq
  have exists_ad_nilpotent_eigenvector_of_row_pairings : p ≠ ⊤ := hp.ne_top
  have tangent_size_one_of_height_axioms : 1 < q := Finite.one_lt_card
  let : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 F ⧸ Q) := Module.finite_of_finite (𝓞 K ⧸ p)
  let : Fintype (𝓞 F ⧸ Q) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 F ⧸ Q) ≤ q := by
    have eva_108 := FiniteField.X_pow_card_sub_X_ne_zero (K' := 𝓞 F ⧸ Q) tangent_size_one_of_height_axioms
    have hsub : (Finset.univ : Finset (𝓞 F ⧸ Q)).val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ Q)).roots := by
      intro a _
      rw [Polynomial.mem_roots eva_108]
      simp [hx a]
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ tangent_size_one_of_height_axioms, Finset.card_univ] at this
    rw [Nat.card_eq_fintype_card]
    exact this
  have ten_101 : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 F ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg p Q (R := 𝓞 K)
    simpa [Submodule.cardQuot_apply, hq] using this
  have hf : Q.inertiaDeg (𝓞 K) = 1 := by
    have hpos := Ideal.inertiaDeg_pos Q (𝓞 K)
    by_contra eva_108
    have h2 : 2 ≤ Q.inertiaDeg (𝓞 K) := by omega
    have : q ^ 2 ≤ q ^ Q.inertiaDeg (𝓞 K) := Nat.pow_le_pow_right (by omega) h2
    have : q < q ^ 2 := by nlinarith
    omega
  refine ⟨Q, h_monic_31, h_loc_16678, ?_⟩
  rw [Ideal.relNorm_eq_pow_of_isMaximal Q p, hf, pow_one]

end

end two_operator_vanishing_principle

end Deduction_1
