import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.BoxAddMultiple_M33510
import P.IdealConditionOne_M88849

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem cyclic_extension_ideal_condition [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ two_operator_vanishing_principle.ideal_galois_condition K L p)
    (S : Finset (Ideal (𝓞 K)))
    (h_loc_15541 : ∀ p ∈ S, two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have h_loc_6878 : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p h_loc_6878 Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := two_operator_vanishing_principle.frobenius_scaling_unique hab h_loc_6878 (h_loc_2301 p h_loc_6878)
      (h_loc_15541 p hpS)
    obtain ⟨Dua_101, h_arg_2145, h_le_6021⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * Dua_101, mul_ne_zero hP0 h_arg_2145, ?_⟩
    rw [map_mul, hP, h_le_6021]

theorem cyclic_galois_extension_criterion [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ two_operator_vanishing_principle.ideal_galois_condition K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_on_closed_ball_of_frequently : two_operator_vanishing_principle.submodule_group_condition_8.ideal_family_condition K (· ∈ S)) (h_loc_15541 : ∀ p ∈ S, two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, height_ratio_le, hle⟩ := two_operator_vanishing_principle.galois_integrality_condition K L hcyc
  have h_loc_19151 : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact h_loc_2301 p hp ((height_ratio_le p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq h_loc_19151.symm)
  have h_mem_2089 : ∀ a : 𝓞 K, a ≠ 0 → two_operator_vanishing_principle.ideal_element_condition_3 K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : two_operator_vanishing_principle.ideal_index_2 K L ⊤ ≤ 1 := by
    unfold two_operator_vanishing_principle.ideal_index_2
    have key : ∀ I : two_operator_vanishing_principle.ideal_galois_type K ⊤, two_operator_vanishing_principle.ideal_congruent K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, blo_104, heq, hsupp⟩ := nonvanishing_on_closed_ball_of_frequently I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := cyclic_extension_ideal_condition hcyc h_loc_2301 S h_loc_15541 J blo_104 hsupp
      refine ⟨a, b, ⊤, B, h_mem_2089 a ha, h_mem_2089 b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : two_operator_vanishing_principle.ideal_galois_type K ⊤ => two_operator_vanishing_principle.ideal_congruent K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : two_operator_vanishing_principle.ideal_galois_type K ⊤ => two_operator_vanishing_principle.ideal_congruent K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : two_operator_vanishing_principle.ideal_galois_type K ⊤ => two_operator_vanishing_principle.ideal_congruent K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : two_operator_vanishing_principle.ideal_galois_type K ⊤ => two_operator_vanishing_principle.ideal_congruent K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
