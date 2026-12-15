import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.SumExEqIteDvd_M71685
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.InertiaEqBot_M46765
import P.ClosureFrobeniusPrimes_M27635
import P.IsCyclicOfInjectiveCharacter_M75715
import P.BoxAddMultiple_M33510
import P.DescendedCharacterRestrict_M86658
import P.AlgebraMapRestrictNormalSmul_M10642
import P.IdealGaloisIffInertiaNeBot_M10454
import P.FiniteHeightOneIdeals_M54677

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem ideal_character_eq_of_restriction (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (is_admissible_shift.ideal_character_of_galois_character hr χ).toFun p = (is_admissible_shift.ideal_character_of_galois_character hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with h_loc_18013
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ two_operator_vanishing_principle.ideal_galois_condition K K' p →
      ψ (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K K' p) = 1 := by
    intro p hp hap h_loc_2301
    obtain ⟨Q, h_monic_31, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := two_operator_vanishing_principle.exists_prime_above hab hp h_loc_2301 Q hQ
    have combine_arithmetic_bounds := two_operator_vanishing_principle.inertia_eq_bot_1 h_loc_2301 Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [combine_arithmetic_bounds] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K K' p) = χ' (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K K' p) := Units.ext hh
    rw [h_loc_18013, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (is_admissible_shift.finite_height_one_ideals (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with h_arg_5314
  have hm : m ≠ ⊥ := by
    rw [h_arg_5314, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ two_operator_vanishing_principle.ideal_galois_condition K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun h_loc_2301 => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have wed_100 : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q h_monic_31 hQ
      have := h_monic_31
      change Q.under (𝓞 K) = p at hQ
      have hr' := h_loc_2301
      rw [← hQ] at hr'
      exact (two_operator_vanishing_principle.integer_polynomial_pair_condition.ideal_galois_iff_inertia_ne_bot Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) wed_100
  have hc : IsCyclic Gal(↥(two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ)/K) :=
    two_operator_vanishing_principle.is_cyclic_of_injective_character _ (two_operator_vanishing_principle.integer_polynomial_pair_condition.galois_character_map_injective ψ)
  have nonvanishing_on_closed_ball_of_frequently := two_operator_vanishing_principle.closure_frobenius_primes two_operator_vanishing_principle.galois_integrality_condition hc m hm
  have exists_det_difference_representation : ∀ g : Gal(↥(two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ)/K), two_operator_vanishing_principle.integer_polynomial_pair_condition.descended_galois_character ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ two_operator_vanishing_principle.ideal_galois_condition K (two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ) p ∧ IsCoprime p m ∧
        two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K (two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ) p = g} := by
      rw [nonvanishing_on_closed_ball_of_frequently]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ two_operator_vanishing_principle.ideal_galois_condition K (two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ) p ∧ IsCoprime p m ∧
        two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K (two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ) p = g} ≤ (two_operator_vanishing_principle.integer_polynomial_pair_condition.descended_galois_character ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, h_arg_12810, hcop, rfl⟩
      obtain ⟨hap, h_loc_2301⟩ := good p hp hcop
      obtain ⟨Q, h_monic_31, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := two_operator_vanishing_principle.exists_prime_above hab hp h_loc_2301 Q hQ
      have hτ := two_operator_vanishing_principle.integer_polynomial_pair_condition.arith_frobenius_restrict_normal (two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ) hσ
      have hQF : (Q.under (𝓞 (two_operator_vanishing_principle.integer_polynomial_pair_condition.derivation_constant_field_3 ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at h_arg_12810
      have e := two_operator_vanishing_principle.integer_polynomial_pair_condition.character_frobenius_eq (two_operator_vanishing_principle.integer_polynomial_pair_condition.descended_galois_character ψ) h_arg_12810 hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, two_operator_vanishing_principle.integer_polynomial_pair_condition.descended_character_restrict]
      exact key p hp hap h_loc_2301
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← two_operator_vanishing_principle.integer_polynomial_pair_condition.descended_character_restrict ψ σ]
    exact exists_det_difference_representation _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [h_loc_18013, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end Deduction_1.IdealSeries
