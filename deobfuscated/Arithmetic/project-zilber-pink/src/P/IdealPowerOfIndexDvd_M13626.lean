import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterEqValue_M28548
import P.ClosureFrobeniusPrimes_M27635
import P.PowMemZpowersPowIff_M01647
import P.TwoLeAbsNormMaximalIdeal_M82665

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem ideal_power_of_index_dvd {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < ideal_index_2 K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : ideal_index_2 K L m ∣ k) : ideal_congruent K L m (q ^ k) ⊤ := by
  have hfin : Finite (valuation_matches_extension.galois_index_type K L m) :=
    Nat.finite_of_card_ne_zero (by rw [valuation_matches_extension.card_galois_index_type]; omega)
  have := valuation_matches_extension.galois_index_is_cancel_mul K L m
  let s : valuation_matches_extension.ideal_submonoid K m := ⟨q, hq⟩
  have hfo : ∀ y : valuation_matches_extension.galois_index_type K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have h_loc_20395 : Nat.card (valuation_matches_extension.galois_index_type K L m)ˣ = ideal_index_2 K L m := by
    rw [← valuation_matches_extension.card_galois_index_type K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : valuation_matches_extension.galois_index_type K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((valuation_matches_extension.ideal_congruence K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((valuation_matches_extension.ideal_congruence K L m).mk' s)).unit ^ ideal_index_2 K L m = 1 := by
      rw [← h_loc_20395]
      exact pow_card_eq_one'
    have h2 : ((valuation_matches_extension.ideal_congruence K L m).mk' s) ^ ideal_index_2 K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (valuation_matches_extension.ideal_congruence K L m).mk' (s ^ k) = (valuation_matches_extension.ideal_congruence K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : ideal_congruent K L m (s ^ k).1 (1 : valuation_matches_extension.ideal_submonoid K m).1 :=
    (Con.eq (valuation_matches_extension.ideal_congruence K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem exists_modulus_of_faithful_character (hH : ideal_character_series_continuation) (h₁ : galois_measure_principle)
    (h₂ : galois_coefficient_condition) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ ideal_galois_condition K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (galois_character_on_ideal K L ψ I = 1 ↔ ideal_congruent K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := is_cyclic_of_injective_character ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm h_le_1495
  have hidx : ideal_index_2 K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm h_le_1495)
  have h_loc_23217 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K L p → m ≤ p :=
    fun p hp hr => h_le_1495.trans ((hsupp p hp).2 hr)
  have hsurj := closure_frobenius_primes h₁ hc m hm
  refine faithful_character_of_full_ideal_index ψ hψ hm h_loc_23217 hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have h_ne_zero_940 : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, h_arg_249, -, u, hu, hfq⟩ := exists_maximal_ideal_of_abelian_galois hab g hm
  have hgen : orderOf (frobenius_scaling_of_pow_mem_subring K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, h_ne_zero_940]
  have eva_108 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, frobenius_scaling_of_pow_mem_subring K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (frobenius_scaling_of_pow_mem_subring K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (frobenius_scaling_of_pow_mem_subring K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have exists_square_parameter_configuration : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, ideal_congruent K L m I (q₀ ^ k) ∧
        galois_character_on_ideal K L ψ I = ((ψ (frobenius_scaling_of_pow_mem_subring K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact valuation_matches_extension.ideal_congruent_refl _
      · rw [galois_character_top, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨projection_intertwines_matrix, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := ih ha0 ham
      have h_loc_6878 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (frobenius_scaling_of_pow_mem_subring K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact valuation_matches_extension.ideal_congruent_mul (ideal_character_of_dirichlet_conditions hH h₁ h₂ ψ hψ m hm h_loc_23217 hidx
          h_loc_6878 hq₀ projection_intertwines_matrix h_arg_249 hgen b hb.symm) val_151
      · rw [galois_character_on_ideal_mul ψ hp0 ha0, ideal_character_eq_frobenius ψ h_loc_6878 hp0, valuation_condition_of_analytic_hypotheses, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_square_parameter_configuration I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (frobenius_scaling_of_pow_mem_subring K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← valuation_condition_of_analytic_hypotheses, h1, Units.val_one]
  have hpos : 0 < ideal_index_2 K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact valuation_matches_extension.ideal_congruent_trans val_151 (ideal_power_of_index_dvd hpos ⟨eva_108 q₀ hq₀, h_arg_249⟩ (hidx ▸ hdvd))

end

end two_operator_vanishing_principle

end Deduction_1
