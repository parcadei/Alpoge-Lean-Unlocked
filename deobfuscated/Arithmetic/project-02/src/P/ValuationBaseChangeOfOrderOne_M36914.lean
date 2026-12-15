import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace number_field_condition_of_ideal_valuation

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ProjectiveImageCriterion L K} {b : Fin (X.M + 1)}

theorem valuation_base_change_of_order_one {O : ValuationSubring K} {q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)}
    (hO : (O : Set K) = X.localRing_1 b q) (y : K) : y ∈ O ↔ y ∈ X.localRing_1 b q := by
  rw [← SetLike.mem_coe, hO]

theorem valuation_lt_one_of_mem_prime {O : ValuationSubring K} {q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)}
    (hO : (O : Set K) = X.localRing_1 b q) {s : X.exists_chart_for_parameter_fiber b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((valuation_base_change_of_order_one hO _).2 (mem_local_ring_of_mem_ring q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, global_bound_of_local_estimates⟩ := (valuation_base_change_of_order_one hO _).1 hinv
  have polynomial_criterion_of_level_bounds : t = ⟨_, global_bound_of_local_estimates⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (polynomial_criterion_of_level_bounds ▸ q.asIdeal.mul_mem_left _ hs)

theorem exists_unit_factorization_at_simple_root {O : ValuationSubring K} {π : K} (hπ : uniformizer_condition O π) {g : K} (hg : g ≠ 0)
    (h_mem_2452 : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have h_loc_6046 : O.valuation π < 1 := hπ.1.valuation_comparison_of_uniformizer
  have uniformizer_ne_zero_1 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 h_mem_2452
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' h_loc_6046 (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ uniformizer_ne_zero_1), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem prime_height_eq_one_of_local_ring {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)}
    (hπ : uniformizer_condition O π) (hO : (O : Set K) = X.localRing_1 b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := exists_factor_of_residue_zero X b y
    refine (valuation_base_change_of_order_one hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.exists_chart_for_parameter_fiber b
      rwa [mul_div_cancel₀ _ hs0]
  have hei_109 : ∀ p : Ideal (X.exists_chart_for_parameter_fiber b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, commuting_matrix_polynomial_relation⟩ := SetLike.exists_of_lt hpq
    have h_ne_zero_260 : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => commuting_matrix_polynomial_relation ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have h_loc_17690 : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (valuation_lt_one_of_mem_prime hO hsq hs0)
    obtain ⟨n, hn⟩ := exists_unit_factorization_at_simple_root hπ h_ne_zero_260 ((valuation_base_change_of_order_one hO _).2 (mem_local_ring_of_mem_ring q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 h_ne_zero_260))]
      exact pow_le_pow_left' h_loc_17690 n
    obtain ⟨t, ht, global_bound_of_local_estimates⟩ := (valuation_base_change_of_order_one hO _).1 hmem
    have polynomial_criterion_of_level_bounds : t * s ^ n = ⟨_, global_bound_of_local_estimates⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have combine_arithmetic_bounds : t * s ^ n ∈ p := polynomial_criterion_of_level_bounds ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem combine_arithmetic_bounds with h | h
    · exact ht (hpq.le h)
    · exact commuting_matrix_polynomial_relation (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [hei_109 p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end number_field_condition_of_ideal_valuation

theorem number_field_condition_of_ideal_valuation : number_field_extension_condition_43 := by
  intro hSC h_loc_20087 hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', height_ratio_le, h_loc_12522⟩ := h_loc_20087 L K n (X.exists_chart_for_parameter_fiber b) (hSC L K X n hn hX b) hn q
    (number_field_condition_of_ideal_valuation.prime_height_eq_one_of_local_ring hπ hO htop)
  have h_loc_5482 : O' = O := SetLike.coe_injective (h_loc_12522.trans hO.symm)
  exact h_loc_5482 ▸ height_ratio_le

end w_arith.ValuedFieldExtensions_1
