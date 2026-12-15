import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_restricted_valuation

theorem exists_subobject_reindexing {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q] :
    ∃ γ, ∀ x : K, x ∈ Q → x ≠ 0 → ∃ n : ℕ, Q.valuation x = γ ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q
  refine ⟨Q.valuation (ϖ : K), fun x hx hx0 => ?_⟩
  have eva_108 : (⟨x, hx⟩ : Q) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible eva_108 hϖ
  refine ⟨n, ?_⟩
  have hx' : x = ((u : Q) : K) * (ϖ : K) ^ n := by
    have := congrArg Subtype.val hu
    simpa using this
  rw [hx', map_mul, map_pow, Q.valuation_unit, one_mul]

theorem exists_valuation_pow_eq_inv {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q]
    (τ z : K) (hτ : τ ∈ Q) (h_le_4907 : τ ≠ 0) (hz : z ∉ Q) :
    ∃ p t : ℕ, 0 < p ∧ Q.valuation z ^ t = (Q.valuation τ ^ p)⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_subobject_reindexing Q
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    exact hz Q.zero_mem
  have hzi : z⁻¹ ∈ Q := (Q.mem_or_inv_mem z).resolve_left hz
  obtain ⟨a, ha⟩ := hγ z⁻¹ hzi (inv_ne_zero h_loc_8439)
  obtain ⟨b, hb⟩ := hγ τ hτ h_le_4907
  rw [map_inv₀] at ha
  have hva : Q.valuation z = (γ ^ a)⁻¹ := by rw [← ha, inv_inv]
  refine ⟨a, b, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      apply hz
      rw [← Q.valuation_le_one_iff, hva, h, pow_zero, inv_one]
    · exact h
  · rw [hva, hb, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end field_condition_of_restricted_valuation

theorem field_condition_of_restricted_valuation : field_extension_property_2 := by
  intro hE h_loc_3615 h_arg_685 hPl h_ne_79 h_mem_2016 k K _ _ _ _ h_loc_12620 h_mem_1663 τ S hD hS
  have h_loc_130 := hPl k K h_loc_12620
  have h_loc_17731 := h_ne_79 k K h_loc_12620 h_mem_1663
  have h_loc_23293 : ∀ Q ∈ S, Q.valuation (τ Q) < 1 := fun Q hQ => ((hD.2 Q (hD.1 Q hQ)).2.2).2 hQ
  have height_cons_one_le_sum : ∀ Q : ValuationSubring K, Over k Q → Q.valuation (τ Q) ≠ 0 :=
    fun Q hQ => (Valuation.ne_zero_iff _).2 (hD.2 Q hQ).1
  have hgt : ∀ Q ∈ S, ∀ e : ℕ, 0 < e → 1 < (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ e he
    have h0 : Q.valuation (τ Q) ^ e ≠ 0 := pow_ne_zero _ (height_cons_one_le_sum Q (hD.1 Q hQ))
    rw [one_lt_inv₀ (zero_lt_iff.2 h0)]
    exact pow_lt_one₀ zero_le (h_loc_23293 Q hQ) he.ne'
  have h_loc_21428 : ∀ Q ∈ S, Q ≠ ⊤ := by
    rintro Q hQ rfl
    have h1 : (⊤ : ValuationSubring K).valuation (τ ⊤ ^ 1)⁻¹ ≤ 1 :=
      ((⊤ : ValuationSubring K).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
    rw [map_inv₀] at h1
    exact absurd h1 (not_le.2 (hgt ⊤ hQ 1 Nat.one_pos |>.trans_eq (by rw [map_pow])))
  have key : ∀ Q, ∃ (z : K) (p t : ℕ), Q ∈ S → 0 < p ∧ z ∉ Q ∧
      (∀ Q', Over k Q' → Q' ≠ Q → z ∈ Q') ∧
      Q.valuation z ^ t = (Q.valuation (τ Q) ^ p)⁻¹ := by
    intro Q
    by_cases hQ : Q ∈ S
    · have h_loc_13286 := hD.1 Q hQ
      obtain ⟨h_le_4907, h_mem_2499, -⟩ := hD.2 Q h_loc_13286
      have := ((h_loc_130.2.2.2 Q h_loc_13286).1 (h_loc_21428 Q hQ)).1
      obtain ⟨z, hz, hz'⟩ := h_loc_17731 Q h_loc_13286 (h_loc_21428 Q hQ)
      obtain ⟨p, t, hp, h⟩ := field_condition_of_restricted_valuation.exists_valuation_pow_eq_inv Q (τ Q) z h_mem_2499 h_le_4907 hz
      exact ⟨z, p, t, fun _ => ⟨hp, hz, fun Q' hO eva_108 => hz' Q' eva_108 hO, h⟩⟩
    · exact ⟨0, 0, 0, fun h => (hQ h).elim⟩
  choose z p t h_loc_12351 using key
  classical
  set e := ∏ Q ∈ S, p Q with he
  have h_lt_18 : 0 < e := Finset.prod_pos fun Q hQ => (h_loc_12351 Q hQ).1
  set n : ValuationSubring K → ℕ := fun Q => e / p Q * t Q with hn
  set y := ∑ Q ∈ S, z Q ^ n Q with hy
  have hyS : ∀ Q ∈ S, Q.valuation y = (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ
    obtain ⟨-, -, -, wed_100⟩ := h_loc_12351 Q hQ
    have hme_111 : Q.valuation (z Q ^ n Q) = (Q.valuation (τ Q) ^ e)⁻¹ := by
      rw [map_pow]
      show Q.valuation (z Q) ^ (e / p Q * t Q) = _
      rw [mul_comm, pow_mul, wed_100, inv_pow, ← pow_mul,
        Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p hQ)]
    have h_mem_588 : Q.valuation (∑ Q' ∈ S.erase Q, z Q' ^ n Q') ≤ 1 := by
      rw [Q.valuation_le_one_iff]
      exact sum_mem fun Q' hQ' => pow_mem ((h_loc_12351 Q' (Finset.mem_of_mem_erase hQ')).2.2.1 Q
        (hD.1 Q hQ) (Finset.ne_of_mem_erase hQ').symm) _
    rw [hy, ← Finset.add_sum_erase S _ hQ,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_mem_588 (hme_111 ▸ hgt Q hQ e h_lt_18)), hme_111]
  have h_mem_1530 : ∀ W : ValuationSubring K, Over k W → W ∉ S → y ∈ W := fun W hW h_loc_8291 =>
    sum_mem fun Q hQ => pow_mem ((h_loc_12351 Q hQ).2.2.1 W hW fun h => h_loc_8291 (h ▸ hQ)) _
  obtain ⟨Q₀, h_monic_37⟩ := hS
  have hyT : Transcendental k y := by
    intro halg
    have hy0 : y ∈ Q₀ := (h_loc_130.2.1 y).2 halg Q₀ (hD.1 Q₀ h_monic_37)
    rw [← Q₀.valuation_le_one_iff, hyS Q₀ h_monic_37] at hy0
    exact absurd hy0 (not_le.2 (hgt Q₀ h_monic_37 e h_lt_18))
  have h_loc_3352 := (h_arg_685 k K h_loc_12620 y hyT).2.2.2.1
  have h_loc_23341 : ∀ m, bounded_degree_values k y m = exists_tangent_submodule k τ (e * m) := by
    intro m
    have hiff : ∀ f, f ∈ bounded_degree_values k y m ↔ ∀ Q, Over k Q → τ Q ^ (e * m) * f ∈ Q := by
      intro f
      rw [h_loc_3352]
      refine forall_congr' fun W => imp_congr_right fun hW => ?_
      rw [← W.valuation_le_one_iff, map_mul, map_pow]
      by_cases h_loc_8291 : W ∈ S
      · rw [hyS W h_loc_8291, max_eq_right (hgt W h_loc_8291 e h_lt_18).le, inv_pow, ← pow_mul]
        have hpos : 0 < W.valuation (τ W) ^ (e * m) := zero_lt_iff.2 (pow_ne_zero _ (height_cons_one_le_sum W hW))
        rw [show (W.valuation (τ W) ^ (e * m))⁻¹ = (W.valuation (τ W) ^ (e * m))⁻¹ * 1 from
          (mul_one _).symm, le_inv_mul_iff₀ hpos]
      · have hle : W.valuation y ≤ 1 := (W.valuation_le_one_iff _).2 (h_mem_1530 W hW h_loc_8291)
        have hτ1 : W.valuation (τ W) = 1 := by
          obtain ⟨-, tau_le, h_arg_14690⟩ := hD.2 W hW
          exact le_antisymm ((W.valuation_le_one_iff _).2 tau_le)
            (not_lt.1 fun h => h_loc_8291 (h_arg_14690.1 h))
        rw [max_eq_left hle, hτ1, one_pow, one_pow, one_mul]
    apply le_antisymm
    · intro f hf
      exact Submodule.subset_span ((hiff f).1 hf)
    · rw [exists_tangent_submodule, Submodule.span_le]
      intro f hf
      exact (hiff f).2 hf
  obtain ⟨c₁, hc₁⟩ := h_mem_2016 k K h_loc_12620
  have hfin := (h_loc_3615 k K h_loc_12620).1 y hyT
  obtain ⟨c₂, hc₂⟩ := hE.slope k K y hyT hfin
  refine ⟨e, y, h_lt_18, hyT, ?_, h_loc_23341⟩
  by_contra hlt
  rw [not_le] at hlt
  set N := Module.finrank (IntermediateField.adjoin k {y}) K
  set D := ∑ Q ∈ S, finrank_quotient_eq_index k Q (τ Q)
  set m := c₁ + c₂.toNat + 1 with hm
  have hA := (abs_le.1 (hc₂ m)).1
  have hB := (hc₁ τ S (e * m) hD).2
  rw [← h_loc_23341 m] at hB
  have hC : (e * D + 1 : ℤ) ≤ N := by exact_mod_cast hlt
  have hB' : (Module.finrank k (bounded_degree_values k y m) : ℤ) ≤ c₁ + (e * m : ℕ) * D := by
    exact_mod_cast hB
  have hc : c₂ ≤ (c₂.toNat : ℤ) := Int.self_le_toNat c₂
  have hm' : (m : ℤ) = c₁ + c₂.toNat + 1 := by rw [hm]; push_cast; ring
  have hmN : (m : ℤ) * (e * D + 1) ≤ m * N := mul_le_mul_of_nonneg_left hC (by positivity)
  push_cast at hB' hA
  nlinarith

end w_arith.SmoothCurve_1
