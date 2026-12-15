import P.PolynomialOrderEvenNonpositive_M00027

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.ValuationCompatibility

theorem exists_separable_polynomial_relation {L K k : Type} [Field L] [Field K] [Field k] [Algebra L K] (O : ValuationSubring L)
    (V : ValuationSubring K) (red : V →+* k⸨X⸩) (ρ : O →+* k)
    (h_loc_6837 : ∀ h : V, red h = 0 ↔ V.valuation (h : K) < 1)
    (hO : ∀ c : L, algebraMap L K c ∈ V ↔ c ∈ O)
    (hρ : ∀ c : O, ∃ h : V, (h : K) = algebraMap L K c ∧ red h = HahnSeries.C (ρ c))
    (z₀ : V) (hz : (red z₀).order < 0) :
    ∀ q ∈ IntermediateField.adjoin L {(z₀ : K)}, ∀ hq : q ∈ V, ∃ P Q : Polynomial k, Q ≠ 0 ∧
      red ⟨q, hq⟩ * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
  classical
  intro q h_arg_10099 hq
  let ψ : O →+* V := ((algebraMap L K).comp O.subtype).codRestrict V (fun c => (hO c).mpr c.2)
  have h_loc_7485 : red.comp ψ = (HahnSeries.C : k →+* k⸨X⸩).comp ρ := by
    ext c
    obtain ⟨h, h1, h2⟩ := hρ c
    have e : ψ c = h := Subtype.ext h1.symm
    simp only [RingHom.comp_apply, e, h2]
  have h_loc_6063 : (algebraMap k k⸨X⸩) = HahnSeries.C := RingHom.ext (LaurentSeries.algebraMap_apply k)
  have hcoe : ∀ P0 : Polynomial O,
      ((P0.eval₂ ψ z₀ : V) : K) = Polynomial.aeval (z₀ : K) (P0.map O.subtype) := by
    intro P0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact Polynomial.hom_eval₂ P0 ψ V.subtype z₀
  have h_loc_10644 : ∀ P0 : Polynomial O, red (P0.eval₂ ψ z₀) = Polynomial.aeval (red z₀) (P0.map ρ) := by
    intro P0
    rw [Polynomial.hom_eval₂, h_loc_7485, Polynomial.aeval_def, Polynomial.eval₂_map, h_loc_6063]
  have hunit : ∀ P0 : Polynomial O, P0.map ρ ≠ 0 → V.valuation ((P0.eval₂ ψ z₀ : V) : K) = 1 := by
    intro P0 hP0
    have h1 := (ThetaSeriesRelations.polynomial_order_even_nonpositive (red z₀) hz (P0.map ρ) hP0).1
    rw [← h_loc_10644] at h1
    exact le_antisymm (V.valuation_le_one _) (not_lt.mp ((h_loc_6837 _).not.mp h1))
  have hnorm : ∀ P : Polynomial L, P ≠ 0 → ∃ a : L, a ≠ 0 ∧ ∃ P0 : Polynomial O,
      P0.map O.subtype = Polynomial.C a⁻¹ * P ∧ P0.map ρ ≠ 0 := by
    intro P hP
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image P.support (fun i => O.valuation (P.coeff i))
      (Polynomial.support_nonempty.mpr hP)
    have ha : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hle : ∀ n, O.valuation (P.coeff n) ≤ O.valuation (P.coeff i) := by
      intro n
      by_cases hn : P.coeff n = 0
      · rw [hn, map_zero]; exact zero_le
      · exact hmax n (Polynomial.mem_support_iff.mpr hn)
    have hmem : ∀ n, (Polynomial.C (P.coeff i)⁻¹ * P).coeff n ∈ O := by
      intro n
      rw [Polynomial.coeff_C_mul]
      apply O.mem_of_valuation_le_one
      rw [map_mul, map_inv₀]
      have wed_100 : O.valuation (P.coeff i) ≠ 0 := by simpa using ha
      calc (O.valuation (P.coeff i))⁻¹ * O.valuation (P.coeff n)
          ≤ (O.valuation (P.coeff i))⁻¹ * O.valuation (P.coeff i) := by gcongr; exact hle n
        _ = 1 := inv_mul_cancel₀ wed_100
    have hp : (↑(Polynomial.C (P.coeff i)⁻¹ * P).coeffs : Set L) ⊆ O.toSubring := by
      intro c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact hmem n
    refine ⟨P.coeff i, ha, (Polynomial.C (P.coeff i)⁻¹ * P).toSubring O.toSubring hp,
      Polynomial.map_toSubring _ _ hp, fun h0 => ?_⟩
    have hc := congrArg (fun p => Polynomial.coeff p i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    have h1 : ((Polynomial.C (P.coeff i)⁻¹ * P).toSubring O.toSubring hp).coeff i = 1 := by
      apply Subtype.ext
      rw [Polynomial.coeff_toSubring, Polynomial.coeff_C_mul, inv_mul_cancel₀ ha]
      rfl
    rw [h1, map_one] at hc
    exact one_ne_zero hc
  by_cases tan_101 : q = 0
  · subst tan_101
    refine ⟨0, 1, one_ne_zero, ?_⟩
    have : (⟨0, hq⟩ : V) = 0 := rfl
    rw [this, map_zero, zero_mul, map_zero]
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff (F := L) q).mp h_arg_10099
  have hPz : Polynomial.aeval (z₀ : K) P ≠ 0 := fun h => tan_101 (by rw [hPQ, h, zero_div])
  have hQz : Polynomial.aeval (z₀ : K) Q ≠ 0 := fun h => tan_101 (by rw [hPQ, h, div_zero])
  have hP : P ≠ 0 := fun h => hPz (by rw [h, map_zero])
  have hQ : Q ≠ 0 := fun h => hQz (by rw [h, map_zero])
  obtain ⟨a, ha, P0, hP0, h_arg_6360⟩ := hnorm P hP
  obtain ⟨b, hb, entry_condition, h_ne_zero_368, h_arg_9700⟩ := hnorm Q hQ
  have hPe : Polynomial.aeval (z₀ : K) P = algebraMap L K a * ((P0.eval₂ ψ z₀ : V) : K) := by
    rw [hcoe, hP0, map_mul, Polynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hQe : Polynomial.aeval (z₀ : K) Q = algebraMap L K b * ((entry_condition.eval₂ ψ z₀ : V) : K) := by
    rw [hcoe, h_ne_zero_368, map_mul, Polynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  have hP1 := hunit P0 h_arg_6360
  have h_loc_3705 := hunit entry_condition h_arg_9700
  have h_loc_25138 : ((P0.eval₂ ψ z₀ : V) : K) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have h_loc_6815 : ((entry_condition.eval₂ ψ z₀ : V) : K) ≠ 0 := fun h => by rw [h, map_zero] at h_loc_3705; exact zero_ne_one h_loc_3705
  have h_le_7069 : algebraMap L K b ≠ 0 := (map_ne_zero _).mpr hb
  have hqc : q * ((entry_condition.eval₂ ψ z₀ : V) : K) = algebraMap L K (a / b) * ((P0.eval₂ ψ z₀ : V) : K) := by
    rw [hPQ, hPe, hQe, map_div₀]
    field_simp
  have h_mem_256 : algebraMap L K (a / b) ∈ V := by
    apply V.mem_of_valuation_le_one
    have h := congrArg V.valuation hqc
    rw [map_mul, map_mul, hP1, h_loc_3705, mul_one, mul_one] at h
    rw [← h]
    exact V.valuation_le_one ⟨q, hq⟩
  have h_mem_1318 : a / b ∈ O := (hO _).mp h_mem_256
  have local_valuation_transfer_of_variable_family : (⟨q, hq⟩ : V) * entry_condition.eval₂ ψ z₀ = ψ ⟨a / b, h_mem_1318⟩ * P0.eval₂ ψ z₀ := Subtype.ext hqc
  refine ⟨Polynomial.C (ρ ⟨a / b, h_mem_1318⟩) * P0.map ρ, entry_condition.map ρ, h_arg_9700, ?_⟩
  have h := congrArg red local_valuation_transfer_of_variable_family
  rw [map_mul, map_mul, h_loc_10644, h_loc_10644] at h
  rw [h, map_mul, Polynomial.aeval_C]
  congr 1
  rw [← RingHom.comp_apply red ψ, h_loc_7485, RingHom.comp_apply, h_loc_6063]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.ValuationCompatibility
