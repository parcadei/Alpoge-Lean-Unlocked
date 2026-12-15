module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma min_disc_ord_eq_zero_of_unit {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : IntegralAt_1 v W) (h : v.valuation F W.Δ = 1) : minDiscOrd_1 v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [DivAt_1, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma not_div_at_iff_lt_log_valuation {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ DivAt_1 v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [DivAt_1, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma exists_model_disc_bound {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : IntegralAt_1 v W) :
    {n : ℕ | ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [not_div_at_iff_lt_log_valuation hΔ]
  omega

theorem minimal_discriminant_bound : weierstrass_galois_condition := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [condExp_1, min_disc_ord_eq_zero_of_unit hint h]
  by_cases hm : minDiscOrd_1 v W = 0
  · simp [condExp_1, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, h_loc_21985⟩ : minDiscOrd_1 v W ∈
      {n : ℕ | ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1)} :=
    Nat.sInf_mem (exists_model_disc_bound hΔ hint)
  have hc₄ : ¬ DivAt_1 v (C • W).c₄ 1 := by
    intro height_ratio_le
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have h_loc_17584 : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [DivAt_1, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at height_ratio_le
    rw [variableChange_Δ, not_div_at_iff_lt_log_valuation (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) h_loc_17584, WithZero.log_pow] at h_loc_21985
    have hle : minDiscOrd_1 v W ≤ minDiscOrd_1 v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [not_div_at_iff_lt_log_valuation hΔ]
        simp only [nsmul_eq_mul] at height_ratio_le h_loc_21985
        omega⟩
    omega
  have hex : ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) ∧ ¬ DivAt_1 v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, h_loc_21985, hc₄⟩
  simp [condExp_1, hm, hex]

end Corollaries_1.WeierstrassArithmetic_3
