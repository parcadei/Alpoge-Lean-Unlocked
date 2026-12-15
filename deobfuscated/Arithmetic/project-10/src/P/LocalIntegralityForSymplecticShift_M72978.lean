module
public import P.GeneralPosition_M20894
public import P.ValuationNatEqPowPadicVal_M20082

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.Loc

theorem w_arith.exists_symplectic_action_with_shift.Loc.local_integrality_for_symplectic_shift : w_arith.exists_symplectic_action_with_shift.Loc.domain_vector_of_integral_multiple := by
  unfold w_arith.exists_symplectic_action_with_shift.Loc.domain_vector_of_integral_multiple w_arith.exists_symplectic_action_with_shift.Loc.domain_vector_condition
  intro L _ _ w q V x hw hV hint
  have h1 : w.valuation L ((V : L) * x) ≤ 1 := by
    have e : (V : L) * x = algebraMap (𝓞 L) L (⟨(V : L) * x, hint⟩ : 𝓞 L) := rfl
    rw [e]
    exact w.valuation_le_one _
  rw [map_mul, valuation_nat_eq_pow_padic_val hw hV.ne'] at h1
  have ha : w.valuation L (q : L) ^ padicValNat q V ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero))
  calc w.valuation L x
      = (w.valuation L (q : L) ^ padicValNat q V)⁻¹ *
          (w.valuation L (q : L) ^ padicValNat q V * w.valuation L x) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ ≤ (w.valuation L (q : L) ^ padicValNat q V)⁻¹ * 1 := by gcongr
    _ = w.valuation L ((q : L) ^ (-(padicValNat q V : ℤ))) := by
        rw [mul_one, map_zpow₀, zpow_neg, zpow_natCast]
