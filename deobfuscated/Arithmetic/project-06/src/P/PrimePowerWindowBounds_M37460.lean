module
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.ValuationIntegralityCriterion

namespace degree_coefficient_bounds

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 h.1) 98 b)

private theorem projective_point_field_condition_mono_1 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : projective_point_field_condition β m H) (hmn : m ≤ n) : projective_point_field_condition β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end degree_coefficient_bounds

open degree_coefficient_bounds in
theorem arithmetic_polynomial_condition_holds_11 : degree_coeff_bounds_of_lift_local_solution := by
  intro h_loc_7245 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 dif_105 wed_100 h_lt_581
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.derivation_scalar_integrality (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    h_loc_7245 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, dif_105, wed_100, h_lt_581⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, projective_point_field_condition_mono_1 hs (le_lift_of_le_iterate hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, faltings_coset_bound]
    gcongr
    · exact one_add_log_abs_discr_nonneg F
    · exact_mod_cast le_lift_of_le_iterate hL _

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
