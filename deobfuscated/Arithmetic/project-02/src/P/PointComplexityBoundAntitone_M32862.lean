module
public import P.IntegralDifferentialBasis_M66931
public import P.EffectiveFormBoundMono_M83746
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition Real

namespace integral_submodule_lift_1

theorem lifted_field_basis_mono_1 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : IntegralDifferentialBasis g P T u) : IntegralDifferentialBasis g' P T u :=
  ⟨fun l => alg_111 h (hu.1 l), hu.2⟩

theorem valuation_rank_bound_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : bounded_parameter_specialization g P T e t b) : bounded_parameter_specialization g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hr
  exact ⟨pair_bound_mono h h1, h2, h3.trans h, h4.trans h, fun j => alg_111 h (h5 j),
    alg_111 h abv_100, h7, h_loc_9582⟩

theorem point_complexity_bound_antitone {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : FieldValuedPoint K F} (h : e ≤ e')
    (hz : point_complexity_bound e' y z) : point_complexity_bound e y z :=
  fun f hf => hz f (alg_111 h hf)

theorem factorial_bound_one_of_le (hP : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (counting_profile_condition_factorial b) = 1) : w.bound (counting_profile_condition_factorial a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : counting_profile_condition_factorial b = counting_profile_condition_factorial a * ⟨c, hcpos⟩ := PNat.eq (by simp only [counting_profile_condition_factorial, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (counting_profile_condition_factorial a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end integral_submodule_lift_1

open integral_submodule_lift_1 in
theorem integral_submodule_lift : integral_submodule_lift_1 := by
  intro hP G G' blo_104 hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := blo_104.1
  have h_loc_18270 : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.iterate_le_jump_2 (hj.trans (hG.le_iterate_of_growth 99 g))).trans (by simpa using blo_104.2 g)
  have key : ∀ j ≤ L, ∃ u', IntegralDifferentialBasis (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.der_117 u')) ^ e ∨
        exp (j * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u)) ≤ w (z.val (P.der_117 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, wed_100, hv1, exists_linear_derivation_matrix⟩ := ih (by omega)
      have h_le_8357 : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.iterate_le_size_add_mul (by omega) le_rfl
      rcases exists_linear_derivation_matrix with hstop | h_le_7551
      · exact ⟨v, lifted_field_basis_mono_1 hmono wed_100, hv1, Or.inl hstop⟩
      · have h_le_4151 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := h_le_4151 ▸ h_loc_18270 (j + 1) h_le_8357
        have h_ne_zero_181 : g ≤ G^[j] g := hG.le_iterate_of_growth j g
        obtain ⟨v', hv', h_arg_13070, derivation_on_vacuum_solutions⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (valuation_rank_bound_mono h_ne_zero_181 hreg) wed_100 F z w (point_complexity_bound_antitone hle hz)
          (factorial_bound_one_of_le hP _ hle hw) ht hv1
        refine ⟨v', h_le_4151 ▸ hv', h_arg_13070, ?_⟩
        rcases derivation_on_vacuum_solutions with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u))
              = exp (((1 : ℕ) : ℝ) * Place_1.log_residue_norm (.inr w)) *
                  (exp ((j : ℝ) * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 v)) :=
                mul_le_mul_of_nonneg_left h_le_7551 (exp_pos _).le
            _ ≤ w (z.val (P.der_117 v')) := h
  obtain ⟨u', hu', h_loc_6528, exists_linear_derivation_matrix⟩ := key L le_rfl
  exact ⟨u', lifted_field_basis_mono_1 (h_loc_18270 L hL) hu', h_loc_6528, exists_linear_derivation_matrix⟩

end w_arith.polynomial_submodule_integrality_condition
