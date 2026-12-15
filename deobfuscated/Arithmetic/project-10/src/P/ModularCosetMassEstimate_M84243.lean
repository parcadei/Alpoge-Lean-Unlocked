module
public import P.MulMemGammaZeroOfRowCongruence_M80391
public import P.CountPrimitiveResidueClasses_M83299
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem modular_coset_mass_estimate {M : ℕ} (hM : 1 ≤ M) (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Gamma0 M, f ∣[(2 : ℤ)] γ = f) (S : Set SL(2, ℤ))
    (hS : ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d)
    (σ : SL(2, ℤ) ⧸ Gamma0 M) (τ : ℍ)
    (hτ : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧
      v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M] ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im) :
    (M.totient * (2 * M) : ℝ≥0∞) * ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2 ≤
      ∑' p : ℕ × S, {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ := by
  classical
  set x := ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2
  have hcd : IsCoprime (((σ.out)⁻¹ : SL(2, ℤ)) 1 0) (((σ.out)⁻¹ : SL(2, ℤ)) 1 1) :=
    Matrix.SpecialLinearGroup.isCoprime_row _ 1
  obtain ⟨T, hTcard, hT⟩ := count_primitive_residue_classes (n := 2 * M) hM hcd
    (fun v => v ≠ 0 ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im)
    (fun c d => by
      obtain ⟨s, hs, intermediate_field_valuation_condition_holds_3⟩ := hτ c d
      exact ⟨s, hs, fun v wed_100 => by
        obtain ⟨h0, h1, h2, h3⟩ := intermediate_field_valuation_condition_holds_3 v wed_100
        exact ⟨⟨h0, h3⟩, h1, h2⟩⟩)
  choose h_arg_10919 h_arg_8590 h_ne_zero_669 h_loc_14981 using hS
  have h_lt_593 : ∀ v ∈ T, 0 < Int.gcd v.1 v.2 := by
    intro v wed_100
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact (hT v wed_100).1.1 (Prod.ext h.1 h.2)
  have hcop : ∀ v ∈ T, IsCoprime (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2) := fun v wed_100 =>
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (h_lt_593 v wed_100))
  let F : ℕ × S → ℝ≥0∞ := fun p => {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ
  let ι : T → ℕ × S := fun v =>
    (Int.gcd v.1.1 v.1.2 - 1, ⟨h_arg_10919 _ _ (hcop v.1 v.2), h_arg_8590 _ _ _⟩)
  have hmul : ∀ v ∈ T, ((Int.gcd v.1 v.2 : ℤ) * (v.1 / Int.gcd v.1 v.2) = v.1) ∧
      ((Int.gcd v.1 v.2 : ℤ) * (v.2 / Int.gcd v.1 v.2) = v.2) := fun v _ =>
    ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)⟩
  have hι : Function.Injective ι := by
    rintro ⟨v, wed_100⟩ ⟨w, hw⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hg, hγ⟩ := h
    have hg' : Int.gcd v.1 v.2 = Int.gcd w.1 w.2 := by
      have := h_lt_593 v wed_100; have := h_lt_593 w hw; omega
    have e0 := h_ne_zero_669 _ _ (hcop v wed_100); have e1 := h_loc_14981 _ _ (hcop v wed_100)
    rw [hγ] at e0 e1
    rw [h_ne_zero_669, hg'] at e0; rw [h_loc_14981, hg'] at e1
    ext
    · rw [← (hmul v wed_100).1, ← (hmul w hw).1, hg', e0]
    · rw [← (hmul v wed_100).2, ← (hmul w hw).2, hg', e1]
  have h_loc_5629 : ∀ v : T, F (ι v) = x := by
    rintro ⟨v, wed_100⟩
    set γ := h_arg_10919 _ _ (hcop v wed_100) with h_arg_3359
    have h_loc_1177 : ((ι ⟨v, wed_100⟩).2 : SL(2, ℤ)) = γ := rfl
    have h_loc_16896 : (ι ⟨v, wed_100⟩).1 = Int.gcd v.1 v.2 - 1 := rfl
    obtain ⟨⟨height_cons_one_le_sum, h_ne_zero_82⟩, u, hu, hu0, hu1⟩ := hT v wed_100
    have hmem : γ * σ.out ∈ Gamma0 M := by
      refine mul_mem_gamma_zero_of_row_congruence (g := Int.gcd v.1 v.2) hu ?_ ?_
      · rw [h_arg_3359, h_ne_zero_669, (hmul v wed_100).1]; exact hu0
      · rw [h_arg_3359, h_loc_14981, (hmul v wed_100).2]; exact hu1
    have h_loc_10705 : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ :=
      (QuotientGroup.eq.2 (by rw [inv_inv]; exact hmem)).trans (QuotientGroup.out_eq' σ)
    have h_loc_6759 : f ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] (σ.out)⁻¹ := by
      conv_lhs => rw [show γ = γ * σ.out * (σ.out)⁻¹ by group]
      rw [SlashAction.slash_mul, hf _ hmem]
    have h_le_472 : ((Int.gcd v.1 v.2 : ℕ) : ℝ) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ (γ • τ).im := by
      have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
      have e1 : (v.1 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.1 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v wed_100).1.symm
      have e2 : (v.2 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.2 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v wed_100).2.symm
      have h_loc_15804 : (v.1 : ℂ) * τ + v.2 = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * UpperHalfPlane.denom γ τ := by
        rw [ModularGroup.denom_apply, h_arg_3359, h_ne_zero_669, h_loc_14981, e1, e2]
        ring
      rw [h_loc_15804, norm_mul, mul_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq] at h_ne_zero_82
      rw [ModularGroup.im_smul_eq_div_normSq,
        div_le_div_iff₀ (by have := h_lt_593 v wed_100; positivity) (Complex.normSq_pos.2 hd)]
      linarith
    simp only [F]
    rw [h_loc_1177, h_loc_16896, Set.indicator_of_mem, h_loc_6759]
    refine ⟨h_loc_10705, ?_⟩
    have h1 : ((Int.gcd v.1 v.2 - 1 : ℕ) : ℝ) + 1 = ((Int.gcd v.1 v.2 : ℕ) : ℝ) := by
      have := h_lt_593 v wed_100
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [h1]; exact h_le_472
  calc (M.totient * (2 * M) : ℝ≥0∞) * x ≤ (T.card : ℝ≥0∞) * x := by
        gcongr; exact_mod_cast hTcard
    _ = ∑' v : T, F (ι v) := by
        rw [tsum_fintype, Finset.sum_congr rfl fun v _ => h_loc_5629 v]; simp
    _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hι F

end Corollaries_1
