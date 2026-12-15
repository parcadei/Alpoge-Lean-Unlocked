module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1
open com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_frobenius_pow_smul (E : BlowupSequenceOpenCover L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.DifferentialGeneratingSystem ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, E.frob, ← pow_mul, ← pow_succ']

theorem frobenius_pow_eq_of_dvd_sub (E : BlowupSequenceOpenCover L) {f : ℕ} (hf : E.DifferentialGeneratingSystem ^ f = 1) (hf1 : 1 ≤ f) (a : 𝓞 L)
    {e₁ e₂ : ℕ} (h : (f : ℤ) ∣ (e₂ : ℤ) - e₁) :
    E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₁) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₂) := by
  have key : ∀ n e : ℕ, E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ (e + f * n)) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e) := by
    intro n e
    have h1 : (E.p.1.P : ℕ) ^ (e + f * n) = (E.p.1.P : ℕ) ^ (f * n) * (E.p.1.P : ℕ) ^ e := by
      rw [pow_add, mul_comm]
    rw [h1, pow_mul (E.p.1.ι a), ← residue_frobenius_pow_smul, pow_mul E.DifferentialGeneratingSystem, hf, one_pow, one_smul]
  obtain ⟨t, ht⟩ := h
  have h_loc_15643 : (0 : ℤ) < f := by exact_mod_cast hf1
  rcases le_total e₁ e₂ with hle | hle
  · have height_comparison_of_auxiliary_hypotheses : 0 ≤ t := by nlinarith
    have he : e₂ = e₁ + f *     t.toNat := by
      zify; rw [Int.toNat_of_nonneg height_comparison_of_auxiliary_hypotheses]; linarith
    rw [he, key]
  · have height_comparison_of_auxiliary_hypotheses : 0 ≤ -t := by nlinarith
    have he : e₁ = e₂ + f * (-t).toNat := by
      zify; rw [Int.toNat_of_nonneg height_comparison_of_auxiliary_hypotheses]; linarith
    rw [he, key]

theorem galois_index_step_invariant (E : BlowupSequenceOpenCover L) {f : ℕ} (hf : E.DifferentialGeneratingSystem ^ f = 1) (τ : L ≃ₐ[ℚ] L) (c j j' : ℕ)
    (hj : j < E.preserves_product_and_polynomial) (hj' : j' < E.preserves_product_and_polynomial) (h : ((f * E.m₁ : ℕ) : ℤ) ∣ (j : ℤ) - j' - c * E.m₁) :
    E.galois_index_step (τ, j) = E.galois_index_step (E.DifferentialGeneratingSystem ^ c * τ, j') := by
  obtain ⟨t, ht⟩ := h
  push_cast at ht
  have hm := E.one_le_initial_index
  have h1 := Nat.div_add_mod (E.preserves_product_and_polynomial - 1 - j) E.m₁
  have h2 := Nat.div_add_mod (E.preserves_product_and_polynomial - 1 - j') E.m₁
  have r1 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - j) (by omega : 0 < E.m₁)
  have r2 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - j') (by omega : 0 < E.m₁)
  have e1 : ((E.preserves_product_and_polynomial - 1 - j : ℕ) : ℤ) = (E.preserves_product_and_polynomial : ℤ) - 1 - j := by omega
  have e2 : ((E.preserves_product_and_polynomial - 1 - j' : ℕ) : ℤ) = (E.preserves_product_and_polynomial : ℤ) - 1 - j' := by omega
  unfold BlowupSequenceOpenCover.galois_index_step
  simp only [Prod.mk.injEq]
  generalize (E.preserves_product_and_polynomial - 1 - j) / E.m₁ = k₁ at h1 ⊢
  generalize (E.preserves_product_and_polynomial - 1 - j') / E.m₁ = k₂ at h2 ⊢
  generalize (E.preserves_product_and_polynomial - 1 - j) % E.m₁ = s₁ at h1 r1
  generalize (E.preserves_product_and_polynomial - 1 - j') % E.m₁ = s₂ at h2 r2
  have hA1 : (E.m₁ : ℤ) * k₁ + s₁ = (E.preserves_product_and_polynomial : ℤ) - 1 - j := by rw [← e1, ← h1]; push_cast; ring
  have hA2 : (E.m₁ : ℤ) * k₂ + s₂ = (E.preserves_product_and_polynomial : ℤ) - 1 - j' := by rw [← e2, ← h2]; push_cast; ring
  have hs : (s₁ : ℤ) = s₂ := by
    have hd : (E.m₁ : ℤ) ∣ (s₁ : ℤ) - s₂ :=
      ⟨(k₂ : ℤ) - k₁ - c - f * t, by linear_combination hA1 - hA2 - ht⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hk : (k₂ : ℤ) - k₁ = c + f * t := by
    have h0 : (E.m₁ : ℤ) * ((k₂ : ℤ) - k₁ - c - f * t) = 0 := by
      linear_combination hA2 - hA1 + ht + hs
    rcases mul_eq_zero.1 h0 with h0 | h0
    · omega
    · linarith
  constructor
  · rw [← mul_assoc]
    congr 1
    have e : ∀ k : ℕ, E.DifferentialGeneratingSystem⁻¹ ^ k = E.DifferentialGeneratingSystem ^ (-(k : ℤ)) := fun k => by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e, e, ← zpow_natCast E.DifferentialGeneratingSystem c, ← zpow_add, zpow_eq_zpow_iff_modEq]
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hf)) ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-t, by linear_combination (-1 : ℤ) * hk⟩
  · zify
    linear_combination hA1 - hA2 - hs

theorem triangularizable_cartan_property (E : BlowupSequenceOpenCover L) {m r : ℕ} {F : ℕ → PolynomialListBounds L} (hC : E.filtered_submodule_condition m r F) (σ : L ≃ₐ[ℚ] L)
    (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) : F a σ j ≤ F b σ j := by
  classical
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨τ, i, -, exists_square_parameter_configuration⟩ := hC.2.1 n (by omega)
    refine le_trans (ih (by omega)) ?_
    rw [exists_square_parameter_configuration]
    by_cases hσ : σ = τ
    · subst hσ
      rw [Function.update_self]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hji]
    · rw [Function.update_of_ne hσ]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1

end
