module
public import P.WtNonneg_M71579

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.SignedIntervalSums
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1

def sum_product_fin_succ_equiv (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem fin_triple_equiv_inl {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    sum_product_fin_succ_equiv N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem indexed_shift_approximation {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    indexed_root_certificate r (fun α : Fin N × Fin M' => g α.1) (sum_product_fin_succ_equiv N r M' (Sum.inl a)) =
      RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [fin_triple_equiv_inl]
  unfold indexed_root_certificate shifted_multiplicity
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem left_index_weight_eq {N r M' : ℕ} (e₀ adjoin_complex_parameters : ℕ) (a : Fin N × Fin r × Fin M') :
    indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) (sum_product_fin_succ_equiv N r M' (Sum.inl a)) = 2 ^ adjoin_complex_parameters := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [fin_triple_equiv_inl]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else adjoin_complex_parameters) = 2 ^ adjoin_complex_parameters
  simp [h1]

theorem indexed_root_affine_relation {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (h_mem_156 : NumberFieldApproximationData η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (indexed_root_certificate m f α).AffineRelationSystem m 0 (integer_scale η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold RootEnumerationCertificate.AffineRelationSystem indexed_root_certificate shifted_multiplicity RootEnumerationCertificate.exists_refined_invariant_approximation
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' h_loc_15441
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt h_loc_15441 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have h_inj_122 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k eva_108
    dsimp only at eva_108
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at eva_108
    have eq_zero_of_rat_mul_integral : f α.1 k ≠ 0 := by omega
    obtain ⟨matrix_comparison_of_local_data, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_mem_156 α.1 k eq_zero_of_rat_mul_integral
    refine ⟨matrix_comparison_of_local_data, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold integer_scale
    exact Int.lt_ceil.mpr (by linarith)

theorem integer_scale_nonneg_1 {η : ℝ} (hη : 0 < η) : 0 ≤ integer_scale η := by
  unfold integer_scale
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem integer_scale_mul_le_one_1 {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) : (integer_scale η : ℝ) * η ≤ 1 := by
  unfold integer_scale
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem indexed_root_weight_le {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) ≤ 3 * m := by
  have hd : ∀ k, shifted_multiplicity m f α k ≤ m := fun k => by
    unfold shifted_multiplicity
    have := hf α.1 k
    have := α.2.isLt
    omega
  have h_ne_zero_699 := integer_scale_nonneg_1 hη
  have h_lt_663 := integer_scale_mul_le_one_1 hη h_le_3447
  have hc : (((integer_scale η).toNat : ℕ) : ℝ) = (integer_scale η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h_ne_zero_699
  have hsum := MeasuredFiniteSets.sum_exp_sub_telescope η (integer_scale η).toNat
  rw [Int.toNat_of_nonneg h_ne_zero_699, hc] at hsum
  have he : Real.exp ((integer_scale η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr h_lt_663).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold indexed_root_certificate
  rw [MeasuredFiniteSets.interval_sum_eq_exp_sum _ η m 0 (integer_scale η) hd]
  calc ∑ k ∈ Finset.Ico 0 (integer_scale η), (shifted_multiplicity m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (integer_scale η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (MeasuredFiniteSets.exp_succ_sub_exp_nonneg hη.le k)
    _ = m * (Real.exp ((integer_scale η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem weighted_count_estimate_le {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    weighted_count_estimate h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold weighted_count_estimate
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_lt_325 : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) exc_100) (hL 0)
  have h_loc_5629 : ∀ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := indexed_root_weight_le hη h_le_3447 f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) exc_100
    calc RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * e α.2 * Real.log 2
        = RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => h_loc_5629 α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.SignedIntervalSums
