module
public import P.IterationBound_M55102
public import P.WeierstrassPoleConditionHolds_M28933

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open weierstrass_pole_condition_2 in
theorem weierstrass_measure_condition_holds : weierstrass_measure_condition_1 := by
  intro C hC h_loc_21587 h_le_5208 hY hH hE W L M N f a hΔ hL hN hMN h_loc_11706 hf t δ hδ hinj
  push_cast
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := h_loc_11706.2.1
  have prime_bound_le : ∀ i, δ i ∈ Gamma0 M := fun i => gamma_one_mem_gamma_zero_of_dvd hMN (hδ i)
  have h_loc_17335 := fourier_period_pole_relation hE hY hH hΔ hL hM hf h_loc_11706
  have h_loc_5945 : ∀ τ : ℍ,
      weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a (modular_matrix_2 N • τ)) =
      weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a τ) := fun τ => by
    rw [fourier_series_modular_invariant hE hM hMN hf τ]
  have h_ne_164 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a ((δ i * ρ) • τ)) =
        weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => gamma_zero_fourier_comparison hE hY hM hf ha (prime_bound_le i) (prime_bound_le j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have exh_100 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases polynomial_valuation_data : 5 ≤ N
  · obtain ⟨w, h_loc_14257, h_mem_2377, h_arg_13484⟩ := h_loc_21587 N polynomial_valuation_data
    obtain ⟨s, hs, h_arg_10704⟩ := h_le_5208 N hN
    have hbound := hC N w _ hN h_loc_14257 h_loc_17335 (fun τ => h_mem_2377 _ (lower_unipotent_mem_gamma_one N) τ)
      h_loc_5945 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg analytic_geometry exh_100
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ eva_108
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => eva_108 (by rw [h])
        exact (h_ne_164 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_arg_10704 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_arg_10704 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_arg_13484 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_mem_2377 _ (hδ i), h_mem_2377 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have polynomial_relations : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN h_loc_17335 h_loc_17335 h_loc_5945 h_loc_5945 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg analytic_geometry exh_100)
      linarith
    · intro i j hij
      exact (h_ne_164 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end Corollaries_1
