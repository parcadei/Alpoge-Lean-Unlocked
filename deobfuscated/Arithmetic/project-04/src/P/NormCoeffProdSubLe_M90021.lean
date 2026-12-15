module
public import P.IsScalarMatrix_M39924
public import P.ValuationEvalLePow_M49128
public import P.ExistsShiftedFourierExpansion_M62546
public import P.ComplexSpecializationBound_M49135
import P.ExistsExtensionPrimeComplexSubring_M43658
import P.ModularValuationConditionHolds_M09011

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open Polynomial UpperHalfPlane Real
open scoped MatrixGroups

private theorem norm_coeff_prod_sub_le {ι : Type*} (S : Finset ι) (g : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ ψ ∈ S, ‖g ψ‖ ≤ M) (i : ℕ) :
    ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff i‖ ≤ (S.card.choose i : ℝ) * M ^ (S.card - i) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rcases i with _ | j
    · simp
    · simp [coeff_one]
  | insert a S ha ih =>
    have hS : ∀ ψ ∈ S, ‖g ψ‖ ≤ M := fun ψ h => hg ψ (Finset.mem_insert_of_mem h)
    have ha' : ‖g a‖ ≤ M := hg a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases i with _ | j
    · have h0 := ih hS 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0 ⊢
      rw [mul_coeff_zero]
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0 * (X - C (g a)).coeff 0‖
          = ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0‖ * ‖g a‖ := by simp
        _ ≤ M ^ S.card * M := mul_le_mul h0 ha' (norm_nonneg _) (pow_nonneg hM _)
        _ = M ^ (S.card + 1) := (pow_succ M _).symm
    · rw [coeff_mul_X_sub_C, Nat.choose_succ_succ, Nat.add_sub_add_right]
      have h1 := ih hS j
      have h2 := ih hS (j + 1)
      have h3 : (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M ≤
          (S.card.choose (j + 1) : ℝ) * M ^ (S.card - j) := by
        by_cases hj : j + 1 ≤ S.card
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j - (∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1) * g a‖
          ≤ ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j‖ +
              ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1)‖ * ‖g a‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (S.card.choose j : ℝ) * M ^ (S.card - j) +
              (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M := by
            gcongr
        _ ≤ ((S.card.choose j + S.card.choose (j + 1) : ℕ) : ℝ) * M ^ (S.card - j) := by
            push_cast
            linarith

theorem modular_matrix_polynomial_relation_1 {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (prime_complex_subring p))) (hQ : Q.Monic)
    (hφ : ∀ σ : prime_complex_subring p ≃+* prime_complex_subring p,
      ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
        (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧
        ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((prime_complex_subring p).subtype.comp σ.toRingHom)
            ![modular_discriminant z₁, modular_discriminant z₂]) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
            (X - C (R (φ ψ) z₁ z₂)))
    (E : Subfield ℂ) (hE : ∀ x ∈ prime_complex_subring p, x ∈ E) (x₀ x₁ y : E) (e : ℕ)
    (height_ratio_le : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣
      (specialize_bivariate_coeffs_1 (prime_subring_inclusion p E hE) Q x₀).coeff i)
    (hy : (specialized_coefficient_polynomial (specialize_bivariate_coeffs_1 (prime_subring_inclusion p E hE) Q x₀) x₁ e).IsRoot y) (s : E →+* ℂ) :
    log ‖s y‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_extension_prime_complex_subring E hE s
  obtain ⟨φ, h_arg_2235, h_mem_219⟩ := hφ σ
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with h_loc_17124
  set P := specialize_bivariate_coeffs_1 (prime_subring_inclusion p E hE) Q x₀ with h_loc_20177
  have h_loc_542 : P.Monic := hQ.map _
  have hPdeg : P.natDegree = Q.natDegree := hQ.natDegree_map _
  set P' := P.map (mapRingHom s) with h_arg_1076
  have h_monic_46 : P'.Monic := h_loc_542.map _
  have h_le_1891 : P'.natDegree = Q.natDegree := by rw [h_loc_542.natDegree_map, hPdeg]
  have hy' : (specialized_coefficient_polynomial P' (s x₁) e).IsRoot (s y) := by
    have := hy.map (f := s)
    rwa [map_specialized_polynomial_1] at this
  have exi_115 : ∀ u : ℂ, (Polynomial.evalRingHom u).comp ((mapRingHom s).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (prime_subring_inclusion p E hE))
        ![Polynomial.C x₀, Polynomial.X])) =
      MvPolynomial.eval₂Hom ((prime_complex_subring p).subtype.comp σ.toRingHom) ![s x₀, u] := by
    intro u
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [prime_subring_inclusion] using hσ a.1 a.2
    · intro i
      fin_cases i <;> simp
  have hcoeff : ∀ i (z₀ z : ℍ), modular_discriminant z₀ = s x₀ →
      (P'.coeff i).eval (modular_discriminant z) = (∏ ψ ∈ S, (X - C (R (φ ψ) z₀ z))).coeff i := by
    intro i z₀ z h0
    rw [← h_mem_219 z₀ z, coeff_map, h0, ← exi_115 (modular_discriminant z)]
    rw [coeff_map, h_loc_20177, specialize_bivariate_coeffs_1, coeff_map]
    rfl
  obtain ⟨z₀, hz₀⟩ := modular_valuation_condition_holds.1 (s x₀)
  have h_lt_508 : Q.natDegree = S.card := by
    have h := congrArg Polynomial.natDegree (h_mem_219 z₀ z₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at h
  have hSp : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : S.card ≤ p ^ 4 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ]
      change Fintype.card (Fin 2 → Fin 2 → ZMod p) ≤ p ^ 4
      simp [ZMod.card, ← pow_mul]
    exact_mod_cast this
  set L := log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log 2 + log p ^ 3 with h_loc_21268
  set M := exp (10 ^ 30 * N * L) with h_arg_5284
  have first_period_eq : 0 ≤ M := (exp_pos _).le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_loc_6413 : ∀ z : ℍ, ‖modular_discriminant z - s x₁‖ = 1 → ∀ ψ ∈ S, ‖R (φ ψ) z₀ z‖ ≤ M := by
    intro z hz ψ hψ
    have dif_105 : (φ ψ).det = t := h_arg_2235 ψ (Finset.mem_filter.1 hψ).2
    have log_height_le_of_size_bound := hR.size (φ ψ) z₀ z dif_105
    have hu : log⁺ ‖modular_discriminant z‖ ≤ log⁺ ‖s x₁‖ + log 2 := by
      have hle : ‖modular_discriminant z‖ ≤ ‖s x₁‖ + 1 := by
        calc ‖modular_discriminant z‖ = ‖(modular_discriminant z - s x₁) + s x₁‖ := by rw [sub_add_cancel]
          _ ≤ ‖modular_discriminant z - s x₁‖ + ‖s x₁‖ := norm_add_le _    _
          _ = ‖s x₁‖ + 1 := by rw [hz, add_comm]
      calc log⁺ ‖modular_discriminant z‖ ≤ log⁺ (‖s x₁‖ + 1) :=
            posLog_le_posLog (by linarith [norm_nonneg (modular_discriminant z)]) hle
        _ ≤ log 2 + log⁺ ‖s x₁‖ + log⁺ 1 := posLog_add
        _ = log⁺ ‖s x₁‖ + log 2 := by rw [posLog_one]; ring
    by_cases h0 : R (φ ψ) z₀ z = 0
    · rw [h0, norm_zero]
      exact first_period_eq
    · rw [← exp_log (norm_pos_iff.2 h0), h_arg_5284]
      apply exp_le_exp.2
      rw [hz₀] at log_height_le_of_size_bound
      refine log_height_le_of_size_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [h_loc_21268]
      linarith
  have h_loc_16767 : ∀ i, (X - C (s x₁)) ^ ((P'.natDegree - i) * e) ∣ P'.coeff i := by
    intro i
    rw [h_le_1891, h_arg_1076, coeff_map, coe_mapRingHom]
    simpa [Polynomial.map_pow, Polynomial.map_sub] using Polynomial.map_dvd s (height_ratio_le i)
  have h_loc_16330 : ∀ i (u : ℂ), ‖u - s x₁‖ = 1 →
      ‖(P'.coeff i).eval u‖ ≤ (P'.natDegree.choose i : ℝ) * M ^ (P'.natDegree - i) := by
    intro i u hu
    obtain ⟨z, rfl⟩ := modular_valuation_condition_holds.1 u
    rw [hcoeff i z₀ z hz₀, h_le_1891, h_lt_508]
    exact norm_coeff_prod_sub_le S _ first_period_eq (h_loc_6413 z hu) i
  have hbound := complex_specialization_bound h_monic_46 (s x₁) e M first_period_eq h_loc_16767 h_loc_16330 (s y) hy'
  rw [h_le_1891, h_lt_508] at hbound
  have h_le_3883 : (8 : ℝ) ≤ p := by
    have : 8 ≤ p := le_trans (by norm_num) hp
    exact_mod_cast this
  have h_le_7154 : 2 ≤ log p := by
    have h_loc_9582 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_le_log (by norm_num) h_le_3883
    linarith [log_two_gt_d9]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hR.pos.1
  have hA : 0 ≤ log⁺ ‖s x₀‖ := posLog_nonneg
  have hB : 0 ≤ log⁺ ‖s x₁‖ := posLog_nonneg
  have exc_100 : log 2 < 1 := by linarith [log_two_lt_d9]
  have h_loc_11107 : 0 < log 2 := by linarith [log_two_gt_d9]
  have h_loc_15115 : 0 ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
    positivity
  by_cases hsy : s y = 0
  · rw [hsy, norm_zero, log_zero]
    exact h_loc_15115
  have hpos : 0 < ‖s y‖ := norm_pos_iff.2 hsy
  have hp0 : (0 : ℝ) < p := by linarith
  calc log ‖s y‖ ≤ log (2 * (p : ℝ) ^ 4 * M) := by
        refine log_le_log hpos (hbound.trans ?_)
        gcongr
    _ = log 2 + 4 * log p + 10 ^ 30 * N * L := by
        rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
          log_pow, log_exp]
        push_cast
        ring
    _ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
        rw [h_loc_21268]
        push_cast
        have hsq : 4 ≤ log p ^ 2 := by nlinarith
        have hp3 : 4 * log p ≤ log p ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ log p)
          linarith [show log p ^ 3 = log p ^ 2 * log p by ring]
        have h_le_3722 : 8 ≤ log p ^ 3 := by linarith
        have hK : (2 : ℝ) ≤ 10 ^ 30 * N := by nlinarith
        have hK0 : (0 : ℝ) ≤ 10 ^ 30 * N := by linarith
        have f1 := mul_le_mul_of_nonneg_left hp3 hK0
        have f2 := mul_le_mul_of_nonneg_left h_le_3722 hK0
        have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ log p)
        have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left exc_100.le hK0
        have bracket_eq_zero_of_fixed : 0 ≤ 10 ^ 30 * (N : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖) := by positivity
        nlinarith

end Corollaries_1.SubspaceDegree
