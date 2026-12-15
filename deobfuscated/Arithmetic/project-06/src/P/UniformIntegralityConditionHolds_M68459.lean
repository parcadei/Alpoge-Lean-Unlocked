import P.WeierstrassLevelStructure_M40062
import P.HouseDetLe_M90761

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

theorem uniform_integrality_condition_holds : uniform_integrality_condition_2 := by
  intro F _ _ m n A l hl hA
  classical
  set B := A.map (algebraMap (𝓞 F) F) with hB
  obtain ⟨a, c, ha, dif_105⟩ := w_arith.D.x_loc_8.exists_injective_minor_of_rank B
  set δ : 𝓞 F := (A.submatrix a c).det with hδ
  have h_loc_19958 : ((δ : 𝓞 F) : F) = (B.submatrix a c).det := RingHom.map_det _ _
  have prime_bound_le : δ ≠ 0 := by
    intro h0
    apply dif_105
    rw [← h_loc_19958, h0]
    rfl
  refine ⟨δ, prime_bound_le, ?_, ?_⟩
  ·
    have hk : B.rank ≤ m := by
      simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := ((m + n + 1 : ℕ) : ℝ) * Real.exp l with hY
    have h_le_6454 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
      (Real.one_le_exp hl)
    have h_loc_576 : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l := by
      intro i j
      have h1 := Real.exp_le_exp.2 (hA (a i) (c j))
      rw [lie_hom_of_commutator, Real.exp_log (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have hfac : ((B.rank.factorial : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank := by
      exact_mod_cast (Nat.factorial_le_pow B.rank).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house ((δ : 𝓞 F) : F) ≤ Y ^ (m + n) := by
      calc house ((δ : 𝓞 F) : F)
            ≤ (Fintype.card (Fin B.rank)).factorial * Real.exp l ^ Fintype.card (Fin B.rank) :=
            house_det_le _ _ (Real.exp_pos l).le h_loc_576
        _ = (B.rank.factorial : ℝ) * Real.exp l ^ B.rank := by rw [Fintype.card_fin]
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank * Real.exp l ^ B.rank :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Y ^ B.rank := by rw [hY, mul_pow]
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ h_le_6454 (by omega)
    calc lie_hom_of_commutator δ ≤ Real.log (Y ^ (m + n)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_le_6454) hh)
      _ = (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, hY, Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp]
          push_cast
          ring
  ·
    intro K _ φ h_ne_zero_1024
    have h_loc_10199 : ((A.map φ).submatrix a c).det ≠ 0 := by
      have : (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) := rfl
      rw [this, ← RingHom.map_det]
      exact h_ne_zero_1024
    calc B.rank = Fintype.card (Fin B.rank) := (Fintype.card_fin _).symm
      _ ≤ (A.map φ).rank := w_arith.D.x_loc_8.card_le_rank_of_det_ne_zero_1 _ a c h_loc_10199

end w_arith.AllDegreesForm_1
