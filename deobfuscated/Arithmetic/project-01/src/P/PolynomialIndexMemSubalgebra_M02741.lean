module
public import P.ThetaCharacteristicExpansion_M27099
public import P.ExistsSubstitutionDifference_M31310

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

abbrev polynomial_data_type (g M : ℕ) : Type := MvPolynomial (Option (Der_100 g M)) ℚ

def optional_characteristic_index (g M : ℕ) : Option (Der_100 g M) → ℕ := fun o => o.elim 0 fun _ => 1

def polynomial_index_hom (g M : ℕ) : polynomial_data_type g M →ₐ[ℚ] polynomial_index_space_1 g :=
  aeval fun o => o.elim (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) (theta_constant M)

def eval_period_polynomial {M : ℕ} (v : Der_100 g M → ℂ) : polynomial_data_type g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (residue_character_component M) v

def coordinate_specialization_3 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : polynomial_data_type (g' + 1) M →ₐ[ℚ] polynomial_index_space_1 g' :=
  aeval fun o => o.elim (algebraMap ℂ (polynomial_index_space_1 g') (residue_character_component M))
    fun a => if (a.1 j : ℕ) = 0 then theta_constant M (a.erase j) else 0

abbrev level_index (g M : ℕ) : Type := Equiv.Perm (Der_100 g M) × (Der_100 g M → Fin (8 * M ^ 2))

def level_polynomial_action {M : ℕ} (s : level_index g M) : polynomial_data_type g M →ₐ[ℚ] polynomial_data_type g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem polynomial_index_mem_subalgebra (M : ℕ) (r : polynomial_data_type g M) : polynomial_index_hom g M r ∈ rational_polynomial_subalgebra g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (rational_polynomial_subalgebra g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [polynomial_index_hom] using residue_character_mem_subalgebra (g := g) M
    · simpa [polynomial_index_hom] using derivation_matrix_mem M a

private theorem exists_uniform_eval_bound_1 {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w wed_100 hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w wed_100 hw).1 (h₂ v w wed_100 hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w wed_100 hw).2 (h₂ v w wed_100 hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w wed_100 hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨h_mem_1051, h_loc_13041⟩ := h v w wed_100 hw
    have h_loc_2631 := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul h_mem_1051 (hx v wed_100) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul h_mem_1051 hd (norm_nonneg _) hK)
              (mul_le_mul h_loc_13041 (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem eval_period_eq_zero {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : polynomial_data_type (g' + 1) M) (hr : coordinate_specialization_3 M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : period_matrix_bound_1 c τ) : eval_period_polynomial (matrix_derivation_value M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := exists_siegel_lift_with_value (hτ.period_bound_submatrix j).1 1
  have hc : ((w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x).restrictScalars ℚ).comp (coordinate_specialization_3 M j) =
      eval_period_polynomial (matrix_derivation_value M j τ) := by
    unfold coordinate_specialization_3 eval_period_polynomial
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, matrix_derivation_value]
      split_ifs
      · show (theta_constant M (a.erase j)).1 x = _
        rw [theta_coordinate_apply, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem exists_period_bound_of_specialization (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : polynomial_data_type (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) d → coordinate_specialization_3 M j r = 0 →
        ∃ C : ℝ, ∀ τ, period_matrix_bound_1 c τ →
          ‖eval_period_polynomial (theta_value_at_level M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', exists_weighted_homogeneous_monic_relation⟩ := period_difference_exp_bound g' hc
  obtain ⟨B₁, hB₁⟩ := exists_uniform_theta_bound_1 (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := exists_uniform_theta_bound_1 g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := exists_weighted_homogeneous_monic_relation M hM
  obtain ⟨K, L, -, hL, hKL⟩ := exists_uniform_eval_bound_1 (max B₁ B₀) (residue_character_component M) r
  refine ⟨L * (Fintype.card (Der_100 (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have wed_100 : ∀ a, ‖theta_value_at_level M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖matrix_derivation_value M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold matrix_derivation_value
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.period_bound_submatrix j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have house_zero_2 := eval_period_eq_zero j r hr hτ
  have hsum : ∑ a, ‖theta_value_at_level M τ a - matrix_derivation_value M j τ a‖ ≤
      Fintype.card (Der_100 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : Der_100 (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ wed_100 hw).2
  change ‖eval_period_polynomial (theta_value_at_level M τ) r - eval_period_polynomial (matrix_derivation_value M j τ) r‖ ≤ _ at h
  rw [house_zero_2, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (Der_100 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end w_arith.AbelianHeights_1
