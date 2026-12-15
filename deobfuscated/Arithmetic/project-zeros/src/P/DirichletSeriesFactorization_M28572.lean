module

public import P.CharacterOrder_M51632
public import P.AnalyticOrderNeTop_M76478
public import P.ExistsHalfPlaneBoundedFactor_M55677
public import P.TwoLeAbsNormMaximalIdeal_M24581

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem dirichlet_series_factorization (hR : dirichlet_series_condition_1) (hMI : subgroup_character_average_identity) (D : FiniteComplexExpansion (com_125.galois_prime_weight M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_monic_44 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.exists_aeval_compatible_specialization γ g * subgroup_character_value_1 H ψ g := by
  classical
  obtain ⟨E, h_le_3797, h_loc_1940, -, -, h_loc_5482⟩ := FiniteModularConfigurations.exists_bounded_euler_factor hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h_loc_21451 : ∑ g, subgroup_character_value_1 H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (character_order ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (character_order ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, subgroup_character_value_1 H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [character_order, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, subgroup_character_value_1 H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h_mem_542 : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (character_order ψ : ℂ) / (s - 1) + deriv (galois_series (subgroup_character_value_1 H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := FiniteModularConfigurations.has_deriv_at_galois_series (subgroup_character_value_1 H ψ) hs
    have exi_115 : F =ᶠ[nhds s] fun t => (t - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => h_monic_44 t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ character_order ψ)
        ((character_order ψ : ℂ) * (s - 1) ^ (character_order ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (character_order ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (galois_series (subgroup_character_value_1 H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [h_monic_44 s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [exi_115.deriv_eq, hG.deriv, h_monic_44 s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, h_diff_80⟩ := h_mem_542 s hs
    have h_ne_zero_1026 : E s ≠ 0 := h_loc_1940 s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (h_le_3797 s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, galois_series_1 σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.specializes_to_endomorphism_polynomial σ s hs).tsum_eq
    have hsum := h_loc_5482 s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, subgroup_character_value_1 H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, subgroup_character_value_1 H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (character_order ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (character_order ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, h_loc_21451, hc] at hsum
    rw [hsplit, h_diff_80]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have h_loc_11950 := nonvanishing_continuation (F * E) D.fn b (fun _ => 0) (hF.mul h_le_3797) D.exists_polynomial_of_growth
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (h_mem_542 s hs).1 (h_loc_1940 s (by linarith)))
    (fun k s hs => D.differential_condition_on k s (by linarith)) hFE _ hz
  have h_loc_17364 : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := h_le_3797.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa h_loc_17364,
      h_loc_17364.analyticOrderAt_eq_zero.mpr (h_loc_1940 _ hz), add_zero]
  rw [← hmul, h_loc_11950]
  simp only [hb, FiniteComplexExpansion.exists_aeval_compatible_specialization, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end ExtendedRiemannHypothesis_1.ideal_growth_bound
