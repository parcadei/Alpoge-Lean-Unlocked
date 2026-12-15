module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private lemma theta_coordinates_inl (φ : ℂ ≃+* ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) :
    conjugate_theta_coordinates φ σ ε τ z (Sum.inl (σ c)) = φ (theta_value_at_level M τ c) / ε c := by
  simp [conjugate_theta_coordinates]

private lemma theta_coordinates_inr (φ : ℂ ≃+* ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) :
    conjugate_theta_coordinates φ σ ε τ z (Sum.inr (σ c)) = φ (the_102 M τ z c) / ε c := by
  simp [conjugate_theta_coordinates]

private lemma admissible_rank_indices_nonempty {T : Finset (Der_100 g M)}
    (hT : admissible_rank_indices M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma theta_constant_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (Der_100 g M)} (h : eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T) ≠ 0)
    {c : Der_100 g M} (hc : c ∈ T) : theta_value_at_level M τ c ≠ 0 := by
  simp only [rank_condition_polynomial_1, map_prod, eval_X, period_coordinate_value] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma rank_condition_coefficient_ne_zero (aev_102 : level_coefficient_degree_condition) (hM : 0 < M) (k : ℕ)
    (c : Der_100 g M) : rank_condition_coefficient M k c ≠ 0 := fun h => by
  have := (aev_102 g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma exists_admissible_rank_evaluation (hχ : mv_polynomial_degree_condition_4)
    (hT : admissible_rank_indices_map_shift) (wed_100 : theta_coordinates_ne_zero) (aev_102 : level_coefficient_degree_condition) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (rank_relation_ideal g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) →
      (∃ c : Der_100 g M, x (Sum.inr c) ≠ 0) → x ∈ paired_coordinate_locus g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (house_zero_2 : level_relation_vanishing_under_aut g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k)
    (σ : Der_100 g M ≃ Der_100 g M) (hσ : ∀ c, σ c = shift_derivation_index hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ) (z : Fin g → ℂ) :
    conjugate_theta_coordinates φ σ (rank_condition_coefficient M k) τ z ∈ paired_coordinate_locus g M := by
  obtain ⟨T₀, hT₀, eva_108⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => house_zero_2 φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [rank_condition_polynomial_1, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      theta_coordinates_inl]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (theta_constant_ne_zero eva_108 hc))
        (rank_condition_coefficient_ne_zero aev_102 hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (wed_100 g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [theta_coordinates_inr]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (rank_condition_coefficient_ne_zero aev_102 hM k c)

theorem multivariate_polynomial_relation_7 : coefficient_field_polynomial_degree_condition := by
  intro hB hχ hT wed_100 h_loc_19963 aev_102 g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, h_loc_19963⟩ := h_loc_19963 g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM height_ratio_le house_zero_2 φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) height_ratio_le
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) height_ratio_le
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) height_ratio_le
  have hmem := exists_admissible_rank_evaluation hχ hT wed_100 aev_102 hB hM h4 h1 house_zero_2 φ k hk hφ σ hσ
    τ hτ
  simp only [paired_coordinate_locus, Set.mem_ofPred_eq] at hmem
  choose h_loc_16032 h_loc_12027 valuation_subring_coordinate_criterion sf cusp_norm_bounds hxf using hmem
  have hε : ∀ c : Der_100 g M, rank_condition_coefficient M k c ≠ 0 := rank_condition_coefficient_ne_zero aev_102 hM k
  have hinl : ∀ z c, sf z * theta_value_at_level M (h_loc_16032 z) (σ c) =
      φ (theta_value_at_level M τ c) / rank_condition_coefficient M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [theta_coordinates_inl, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      period_coordinate_value] at this
    exact this.symm
  have hinr : ∀ z c, cusp_norm_bounds z * the_102 M (h_loc_16032 z) (valuation_subring_coordinate_criterion z) (σ c) =
      φ (the_102 M τ z c) / rank_condition_coefficient M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [theta_coordinates_inr, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, eva_108⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := admissible_rank_indices_nonempty hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (theta_constant_ne_zero eva_108 hc₀))
      (hε c₀) this.symm
  refine ⟨h_loc_16032 0, (sf 0)⁻¹, h_loc_12027 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have h_loc_13536 : period_matrix_relation_2 M (h_loc_16032 z) (h_loc_16032 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, h_loc_758⟩ :=
      h_loc_19963 M hM h2 (h_loc_16032 z) (h_loc_16032 0) (h_loc_12027 z) (h_loc_12027 0) h_loc_13536 (valuation_subring_coordinate_criterion z)
    refine ⟨cusp_norm_bounds z / κ, z', funext fun c => ?_⟩
    have hp := congrFun h_loc_758 (σ c)
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end w_arith.AbelianHeights_1
