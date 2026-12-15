import Mathlib
import P.PeriodSeriesRelation_M00605

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.Z

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

theorem polynomial_derivative_bound_3 : mv_polynomial_derivative_bound := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli h_loc_7564 hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have h_le_1907 : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have h_mem_1009 : ∀ γ ∈ Γ, ∀ b ∈ L, projective_residue_value Λ u (p1 + γ) b ∈ weighted_order_ideal (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (projective_residue_value Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have hme_108 : ∀ γ ∈ Γ, ∀ i ∈ J,
      projective_residue_value Λ u (p1 + γ) (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 :=
    fun γ hγ i hi => eval_trace_relation_eq_zero Λ u _ i (not_mem_lattice_of_two_mul_not_mem _ _ (h2 γ hγ i hi))
  have hbase := coordinate_subspace_separation Λ hinj J u hu hli Γ p1 h_loc_7564 hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have h_loc_21843 : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      lie_word_functional_of_index_bounds Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have h_loc_22747 : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : GeneratedDegreeBound), b ∈ L →
          lie_word_functional_of_index_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * projective_residue_value Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := mul_mem_characteristic_locus J _ _ q b hq (mem_characteristic_locus_of_degree J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := weighted_order_ideal_mul_le (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (h_mem_1009 γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have h_mem_413 : ∀ h_ne_zero_397 ∈ Γ, ∀ y ∈ Ideal.span (series_of_degree_bound Λ u (p1 + h_ne_zero_397) '' L),
          lie_word_functional_of_index_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single h_ne_zero_397 y) := by
        intro h_ne_zero_397 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, projective_residue_value Λ u (p1 + h_ne_zero_397) b = ↑(g i) := fun i => (g i).2
        choose map_polynomial_family_comp h_arg_6308 h_ne_zero_1195 using hg
        have hsplit : Pi.single h_ne_zero_397 y =
            ∑ i, fun γ => (Pi.single h_ne_zero_397 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              projective_residue_value Λ u (p1 + γ) (map_polynomial_family_comp i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = h_ne_zero_397
          · subst hγ
            simp [h_ne_zero_1195, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact lie_word_bound_sum Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => h_loc_22747 _ (map_polynomial_family_comp i) (h_arg_6308 i)
      intro t
      obtain ⟨q0, tan_101, h_arg_14269⟩ := hbase t
      have h_mem_1416 : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (series_of_degree_bound Λ u (p1 + γ) '' L) ∧
          z ∈ power_series_ideal_1 m ^ ((s + 1) * T') ∧ t γ - projective_residue_value Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (h_arg_14269 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z h_loc_1991 using h_mem_1416
      have g1 : lie_word_functional_of_index_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => projective_residue_value Λ u (p1 + γ) q0) :=
        ⟨q0, characteristic_locus_mono J (by omega) tan_101, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : lie_word_functional_of_index_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ h_ne_zero_397 ∈ Γ, Pi.single h_ne_zero_397 (Y h_ne_zero_397)) :=
        lie_word_bound_sum Λ u p1 Γ J _ (wt σ T') _ Γ _ fun h_ne_zero_397 h_ne_zero_669 => h_mem_413 h_ne_zero_397 h_ne_zero_669 (Y h_ne_zero_397) (h_loc_1991 h_ne_zero_397 h_ne_zero_669).1
      have lift_compatibility_of_intertwining : lie_word_functional_of_index_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact ideal_pow_le_weighted_order (wt σ T') hw1 _ (h_loc_1991 γ hγ).2.1⟩
      refine lie_word_functional_congr Λ u p1 Γ J _ (wt σ T') _ t _ (lie_word_bound_add Λ u p1 Γ J _ (wt σ T') _ _ _
        (lie_word_bound_add Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) lift_compatibility_of_intertwining) fun γ hγ => ?_
      have hsum : (∑ h_ne_zero_397 ∈ Γ, Pi.single h_ne_zero_397 (Y h_ne_zero_397)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (h_loc_1991 γ hγ).2.2
      linear_combination this
  have h_le_4222 : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have h_loc_18314 : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (nat_value_at_fin_index σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine period_series_relation Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => projective_residue_value Λ u (p1 + ↑x))
        ?_ ?_ (bounded_multi_index (nat_value_at_fin_index σ T' k)) (multi_index_injective _) (wt σ T') ?_ ?_
      · intro x c q
        exact projective_residue_value_smul Λ u _ c q
      · intro x i hi
        exact hme_108 x.1 x.2 i hi
      · exact weight_multi_index_lt σ T' k h_le_1907 hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := h_loc_21843 (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, card_index_box σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at h_loc_18314
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := h_loc_18314
  exact le_pow_of_scaled_le _ (144 * D) (K0 + 1) m (by omega) h_le_4222
