module
public import P.ExistsNonnegUniformBound_M14122
public import P.ResidueConditionMono_M52460
public import P.RpowNegLeOfScale_M73266
public import P.ExistsEventualGrowthThreshold_M72730

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

set_option maxHeartbeats 800000 in
theorem eventual_bound_of_max_parameter : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), finite_measure_growth_condition (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' complex_structure_intertwine h₀ : ℝ) (differential_coefficient_eval : ℕ), 0 < ϑ → 12 ≤ complex_structure_intertwine → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈complex_structure_intertwine⌉₊ + cG + cS + 20) ≤ differential_coefficient_eval → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h : ℝ), sc.n = n → x ^ differential_coefficient_eval ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → ultrascale_measure_condition w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → NumberFieldApproximationData η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ complex_structure_intertwine →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      RationalMatrixAlgebraConditions cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      measure_parameter_bounds w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ complex_structure_intertwine ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        measure_parameter_bounds w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' complex_structure_intertwine h₀ differential_coefficient_eval theta_pos_1 complex_structure_intertwine_map hh₀ h_loc_16318 B
  obtain ⟨x₁, hx₁⟩ := ExponentialLog.exists_eventual_growth_threshold CP ϑ complex_structure_intertwine A' h₀ B cG cS differential_coefficient_eval theta_pos_1 complex_structure_intertwine_map hh₀ h_loc_16318
  obtain ⟨x₂, hx₂⟩ := LogExpBounds.weighted_linear_combination_bound c₂ CP ϑ theta_pos_1
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη h_le_7752 n hxn hnx w sc h hn hT h_mem_1528 hTY h_loc_22259 hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard continuous_matrix_eq differential_eq he₀
    hz hs1 det_eq_weight_two_minor h_le_4956 h_lt_879
  obtain ⟨hx1, h_le_2154, hn1, h_loc_18170, h_loc_102, hb, hc, hB, hcs, adj_101, h5, ho, he, dedekind_valuation, double_le_scaled_pow, h_loc_369, hUT, hM, hρ, h_loc_22284, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have orbit_height := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn differential_eq he₀
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_lt_410 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_loc_4601 : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have h_mem_945 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_loc_2689 : 0 ≤ Real.log sc.Y := h_mem_1528.le
  have h_loc_18026 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_loc_12662 : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) h_loc_18170
  have log_height_linear_family : 0 ≤ h := le_trans (pow_nonneg adj_101.le _) h_le_4956.cubic_splitting_bound
  have h_loc_19462 : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ form_nonneg_of_mem
    refine le_trans (pow_le_pow_right₀ h_le_2154 (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) exc_100 h_lt_410
  have h_loc_14005 : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans orbit_height h_loc_19462
  have h_le_111 : e₀ + (G + 1) * m ≤ side := by exact_mod_cast h_loc_14005
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := det_eq_weight_two_minor
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb form_nonneg_of_mem
      _ = (n : ℝ) ^ 2 := by ring
  have h_le_4504 : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) h_loc_14005
    · exact le_rfl
  obtain ⟨E₁, h_loc_9427⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have h_le_6309 : 0 ≤ E₁ := by rw [h_loc_9427]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) h_loc_18026
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left h_loc_12662 (le_max_right CP 0); linarith
  have h_loc_1323 : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [h_loc_9427]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have h_loc_16538 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have h_le_4618 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one h_le_4618]; exact one_le_pow₀ hn1
  have hD : weighted_count_estimate h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      weighted_count_estimate h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [h_loc_9427]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h_loc_18026
    simp only [weighted_count_estimate]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg log_height_linear_family (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := h_lt_879
  obtain ⟨S₁, hS₁⟩ := RationalBoxApproximation.mono hD le_rfl le_rfl le_rfl S
  have h_loc_18341 : prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have le_one_sub_inv_mul : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) h_le_111
  have iterate_two_pow_le_ack : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have iterate_ack_le_higher_ack : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ exc_100, ← div_mul_eq_mul_div]; exact continuous_matrix_eq
    rw [← Real.rpow_natCast_mul form_nonneg_of_mem, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have iterate_ack_six_le_ack_eight : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) h_loc_4601]
  have hierarchy_le_of_domain_vector : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((h_le_4504 s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have h_le_4510 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have h_le_229 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_loc_2812 : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul form_nonneg_of_mem]; push_cast; exact le_of_eq (by congr 1; ring)
  have h_le_5031 : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have h_le_1773 : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (h_le_4504 s) exc_100.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right det_eq_weight_two_minor exc_100.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ exc_100.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have h_le_6579 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 exc_100.le
    push_cast at hz
    linarith
  have h_le_2519 : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have combine_polynomial_atlases : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul combine_polynomial_atlases hTY h_loc_4601 form_nonneg_of_mem
    linarith
  have h_loc_13118 : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have h_le_6604 : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left h_loc_13118 form_nonneg_of_mem
    have finite_prime_condition_of_max_valuation_diff : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have h_le_428 : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have h_loc_21724 : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_mem_945) (mul_nonneg (Nat.cast_nonneg _) h_loc_4601)
  have h_le_31 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) h_mem_945 form_nonneg_of_mem
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY h_loc_4601 form_nonneg_of_mem
    have projection_eq_of_bracket_eq_zero : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg form_nonneg_of_mem h_loc_2689
    linarith
  have h_loc_1811 : finite_ball_condition w sc h η m 0 (integer_scale η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have bracket_quadratic_form_le : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have definable_formula_exists_arrays : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) h_loc_2689
    linarith
  have h_loc_4197 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ complex_structure_intertwine := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) h_loc_102 w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector h_le_4510 h_le_6309 h_le_229 h_loc_2812 h_le_5031
    ho h_le_1773 h_le_6579 h_le_2519 h_le_6604 dedekind_valuation h_le_428 double_le_scaled_pow h_loc_21724 h_le_31 h_loc_1811 h_le_4956 h_loc_4197 S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg h_le_6309 (by positivity), ?_, ?_, hρ, ?_, ?_, h_loc_22284, hδ η hη h_le_7752, S', hS' h_loc_18341⟩
  · rw [h_loc_9427] at h_le_6309 ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul form_nonneg_of_mem]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem exponent_log_bound : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ theta_pos_1 => LogExpBounds.weighted_linear_combination_bound c₂ CP ϑ theta_pos_1

end ExtendedRiemannHypothesis_1.FiniteEntropy_1
