module

public import P.TensorPowerHeightBound_M38209
import P.ExistsDivisibleLogCutoff_M63383

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {satisfies_polynomial_system_1 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)]

private theorem is_compact_flat_constraints (C : ClosedFlatFamily) (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_coordinate_eval l) continuous_const

omit [DecidableEq V] in
private theorem one_add_sum_norm_pos (y : V → double_block_equiv) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem norm_normalized_triple_block_le_one (y : V → double_block_equiv) (m : ℕ) (s : IndependentTriple V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • IntegralPrimeSums.triple_block_equiv y m s‖ ≤ 1 := by
  have hρ := one_add_sum_norm_pos y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_indexed_block_value_le y s.1).trans (by gcongr; linarith)

private theorem weighted_linear_combination_bound {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (adm_100 : M ≤ B) (hφ : φ * M ≤ D * B) (h_le_170 : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have h_loc_5653 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans adm_100
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (adm_100.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg h_loc_5653 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem auxiliary_parameter_inequality {A f field_tower_derivation_property_of_uniformity ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (weight_difference_bound : 8 * ε ≤ field_tower_derivation_property_of_uniformity) (hf : field_tower_derivation_property_of_uniformity ≤ f)
    (he : e ≤ ε * A) (lie_bracket_eq_zero_of_ne : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - field_tower_derivation_property_of_uniformity + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left weight_difference_bound hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem closed_flat_wronskian_estimate (C : ClosedFlatFamily) [Nonempty V] {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → double_block_equiv) {ord : V → ℕ} {h : ℝ} (hh : rational_family_order_bound T ord h) {h_loc_230 c : ℝ} (parameter_pos_1 : 0 < h_loc_230)
    (h_loc_3150 : WronskianValuationBounds T y (C.F.val (is_term_eval_section T y) - h_loc_230) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (is_term_eval_section (U ℓ) y) ≤ C.F.val (is_term_eval_section T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.half_support_integral y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases szp_100 : ∀ ℓ ∈ S, U ℓ = 0
  · have := IntegralPrimeSums.sum_prime_log_mul_le_height hT h0 hh hS fun ℓ hℓ x => by simpa [szp_100 ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.half_support_integral y * Real.log 4 := mul_nonneg (half_support_integral_nonneg y) (Real.log_nonneg (by norm_num))
  have hlt_103 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.half_support_integral y * Real.log 4 ≤ C.F.val (is_term_eval_section T y) := by
    obtain ⟨ℓ, hℓ, eva_108⟩ := by simpa only [not_forall] using szp_100
    linarith [(hU ℓ hℓ).2.2 eva_108, C.F.nonneg_of_invariant_approximation (is_term_eval_section (U ℓ) y), mul_le_of_le_one_left hlt_103.le hκ.2.le]
  obtain ⟨ε, hε, h_le_6054, weight_difference_bound⟩ : ∃ ε > 0, ε ≤ h_loc_230 ∧ 8 * ε ≤ κ * η - Flat.half_support_integral y * Real.log 4 :=
    ⟨min h_loc_230 ((κ * η - Flat.half_support_integral y * Real.log 4) / 8), lt_min parameter_pos_1 (by linarith), min_le_left _ _,
      by linarith [min_le_right h_loc_230 ((κ * η - Flat.half_support_integral y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.exists_finite_flat_control (is_term_eval_section T y) hε
  have hρ := one_add_sum_norm_pos y
  have hn₁ := IntegralPrimeSums.one_le_log_card (satisfies_polynomial_system_1 := satisfies_polynomial_system_1) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, finset_spec, h_lt_557, hcov⟩ := IntegralPrimeSums.uniform_bound_on_compact_flats h0 y hR hc (is_compact_flat_constraints C L δ) (s := C.F.val (is_term_eval_section T y) - 2 * ε)
    (fun G hG => h_loc_3150 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, exh_100⟩ := IntegralPrimeSums.exists_divisible_log_cutoff (Flat.half_support_integral (IntegralPrimeSums.triple_block_equiv y m)) hε h_lt_557 r
  obtain ⟨a, ha, com_102⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := com_102 C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have adm_100 : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have h_loc_14326 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (IndependentTriple V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast tuple_card_mul_le (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (IndependentTriple V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have exc_101 : 0 < t := by positivity
  obtain ⟨H, happ⟩ := IntegralPrimeSums.integer_weight_flat_prime_estimate (C.exists_homogeneous_substitution _ C.mem) hT h0 y hh hR hS hU hlt_103.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) exc_101.le exh_100 (weighted_linear_combination_bound (C := C₀) hM adm_100 hφ (by positivity) (by positivity) h_loc_14326 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (is_term_eval_section T y) - 2 * ε)) _ _ S
    (Integral.deriv_eq_sum_of_weighted_sum fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ integral_differential_family hT hθ)
    ((tensor_comparison.tensor_comparison_component_sum a i₀).exists_residue_specialization.local_factor_congruence (ha i₀).2) (norm_normalized_triple_block_le_one y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le h_loc_14326 hn₁)) (IntegralPrimeSums.eval_weighted_derivative_section a hr _) hS
    (fun G hG h_loc_23519 => by
      obtain ⟨i, hi⟩ := com_102 G ⟨hG, h_loc_23519⟩
      refine le_trans ?_ (C.exists_homogeneous_substitution G hG (is_term_eval_section (deriv_eq_sum_of_weighted_sum a) (IntegralPrimeSums.triple_block_equiv y m)) t exc_101.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.valuation_le_section a _ i)) exc_101.le) happ
  refine auxiliary_parameter_inequality (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε weight_difference_bound hf ?_
    (e' := t * (Flat.half_support_integral (IntegralPrimeSums.triple_block_equiv y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (half_support_integral_nonneg _)).trans (exh_100 ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) adm_100)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) exc_101.le).trans_eq (by ring)

end Ari_102.FiniteConfigurations
