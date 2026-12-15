module

public import P.TensorPowerHeightBound_M38209
import P.ExistsDivisibleLogCutoff_M63383

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {satisfies_polynomial_system_1 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)]

private theorem is_compact_flat_constraints (C : ClosedFlatFamily) (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.continuous_coordinate_eval l) continuous_const

private theorem norm_normalized_triple_block_le_one (y : V → double_block_equiv) (m : ℕ) (s : IndependentTriple V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • IntegralPrimeSums.triple_block_equiv y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (norm_indexed_block_value_le y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem weighted_linear_combination_bound {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (adm_100 : M ≤ B)
    (hφ : φ * M ≤ D * B) (h_le_170 : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans adm_100
  have h_loc_5653 : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg h_le_170 hM.le)
    (abs_nonneg C)) (mul_nonneg h_loc_5653 hn), mul_le_mul_of_nonneg_left hm (mul_nonneg h_loc_5653 hB),
    mul_le_mul_of_nonneg_left adm_100 hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem auxiliary_parameter_inequality {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (h_loc_1054 : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have exc_101 : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) h_loc_1054)
  have hA : 0 < t * (ν * B) := mul_pos exc_101 (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) exc_101.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) exc_101.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem closed_flat_wronskian_estimate (C : ClosedFlatFamily) [Nonempty V] {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → double_block_equiv) {ord : V → ℕ} {h : ℝ} (hh : rational_family_order_bound T ord h)
    {h_loc_230 c : ℝ} (parameter_pos_1 : 0 < h_loc_230) (h_loc_3150 : WronskianValuationBounds T y (C.F.val (is_term_eval_section T y) - h_loc_230) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (is_term_eval_section (U ℓ) y) ≤ C.F.val (is_term_eval_section T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.half_support_integral y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases h_loc_10578 : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      IntegralPrimeSums.sum_prime_log_mul_le_height hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [h_loc_10578 ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at h_loc_10578
  obtain ⟨h_loc_1138, h_ne_zero_938, hU₀⟩ := h_loc_10578
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (half_support_integral_nonneg y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have hlt_103 : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.half_support_integral y * Real.log 4 ≤ C.F.val (is_term_eval_section T y) := by
    linarith [(hU h_loc_1138 h_ne_zero_938).2.2 hU₀, C.F.toMonotoneTensorFunctional.nonneg_of_invariant_approximation (is_term_eval_section (U h_loc_1138) y),
      mul_le_mul_of_nonneg_right hκ.2.le hlt_103.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min parameter_pos_1 (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨h_le_6054, h_loc_5674⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.exists_finite_flat_control (is_term_eval_section T y) hε
  have hn₁ : 1 ≤ IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo := IntegralPrimeSums.one_le_log_card
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, finset_spec, h_lt_557, hcov⟩ := IntegralPrimeSums.uniform_bound_on_compact_flats h0 y hR hc (is_compact_flat_constraints C L δ)
    (fun G hG => h_loc_3150 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (is_term_eval_section T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, h_le_4280, h_le_7286, h_lt_1259, exh_100⟩ :=
    IntegralPrimeSums.exists_divisible_log_cutoff (Flat.half_support_integral (IntegralPrimeSums.triple_block_equiv y m)) hε h_lt_557 r
  obtain ⟨a, ha, h_arg_7732⟩ := hcov ν h_le_4280
  obtain ⟨i₀, -⟩ := h_arg_7732 C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (IndependentTriple V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [extend_label_at] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, h_arg_10601⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have h_loc_14326 : (1 : ℝ) ≤ ν := by exact_mod_cast h_le_7286
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (IndependentTriple V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast tuple_card_mul_le m
  obtain ⟨H, hH⟩ := IntegralPrimeSums.integer_weight_flat_prime_estimate (C.exists_homogeneous_substitution _ C.mem) hT h0 y hh hR hS hU hlt_103.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le exh_100
    (weighted_linear_combination_bound (C := K₀) (n₁ := IntegralPrimeSums.finite_fiber_weight satisfies_polynomial_system_1 Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) h_loc_14326 hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast h_lt_1259.trans ν.le_succ)
  refine auxiliary_parameter_inequality h_arg_10601 hM (by positivity) (by linarith) (by positivity) h_loc_14326 (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (half_support_integral_nonneg _)).trans (exh_100 ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.deriv_eq_sum_of_weighted_sum fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ integral_differential_family hT hθ)
      (by exact (tensor_comparison.tensor_comparison_component_sum a i₀).exists_residue_specialization.local_factor_congruence (ha i₀).2)
      (fun u => by rw [h_arg_10601]; exact norm_normalized_triple_block_le_one y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le h_loc_14326 hn₁))
      (IntegralPrimeSums.eval_weighted_derivative_section a h_lt_1259 fun s => t • IntegralPrimeSums.triple_block_equiv y m s) hS
      (fun G hG h_loc_23519 => ?_) hH)
  obtain ⟨i, hi⟩ := h_arg_7732 G ⟨hG, h_loc_23519⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.exists_homogeneous_substitution G hG _ t ht.le).symm.trans_le (G.toMonotoneTensorFunctional.valuation_le_section a _ i))

end Ari_102.FiniteConfigurations
