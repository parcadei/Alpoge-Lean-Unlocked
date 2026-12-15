module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856
public import P.PeriodSeriesRelation_M86277

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      (∀ p : R.supp, ∀ b : Fin GeneratedFunctionAlgebra.I,
        (R.L' p).GaloisCountingBounds GeneratedFunctionAlgebra.a₀ (fun k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} => R.S k.1) GeneratedFunctionAlgebra.sc.n ⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun GeneratedFunctionAlgebra R hx p b => ?_⟩
  have h_le_3716 : 8 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
  have number_field_polynomial_4 : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have h_le_900 := GeneratedFunctionAlgebra.scale_eq_4
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.initial_bound_pos_1
  have complex_coordinates : 0 < R.exists_integral_tuple_of_valuation_bound := div_pos hη (by linarith)
  have h_le_5768 : R.exists_integral_tuple_of_valuation_bound ≤ GeneratedFunctionAlgebra.η := div_le_self hη.le hM
  have h_le_6356 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by linarith
  have h_le_6808 : GeneratedFunctionAlgebra.x ≤ (R.q₀ : ℝ) := by
    have h1 : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 number_field_polynomial_4
    exact h1.trans R.generator_pow_le_threshold
  have tan_101 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have h_loc_23286 : Real.log GeneratedFunctionAlgebra.x ≤ R.section_induced_morphism := Real.log_le_log hx0 h_le_6808
  have hL2 : 2 ≤ R.section_induced_morphism := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T ^ c := one_le_pow₀ (by linarith [GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power])
  have hh : 1 ≤ GeneratedFunctionAlgebra.h := hT.trans GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := mul_pos (by linarith) hx0
  have hn : GeneratedFunctionAlgebra.x ≤ (GeneratedFunctionAlgebra.sc.n : ℝ) := by rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≠ 0 →
      (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η ≤ u ∧ u < GeneratedFunctionAlgebra.start ν * GeneratedFunctionAlgebra.η + β₀ ∧ ∃ j, GeneratedFunctionAlgebra.ψ ν τ j ≠ 0 :=
    fun ν τ u h => FiniteFamilies_1.interval_of_weight_ne_zero hη (fun j hj => GeneratedFunctionAlgebra.ψ_zero ν τ j hj) h
  have h_loc_22489 : ∀ ν τ u, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log GeneratedFunctionAlgebra.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := GeneratedFunctionAlgebra.action_bound_le ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν' →
      distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≠ 0 →
      distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν' τ j : ℝ)) (GeneratedFunctionAlgebra.start ν') u ≠ 0 → False := by
    intro ν ν' τ u eva_108 hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨h_loc_21736, h2', h_loc_24669⟩ := hnm ν' τ u h'
    rcases GeneratedFunctionAlgebra.exists_uniform_weight_relation ν ν' eva_108 hb τ h3 h_loc_24669 with hc | hc <;> linarith
  have h_le_5911 : ∀ b' τ u, 0 ≤ GeneratedFunctionAlgebra.ControlledFiberMap b' τ u := by
    intro b' τ u; unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
    exact Finset.sum_nonneg fun ν _ => FiniteFamilies_1.scale_expression_nonneg _ _ _ _
  have h_exists_203 : ∀ b' τ u, ∃ m : ℕ, GeneratedFunctionAlgebra.ControlledFiberMap b' τ u = m := by
    intro b' τ u; unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => FiniteFamilies_1.exists_nat_distance _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have h_le_4877 : ∀ b' τ u, GeneratedFunctionAlgebra.ControlledFiberMap b' τ u ≤ GeneratedFunctionAlgebra.sc.n := by
    intro b' τ u; unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
    by_cases h : ∃ ν, GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b' ∧ distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≠ 0
    · obtain ⟨ν, h_loc_16993, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [h_loc_16993]) ?_]
      · have := GeneratedFunctionAlgebra.num_le ν
        exact (FiniteFamilies_1.extrapolation_le_uniform_bound (M := GeneratedFunctionAlgebra.num ν) (fun j => GeneratedFunctionAlgebra.psi_le_num ν τ j) u).trans (by linarith)
      · intro ν' hν' eva_108; by_contra hc
        exact hnd ν' ν τ u eva_108 ((Finset.mem_filter.1 hν').2.trans h_loc_16993.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have h_loc_20558 : ∀ b' (i : ℕ) τ u, localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b') i τ u ≠ 0 →
      R.section_induced_morphism ≤ u ∧ u < 2 * R.section_induced_morphism := by
    intro b' i τ u h
    have hp : generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b') τ u ≠ 0 := by
      unfold localized_function_piece at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (degree_comparison_eq_zero complex_coordinates τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (degree_comparison_eq_zero complex_coordinates τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b') i τ u = 0 ∨
      localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b') i τ u = generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b') τ u := by
    intro b' i τ u; unfold localized_function_piece; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact FiniteFamilies_1.scale_expression_nonneg _ _ _ _
    | inr bi =>
      show 0 ≤ localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact degree_comparison_nonneg (h_le_4877 bi.1) τ u
  have h_exists_86 : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact FiniteFamilies_1.exists_nat_distance _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact generic_point_degree_nat (h_le_5911 bi.1) (h_le_4877 bi.1) (h_exists_203 bi.1) τ u
  have h_le_7875 : ∀ k τ u, R.S k τ u ≤ GeneratedFunctionAlgebra.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := GeneratedFunctionAlgebra.num_le ν
      exact (FiniteFamilies_1.extrapolation_le_uniform_bound (M := GeneratedFunctionAlgebra.num ν) (fun j => GeneratedFunctionAlgebra.psi_le_num ν τ j) u).trans (by linarith)
    | inr bi =>
      show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u ≤ GeneratedFunctionAlgebra.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact degree_comparison_le (h_le_5911 bi.1) τ u
  have h_le_7220 : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.section_induced_morphism := by
    intro k τ u h; cases k with
    | inl ν => have := h_loc_22489 ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := h_loc_20558 bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have h_loc_5601 : ∀ k k' τ u, R.differential_coordinate_index k = R.differential_coordinate_index k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb eva_108
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => eva_108 (by rw [e])) hb h h'
      | inr bi' => have := h_loc_22489 ν τ u h; have := (h_loc_20558 bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := h_loc_22489 ν' τ u h'; have := (h_loc_20558 bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨evr_100, i⟩ := bi; obtain ⟨blm_100, i'⟩ := bi'
        have hb' : evr_100 = blm_100 := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => eva_108 (by rw [Fin.ext e])
        rcases localized_pieces_disjoint (η' := R.exists_integral_tuple_of_valuation_bound) (L := R.section_induced_morphism) (n := GeneratedFunctionAlgebra.sc.n) (F := GeneratedFunctionAlgebra.ControlledFiberMap evr_100) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { initial_coeff_pos := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => h_exists_86 k.1 τ u
      sum_le := ?_
      disjoint_span_image_1 := fun k k' τ u eva_108 => h_loc_5601 k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => eva_108 (Subtype.ext e))
      exists_group_factorization := ?_
      supp := ?_
      exists_uniform_witnesses := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨com_109, matrix_comparison_of_local_data⟩ := h
      rw [Finset.sum_eq_single com_109 (fun k _ eva_108 => (h_loc_5601 k.1 com_109.1 τ u (k.2.trans com_109.2.symm)
        (fun e => eva_108 (Subtype.ext e))).resolve_right matrix_comparison_of_local_data) (by simp)]
      exact h_le_7875 com_109.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have exc_100 : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨GeneratedFunctionAlgebra.start ν * GeneratedFunctionAlgebra.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.beta_le_one_tenth
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, h_le_5096⟩ := integrability_cutoff_bounds complex_coordinates h_le_6356
      refine ⟨(((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ)) * R.exists_integral_tuple_of_valuation_bound,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ)) * R.exists_integral_tuple_of_valuation_bound ∨
          (((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ)) * R.exists_integral_tuple_of_valuation_bound ≤ u →
          localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u = 0 := fun wed_100 =>
        localized_eq_zero_outside complex_coordinates h_le_6356 _ τ (by exact_mod_cast wed_100)
      have h' : ¬ _ := fun wed_100 => h (hz wed_100)
      push Not at h'
      have local_valuation_transfer_of_variable_family : (((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ)) * R.exists_integral_tuple_of_valuation_bound =
          (((⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ)) * R.exists_integral_tuple_of_valuation_bound +
            R.exists_integral_tuple_of_valuation_bound * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := h_le_7220 k τ u h
    have hβ : (R.L' p).g.β = R.β := R.place_beta_eq p.1 p.2
    have h3 : Real.exp (3 * R.section_induced_morphism) = (R.q₀ : ℝ) ^ 3 := by
      unfold AuxiliaryParameterBounds.section_induced_morphism
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log tan_101]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / _ < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.height_mul_le_exp p.1 p.2
      have h_le_3549 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc GeneratedFunctionAlgebra.a₀ * Real.exp (-u) ≤ GeneratedFunctionAlgebra.a₀ := mul_le_of_le_one_right ha₀.le h_le_3549
        _ ≤ _ := by
          show GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).preserves_product_and_polynomial - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).first_index_le, R.place_beta_eq p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / GeneratedFunctionAlgebra.η⌉₊ with hm
    have h_loc_5414 : β₀ ≤ m * GeneratedFunctionAlgebra.η := by
      have := Nat.le_ceil (β₀ / GeneratedFunctionAlgebra.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((GeneratedFunctionAlgebra.start ν : ℝ) + j) * GeneratedFunctionAlgebra.η)) with hD
    set rel_101 : Finset ℤ := ((Finset.range (R.exists_denominator_dual_derivation_basis + 2)).image
        (fun j : ℕ => ⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ + (j : ℤ) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℤ))) ∪ {⌊2 * R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌋} ∪
      D.biUnion (fun d => {⌊(d + R.section_induced_morphism) / R.exists_integral_tuple_of_valuation_bound⌋ - 1, ⌊(d + R.section_induced_morphism) / R.exists_integral_tuple_of_valuation_bound⌋, ⌊(d + R.section_induced_morphism) / R.exists_integral_tuple_of_valuation_bound⌋ + 1})
      with analytic_condition_12
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → GeneratedFunctionAlgebra.ControlledFiberMap b τ v = GeneratedFunctionAlgebra.ControlledFiberMap b τ v' := by
      intro v v' h_loc_23247 hd
      unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
      refine Finset.sum_congr rfl fun ν hν =>
        FiniteFamilies_1.distance_eq_of_avoids_grid hη m h_loc_5414 (fun j hj => GeneratedFunctionAlgebra.ψ_zero ν τ j hj) h_loc_23247 fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ rel_101.image (fun z : ℤ => (z : ℝ) * R.exists_integral_tuple_of_valuation_bound), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' h_loc_23247 hs
      have h_loc_15195 : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ rel_101, (z : ℝ) * R.exists_integral_tuple_of_valuation_bound < v ∨ v' < z * R.exists_integral_tuple_of_valuation_bound := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b := hk
        refine FiniteFamilies_1.distance_eq_of_avoids_grid hη m h_loc_5414 (fun j hj => GeneratedFunctionAlgebra.ψ_zero ν τ j hj) h_loc_23247 fun j hj => h_loc_15195 _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨evr_100, i⟩ := bi
        have hb1 : evr_100 = b := hk
        subst evr_100
        obtain ⟨hW, -⟩ := integrability_cutoff_bounds complex_coordinates h_le_6356
        have h_loc_23649 : (0 : ℤ) < (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℤ) := by exact_mod_cast hW
        have h_mem_676 : (i : ℕ) < R.exists_denominator_dual_derivation_basis := i.2
        show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) i τ v = localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) i τ v'
        rw [FiniteFamilies_1.localized_eq_floor_index, FiniteFamilies_1.localized_eq_floor_index]
        refine FiniteFamilies_1.floor_eq_of_adjacent_eq complex_coordinates _ h_loc_23247 fun z hz hz' => ?_
        obtain ⟨coordinate_height_bound_one, hz2⟩ := FiniteFamilies_1.grid_boundary_mem_interval complex_coordinates hz hz'
        have hnot : z + 1 ∉ rel_101 := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.exists_denominator_dual_derivation_basis + 2 → ⌈R.section_induced_morphism / R.exists_integral_tuple_of_valuation_bound⌉ + (j : ℤ) * (integrability_cutoff R.exists_integral_tuple_of_valuation_bound : ℤ) ∈ rel_101 :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.exists_integral_tuple_of_valuation_bound - R.section_induced_morphism ∨ ((z : ℝ) + 2) * R.exists_integral_tuple_of_valuation_bound - R.section_induced_morphism < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.section_induced_morphism) / R.exists_integral_tuple_of_valuation_bound⌋ := Int.le_floor.2 (by rw [le_div_iff₀ complex_coordinates]; linarith)
          have intertwine_transformed_operator : ⌊(d + R.section_induced_morphism) / R.exists_integral_tuple_of_valuation_bound⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ complex_coordinates]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have dimension_eq : GeneratedFunctionAlgebra.ControlledFiberMap b τ ((z : ℝ) * R.exists_integral_tuple_of_valuation_bound - R.section_induced_morphism) = GeneratedFunctionAlgebra.ControlledFiberMap b τ (((z : ℝ) + 1) * R.exists_integral_tuple_of_valuation_bound - R.section_induced_morphism) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have dimension_eq_1 : GeneratedFunctionAlgebra.ControlledFiberMap b τ (((z : ℝ) + 1) * R.exists_integral_tuple_of_valuation_bound - R.section_induced_morphism) =
            GeneratedFunctionAlgebra.ControlledFiberMap b τ (((z : ℝ) + 2) * R.exists_integral_tuple_of_valuation_bound - R.section_induced_morphism) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine FiniteFamilies_1.localized_piece_eq_of_not_boundary complex_coordinates h_loc_23649 ?_ ?_ ?_ ?_ dimension_eq dimension_eq_1
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ rel_101.image (fun z : ℤ => (z : ℝ) * R.exists_integral_tuple_of_valuation_bound), ?_, ?_⟩
    · have h_loc_1476 : (D.card : ℝ) ≤ GeneratedFunctionAlgebra.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := GeneratedFunctionAlgebra.fiber_card_le_1 b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ GeneratedFunctionAlgebra.x * (m + 1) := by push_cast; gcongr
      have h_le_2348 : rel_101.card ≤ (R.exists_denominator_dual_derivation_basis + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have aev_102 : (D ∪ rel_101.image (fun z : ℤ => (z : ℝ) * R.exists_integral_tuple_of_valuation_bound)).card ≤ D.card + rel_101.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have h_loc_1940 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * GeneratedFunctionAlgebra.x := by
        have h1 : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 3 * R.section_induced_morphism := integrable_scale_le_three_mul complex_coordinates h_le_6356 hL2
        have h2 : R.section_induced_morphism ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x := by
          unfold AuxiliaryParameterBounds.section_induced_morphism
          have hq := R.modulus_le_two_mul_pow
          calc Real.log R.q₀ ≤ Real.log (2 * GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log tan_101 hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 h_loc_1940
        linarith
      have hcard : ((D ∪ rel_101.image (fun z : ℤ => (z : ℝ) * R.exists_integral_tuple_of_valuation_bound)).card : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (a + 3) :=
        (Nat.cast_le.2 aev_102).trans (FiniteFamilies_1.period_series_relation hx1 hxC h_loc_1940 ha R.beta_initial_pos R.beta_le_one_tenth GeneratedFunctionAlgebra.log_bound_6 hη h_loc_1476 hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end ExtendedRiemannHypothesis_1.GaloisAction_2
