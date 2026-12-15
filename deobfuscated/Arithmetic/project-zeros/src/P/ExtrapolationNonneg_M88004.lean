module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

section Helpers

theorem extrapolation_nonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) :
    0 ≤ distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s u := by
  simp only [distance_sq_extrapolation_bound]; split_ifs <;> positivity

theorem extrapolation_le {η : ℝ} {ψ : ℕ → ℕ} {m : ℕ} (h : ∀ j, ψ j ≤ m) (s : ℕ) (u : ℝ) :
    distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s u ≤ m := by
  simp only [distance_sq_extrapolation_bound]; split_ifs
  · exact_mod_cast h _
  · positivity

theorem support_extrapolation {η β₀ : ℝ} (hη : 0 < η) {ψ : ℕ → ℕ} {s : ℕ}
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  simp only [distance_sq_extrapolation_bound] at h
  split_ifs at h with hs
  · have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h
    refine ⟨hs, ?_, ⟨_, hj⟩⟩
    have h1 : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.1 hc))
    have h2 : (u - s * η) / η < ⌊(u - s * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at h2
    linarith
  · exact absurd rfl h

theorem extrapolation_congr {η : ℝ} (hη : 0 < η) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / η⌋ = ⌊u' / η⌋) : distance_sq_extrapolation_bound η ψ s u = distance_sq_extrapolation_bound η ψ s u' := by
  have key : ∀ v : ℝ, distance_sq_extrapolation_bound η ψ s v =
      if (s : ℤ) ≤ ⌊v / η⌋ then ψ (⌊v / η⌋ - s).toNat else 0 := by
    intro v
    have h1 : ((s : ℝ) * η ≤ v) ↔ (s : ℤ) ≤ ⌊v / η⌋ := by
      rw [Int.le_floor, le_div_iff₀ hη, Int.cast_natCast]
    simp only [distance_sq_extrapolation_bound]
    by_cases wed_100 : (s : ℝ) * η ≤ v
    · simp only [wed_100, h1.1 wed_100, ite_true]
      congr 1
      rw [show (v - s * η) / η = v / η - s by field_simp, ← Int.floor_toNat, Int.floor_sub_natCast]
    · have h2 : ¬ ((s : ℤ) ≤ ⌊v / η⌋) := fun h' => wed_100 (h1.2 h')
      simp only [wed_100, h2, ite_false]
  rw [key u, key u', h]

theorem floor_div_eq_floor_floor_div (y : ℝ) {M : ℕ} (hM : 0 < M) : ⌊y / M⌋ = ⌊(⌊y⌋ : ℝ) / M⌋ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((⌊(⌊y⌋ : ℝ) / M⌋ : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) / M := Int.floor_le _
  have h2 : (⌊y⌋ : ℝ) / M < ⌊(⌊y⌋ : ℝ) / M⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  rw [le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hM'] at h2
  have h5 : ⌊y⌋ < (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast h2
  have abv_100 : ((⌊y⌋ : ℝ) + 1) ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * M := by
    exact_mod_cast (show ⌊y⌋ + 1 ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) by omega)
  rw [Int.floor_eq_iff, le_div_iff₀ hM', div_lt_iff₀ hM']
  constructor <;> linarith

theorem succ_eq_mul_of_floor_div_ne {M : ℕ} (hM : 0 < M) {k : ℤ} (h : ⌊(k : ℝ) / M⌋ ≠ ⌊((k : ℝ) + 1) / M⌋) :
    k + 1 = ⌊((k : ℝ) + 1) / M⌋ * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h_loc_5860 : (0 : ℤ) < M := by exact_mod_cast hM
  have a := Int.floor_le ((k : ℝ) / M)
  have b := Int.lt_floor_add_one ((k : ℝ) / M)
  have c := Int.floor_le (((k : ℝ) + 1) / M)
  have d := Int.lt_floor_add_one (((k : ℝ) + 1) / M)
  rw [le_div_iff₀ hM'] at a c
  rw [div_lt_iff₀ hM'] at b d
  have a' : ⌊(k : ℝ) / M⌋ * (M : ℤ) ≤ k := by exact_mod_cast a
  have b' : k < (⌊(k : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast b
  have c' : ⌊((k : ℝ) + 1) / M⌋ * (M : ℤ) ≤ k + 1 := by exact_mod_cast c
  have d' : k + 1 < (⌊((k : ℝ) + 1) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast d
  rcases lt_trichotomy ⌊(k : ℝ) / M⌋ ⌊((k : ℝ) + 1) / M⌋ with hl | hl | hl
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊(k : ℝ) / M⌋ + 1 ≤ ⌊((k : ℝ) + 1) / M⌋ by omega) h_loc_5860.le
    linarith
  · exact absurd hl h
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊((k : ℝ) + 1) / M⌋ + 1 ≤ ⌊(k : ℝ) / M⌋ by omega) h_loc_5860.le
    linarith

end Helpers

theorem group_profile_support_bounds (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (hx : 1 ≤ GeneratedFunctionAlgebra.x) (b : Fin GeneratedFunctionAlgebra.I) :
    (∀ τ u, 0 ≤ GeneratedFunctionAlgebra.ControlledFiberMap b τ u) ∧ (∀ τ u, GeneratedFunctionAlgebra.ControlledFiberMap b τ u ≤ GeneratedFunctionAlgebra.sc.n) ∧
      (∀ τ u, u < 0 ∨ Real.log GeneratedFunctionAlgebra.x ≤ u → GeneratedFunctionAlgebra.ControlledFiberMap b τ u = 0) ∧ (∀ τ, compatible_reduction_step R.exists_integral_tuple_of_valuation_bound (GeneratedFunctionAlgebra.ControlledFiberMap b τ)) ∧
      ∀ τ, prime_power_window_iterate_jump_1 R.exists_integral_tuple_of_valuation_bound (GeneratedFunctionAlgebra.ControlledFiberMap b τ) (-1) (⌈Real.log GeneratedFunctionAlgebra.x / R.exists_integral_tuple_of_valuation_bound⌉ + 1) ≤ GeneratedFunctionAlgebra.K + 2 := by
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have hM : 0 < R.M₀ := R.initial_bound_pos_1
  have hM' : (0 : ℝ) < R.M₀ := by exact_mod_cast hM
  have h_ne_zero_193 : ∀ τ u, GeneratedFunctionAlgebra.ControlledFiberMap b τ u = ∑ ν ∈ Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b),
      distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u := fun τ u => rfl
  have hpres : ∀ ν τ u, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≠ 0 →
      (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η ≤ u ∧ u < GeneratedFunctionAlgebra.start ν * GeneratedFunctionAlgebra.η + β₀ ∧ ∃ j, GeneratedFunctionAlgebra.ψ ν τ j ≠ 0 :=
    fun ν τ u h => support_extrapolation hη (GeneratedFunctionAlgebra.ψ_zero ν τ) h
  have hcong : ∀ τ u u', ⌊u / GeneratedFunctionAlgebra.η⌋ = ⌊u' / GeneratedFunctionAlgebra.η⌋ → GeneratedFunctionAlgebra.ControlledFiberMap b τ u = GeneratedFunctionAlgebra.ControlledFiberMap b τ u' := by
    intro τ u u' h
    rw [h_ne_zero_193, h_ne_zero_193]
    exact Finset.sum_congr rfl fun ν _ => extrapolation_congr hη _ _ h
  have h_cont_47 : R.exists_integral_tuple_of_valuation_bound = GeneratedFunctionAlgebra.η / R.M₀ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u
    rw [h_ne_zero_193]
    exact Finset.sum_nonneg fun ν _ => extrapolation_nonneg _ _ _ _
  · intro τ u
    rw [h_ne_zero_193]
    have hn : GeneratedFunctionAlgebra.x ≤ (GeneratedFunctionAlgebra.sc.n : ℝ) := by rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]; exact Nat.le_ceil _
    by_cases szp_100 : ∀ ν ∈ Finset.univ.filter (fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b),
        distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u = 0
    · rw [Finset.sum_eq_zero szp_100]; positivity
    · push Not at szp_100
      obtain ⟨finset_spec, h_lt_557, h0⟩ := szp_100
      rw [Finset.sum_eq_single_of_mem finset_spec h_lt_557]
      · calc _ ≤ (GeneratedFunctionAlgebra.num finset_spec : ℝ) := extrapolation_le (GeneratedFunctionAlgebra.psi_le_num finset_spec τ) _ _
          _ ≤ GeneratedFunctionAlgebra.x := GeneratedFunctionAlgebra.num_le finset_spec
          _ ≤ _ := hn
      · intro ν hν eva_108
        by_contra h1
        obtain ⟨a1, a2, a3⟩ := hpres ν τ u h1
        obtain ⟨evr_100, blm_100, def_100⟩ := hpres finset_spec τ u h0
        have hb : GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul finset_spec := by
          rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 h_lt_557).2]
        rcases GeneratedFunctionAlgebra.exists_uniform_weight_relation ν finset_spec eva_108 hb τ a3 def_100 with h | h <;> linarith
  · intro τ u hu
    rw [h_ne_zero_193]
    refine Finset.sum_eq_zero fun ν _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hpres ν τ u h
    have h0 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.start ν * GeneratedFunctionAlgebra.η := by positivity
    have h2 := GeneratedFunctionAlgebra.action_bound_le ν
    rcases hu with hu | hu <;> linarith
  · intro τ u
    apply hcong
    rw [h_cont_47]
    have e1 : u / GeneratedFunctionAlgebra.η = u / (GeneratedFunctionAlgebra.η / R.M₀) / R.M₀ := by field_simp
    have e2 : GeneratedFunctionAlgebra.η / R.M₀ * ⌊u / (GeneratedFunctionAlgebra.η / R.M₀)⌋ / GeneratedFunctionAlgebra.η = (⌊u / (GeneratedFunctionAlgebra.η / R.M₀)⌋ : ℝ) / R.M₀ := by
      field_simp
    rw [e1, e2]
    exact floor_div_eq_floor_floor_div _ hM
  · intro τ
    have wed_100 : Real.log GeneratedFunctionAlgebra.x / R.exists_integral_tuple_of_valuation_bound = ((GeneratedFunctionAlgebra.K * R.M₀ : ℕ) : ℝ) := by
      rw [h_cont_47, ← GeneratedFunctionAlgebra.canonical_order_change_frame]; push_cast; field_simp
    have he : ∀ t : ℝ, t * (GeneratedFunctionAlgebra.η / R.M₀) / GeneratedFunctionAlgebra.η = t / R.M₀ := fun t => by field_simp
    have h_loc_5860 : (0 : ℤ) < R.M₀ := by exact_mod_cast hM
    rw [prime_power_window_iterate_jump_1, wed_100, Int.ceil_natCast]
    have hlo_102 : ∀ k ∈ (Finset.Ico (-1 : ℤ) ((GeneratedFunctionAlgebra.K * R.M₀ : ℕ) + 1)).filter
        (fun k : ℤ => GeneratedFunctionAlgebra.ControlledFiberMap b τ (k * R.exists_integral_tuple_of_valuation_bound) ≠ GeneratedFunctionAlgebra.ControlledFiberMap b τ ((k + 1) * R.exists_integral_tuple_of_valuation_bound)),
        k + 1 = ⌊((k : ℝ) + 1) / R.M₀⌋ * R.M₀ := by
      intro k hk
      apply succ_eq_mul_of_floor_div_ne hM
      intro h
      apply (Finset.mem_filter.1 hk).2
      apply hcong
      rw [h_cont_47, he, he]
      exact h
    calc _ ≤ (Finset.Icc (0 : ℤ) (GeneratedFunctionAlgebra.K + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun k : ℤ => ⌊((k : ℝ) + 1) / R.M₀⌋)
          · intro k hk
            have h1 := hlo_102 k hk
            have h2 := (Finset.mem_filter.1 hk).1
            rw [Finset.mem_Ico] at h2
            push_cast at h2
            simp only [Finset.mem_coe, Finset.mem_Icc]
            constructor
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show ⌊((k : ℝ) + 1) / R.M₀⌋ ≤ -1 by omega) h_loc_5860.le
              linarith
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show (GeneratedFunctionAlgebra.K : ℤ) + 2 ≤ ⌊((k : ℝ) + 1) / R.M₀⌋ by omega) h_loc_5860.le
              linarith
          · intro k hk k' hk' lie_bracket_eq_zero_of_ne
            have h1 := hlo_102 k hk
            have h2 := hlo_102 k' hk'
            simp only at lie_bracket_eq_zero_of_ne
            rw [lie_bracket_eq_zero_of_ne] at h1
            linarith
      _ = GeneratedFunctionAlgebra.K + 2 := by rw [Int.card_Icc]; omega

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
