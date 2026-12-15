module
public import P.SqrtLePrimeMeasureBound_M37473
import P.ScaleRadiusOneIff_M73340
import P.DistNormalizeLeOfZero_M88122
public import P.AffineRelationSystem_M06503
public import P.EventuallyExistsRatCombination_M97765
public import P.DistNormalizedEqAbsShift_M98400

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Lift
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
section Data
variable {K : Type} [Field K] {M : Fin_101.{0} K}
variable {hc : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ}
end Data
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v))
end Exact
theorem _root_.w_arith.ResidueBasisLifts.prime_parameter_ge_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_le_scale 7 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s blo_104 p
  exact_mod_cast (blo_104.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.w_arith.ResidueBasisLifts.uniform_box_prime_estimate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 8 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ isi_100 w ≤ ∑ v, isi_100 (y v) + 6 ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.map_105 p.1 w) (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) yb 6) ≤
          ∑ v, dist (A.map_105 p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_tuple_exception_bound hA h₀ (c + 2) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.prime_parameter_ge_seven h₀,
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 18 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter (6 + 6 * C) (w_arith.ResidueBasisLifts.six_add_six_mul_le_threshold C),
    w_arith.ResidueBasisLifts.eventually_le_scale 3 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_pos_and_antitone]
    with s fib place_mul_norm_pow_le_one hl h_loc_11375 blo_104 ⟨_, _, _, anti⟩ y R D hy hR hD
  clear h_loc_7519
  have local_pair_relation : 0 ≤ R := (matrix_norm_nonneg _).trans ((hy 0).range.exists_uniform_weight_power_bound A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_loc_24355 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one local_pair_relation]
  choose z fin relation_term_weight ht mab_100 mean using fun v => (hy v).modular_transition hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ := fun v => scale_radius_one_iff.1 (relation_term_weight v)
  obtain ⟨range, h_arg_3892, h_arg_6889⟩ := exceptional_fiber_le_sum_local_weights int fin
  have arithmetic_compatibility_of_three_comparisons := tuple_bound_eq_three_mul int fin
  have h_loc_197 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_le_7400 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h_mem_58 := exceptional_fiber_le_sum_divisors hA int fin (one_le_pow₀ (by linarith)) h_loc_197
  set E := integral_tuple_of_bounds z ρ int fin
  have h_loc_21451 : |(E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))).mul_volume_ball_le_lintegral_of_circle_average| ≤ 6 := by
    rw [h_arg_3892]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.exists_maximal_ideal_of_valuation hA (DenseRationalPlaceSystem.weight_parity_transform E.toData_1 fin (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h_mem_58.trans (add_le_add h_le_7400 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass _).trans (h_arg_6889.trans ?_)
    have : ∀ v, isi_100 (z v) ≤ isi_100 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, mab_100 v, show isi_100 (z v) = dist (z v) 0 from rfl,
        show isi_100 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have exists_nonzero_power_sum : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [arithmetic_compatibility_of_three_comparisons, show E.H = 3 from rfl]
      push_cast at h_loc_197 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_le_7400.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) blo_104 3])
    refine (fib E (by rw [arithmetic_compatibility_of_three_comparisons]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, h_ne_zero_723, e⟩ := exists_specialization_with_polynomial_criterion p.1 (place_mul_norm_pow_le_one p) int fin
    have h₁ : dist (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))).exists_maximal_ideal_of_valuation) (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1)))) ≤ 6 :=
      (dist_map_to_residue_field_le _ _ _).trans ((dist_normalized_eq_abs_shift (L := A.M.Sub Unit) A.mass _).trans_le h_loc_21451)
    have h₂ := (hp E' red (6, 1) h_ne_zero_723).trans (anti (Nat.zero_le _))
    have h₃ := dist_interpolate_int_le_sum p.1 (int_cast_injective_of_seven_le (place_mul_norm_pow_le_one p)) (fun v => A.map_105 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.map_105 p.1 (z v)) (yb v) ≤ 2 + dist (A.map_105 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.map_105 p.1 (y v)) _).trans (by linarith [dist_map_to_residue_field_le p.1 (z v) (y v), mab_100 v])
    rw [e, Sc.inu_100, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end Ari_102.PrimeLocalAnalysis.Lift
