module
public import P.LocalComponentLifting_M51577
public import P.RationalUltrascale_M24752
public import P.PairedIntegralsEqDiagonal_M44762
public import P.FiniteWeightedFiberBound_M01786
public import P.DistResidueMapLe_M30227
public import P.SiegelUniformizationCoordinate_M48199
public import P.LogarithmicGrowthEstimate_M24400

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

theorem base_change_weight_bound {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (h_mem_195 : w.BaseChangeCompatibility sc.ω S sc.n s q B e') (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, nonnegative_function_family_bound sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.subspace_comparison (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ local_component_lifting S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (lie_bracket_eq_zero_of_ne : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T)
    (X : ∀ α, characteristic_locus → ZMod (q α)) (hX : siegel_uniformization_1 (fun o α => X α o)) :
    w.WeightedFiberEstimate (w.invariant_approximation_element J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have h_le_1119 : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have he1 : sc.e ≤ 1 / 100 := h_loc_6344.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_loc_6344 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have h_loc_18399 : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.cubic_splitting_bound
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.tau_eq_1
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have h_loc_2770 : ∀ α, siegel_uniformization_1 (X α) := siegel_uniformization_coordinate_3 hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfm, hfy⟩ := h_mem_195 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (eq_zero_of_rat_mul_integral P)) hfm
  obtain ⟨h_loc_15095, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) le_rfl h_le_1119
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_loc_2770 α)) (fun α _ => (J α).approx _ (h_loc_2770 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (logarithmic_growth_estimate_1 hG he0 he1 hN1 h_loc_18399 sc.bound_trans_eq)
  simp only [one_smul] at h_loc_15095 hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have coordinate_height_bound_one : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P₀ hP₀
    have exh_100 : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := indexed_polynomial_family_parameter_condition.weighted_exception_bound sc.ω eq_zero_of_rat_mul_integral (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (h_loc_2770 α))
  have h_loc_21951 : sc.ω.hol_101 (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.A.map_105 P y) (w.A.map_105 P (w.invariant_approximation_element J X)) ≤ η := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, h_loc_15201⟩, h_loc_21733⟩
    have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h_mem_1963 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      have h2 := (J α).hat
      linarith
    have tan_101 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := h_mem_1963 α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [tan_101 α, sc.tau_pos]
      exact_mod_cast h'
    obtain ⟨E, h_loc_22855, h_arg_6789⟩ := uniform_coordinates_at_good_prime hX (m := (P : ℕ) ^ sc.n) hm
    have h_mem_1119 : ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X α)) o) ≤ sc.τ := fun α => by
      refine (h_arg_6789 α).trans ?_
      rw [div_le_iff₀ (tan_101 α)]
      push_cast
      nlinarith [h_mem_1963 α, sc.tau_pos, tan_101 α]
    have h_loc_16300 : prime_power_residue_condition_1 (local_component_lifting S) E (fun α => exists_uniform_adjoint_residual_bound (X α)) := ⟨h_loc_22855, fun α => (h_mem_1119 α).trans hτ⟩
    have hIs : ∀ α, modular_event_bound sc.τ (E α) (exists_uniform_adjoint_residual_bound (X α)) := fun α => ⟨siegel_uniformization_coordinate_3 h_loc_22855 α, h_mem_1119 α⟩
    have h1 : dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) ≤ f P := hfy P hP E h_loc_16300
    have h2 : dist (w.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) (w.homogeneous_mem_span_of_degree_gt P sc.n a E) ≤ r₁ := by
      have hsq := w.uniform_residue_distance_bound h_le_1176 (hst P hP) (fun α => (J α).concatenate_intervals) h_loc_22855
      have hdist : dist (w.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) (w.homogeneous_mem_span_of_degree_gt P sc.n a E) =
          Real.sqrt (∑ α, Cone.subspace_comparison (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.subspace_comparison (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.subspace_comparison (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.subspace_comparison_le_mul_log _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.homogeneous_mem_span_of_degree_gt P sc.n a E) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α))) ≤ N * sc.e := by
      calc dist (w.homogeneous_mem_span_of_degree_gt P sc.n a E) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.con_100 P sc.n (a α) (E α)) (w.A.map_105 P ((J α).Y (X α))) :=
            dist_finset_sum_le_sum_dist_1 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [dist_comm]; exact h_loc_15201 α (Finset.mem_univ α) (E α) (hIs α)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α))) (w.A.map_105 P (w.invariant_approximation_element J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact h_loc_21733
    calc dist (w.A.map_105 P y) (w.A.map_105 P (w.invariant_approximation_element J X))
        ≤ dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) + dist (w.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) (w.homogeneous_mem_span_of_degree_gt P sc.n a E) +
            dist (w.homogeneous_mem_span_of_degree_gt P sc.n a E) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α))) +
            dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α))) (w.A.map_105 P (w.invariant_approximation_element J X)) := by
          linarith [dist_triangle4 (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) (w.homogeneous_mem_span_of_degree_gt P sc.n a E)
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α))),
            dist_triangle (w.A.map_105 P y) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α)))
              (w.A.map_105 P (w.invariant_approximation_element J X))]
      _ ≤ η := by rw [hη]; linarith
  have h_loc_16616 : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_2946 : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h_loc_19293 := combined_log_error_le hG he0 he1 hN1 h_loc_18399 sc.bound_trans_eq hB
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (B + (N * sc.G + 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e)) +
        2000 * (2 * (N * (sc.G + 2)) + 1) * (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [h_loc_16616]; linarith
  have hx : w.WeightedFiberEstimate y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have root_relations : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by nlinarith
  have h_loc_12091 : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.weighted_fiber_comparison hx h_loc_15095 (by positivity) root_relations h_loc_12091 hK sc.ω h_loc_21951 hε
  have h_loc_12107 : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_loc_12107] at key
  have h_lt_997 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.invariant_approximation_element J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.invariant_approximation_element J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have h_le_7522 : sc.e ≤ N * sc.e := by nlinarith
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        add_linear_error_le_sqrt h_lt_997 (min_le_left _ _) (min_le_right _ _) hN1 coordinate_height_bound_one he0 he1 hNe he'0 lie_bracket_eq_zero_of_ne

end FlatUltrafilterModel

end com_125
