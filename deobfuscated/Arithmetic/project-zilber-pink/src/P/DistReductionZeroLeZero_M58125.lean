module
public import P.UniformBoundOfGeneratedAlgebra_M34049

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

theorem scale_polynomial_bounds {S T n AnalyticParametrization : ℝ} (hS : 100 ≤ S) (adj_101 : 0 ≤ T) (hT : T ≤ S ^ 2) (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ S)
    (hBs : AnalyticParametrization ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ AnalyticParametrization + n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have exh_100 : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h3 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ S ^ 3 := by gcongr
  have h4 : S ^ 2 ≤ S ^ 4 := by
    have e : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    rw [e]
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have h7 : 10 ^ 6 * S ^ 4 ≤ S ^ 7 := by
    have e : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have exists_square_parameter_configuration : n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hle_124) hS0.le
    exact mul_le_mul (by linarith) exh_100 hle_124 (by positivity)
  have h_loc_5615 : AnalyticParametrization ≤ S ^ 2 := by
    calc AnalyticParametrization ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) = 7 * 10 ^ 4 * S ^ 4 + 14 * 10 ^ 4 * S ^ 2 := by ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at exists_square_parameter_configuration
  refine ⟨by linarith, by linarith, by linarith⟩

theorem dist_reduction_zero_le_zero (P : Nat.Primes) : dist (A.map_105 P 0) 0 ≤ 0 := by
  show isi_100 (A.map_105 P 0) ≤ 0
  rw [DenseRationalPlaceSystem.integrality_test_map_residue, prime_local_map_zero]

theorem rational_box_bound_of_small_error (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (h_le_1458 : N * δ ≤ 1)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (polynomial_relation_iff : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ w, IsRat d w (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
      dist w (PrimeLocalAnalysis.large_parameter_bound_add u j) ≤ j * δ ∧
      ω.hol_101 (j * δ) fun P => dist (A.map_105 P w) (PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 ≤ δ := le_trans (by positivity) hδ
  have hlo_118 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.nonneg_of_filtration_level (paired_integrals_unit A)
  have adj_101 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => hlo_118 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.exists_bounded_local_ideal_expansion hA
    · simp [PrimeLocalAnalysis.large_parameter_bound_add]
    · simpa [PrimeLocalAnalysis.large_parameter_bound_add] using
        indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω (Q := fun P => dist (A.map_105 P 0) 0 ≤ 0) fun P _ => dist_reduction_zero_le_zero P
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hd, hm⟩ := ih (by omega)
    have h_le_4657 : j < N := by omega
    have h_mem_2158 : (j : ℝ) ≤ S := le_trans (by exact_mod_cast h_le_4657.le) hN
    have h_lt_1156 : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) prime_bound_le) h_le_1458
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => hlo_118 i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have h_loc_14337 := hlo_118 j h_le_4657
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans h_le_4657)
      simpa using this
    obtain ⟨analytic_condition_12, pol_110, h_loc_20404⟩ := scale_polynomial_bounds hS adj_101 polynomial_relation_iff (Nat.cast_nonneg j) h_mem_2158 hBs
    have h_loc_544 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => hlo_118 i ((Finset.mem_range.1 hi).trans h_le_4657)
    obtain ⟨w', hw', hd', hm'⟩ := uniform_bound_of_generated_algebra hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j h_le_4657]) h_loc_20404 (by linarith [hB j h_le_4657]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hw (hu j h_le_4657)
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 ^ 4 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (PrimeLocalAnalysis.large_parameter_bound_add u (j + 1)) ≤ dist w' (w ⊞₂ u j) + dist (w ⊞₂ u j) (PrimeLocalAnalysis.large_parameter_bound_add u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist w (PrimeLocalAnalysis.large_parameter_bound_add u j) + dist (u j) (u j)) := add_le_add hd' (dist_translate_scaled_sum _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (A.map_105 P w') (PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) (j + 1))
          ≤ dist (A.map_105 P w') (A.map_105 P w ⊞₂ A.map_105 P (u j)) +
            dist (A.map_105 P w ⊞₂ A.map_105 P (u j)) (PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) j ⊞₂ A.map_105 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (A.map_105 P w) (PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) j) +
            dist (A.map_105 P (u j)) (A.map_105 P (u j))) := add_le_add hP.2.1 (dist_translate_scaled_sum _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem list_length_scale_estimate (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → A.M.F} {R B : σ → ℝ} (polynomial_relation_iff : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ w, IsRat d w ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
        dist w ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.hol_101 (l.length * δ) fun P =>
          dist (A.map_105 P w) ((l.map fun i => A.map_105 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 ≤ δ := le_trans (by positivity) hδ
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.exists_bounded_local_ideal_expansion hA
    · simp
    · simpa using
        indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω (Q := fun P => dist (A.map_105 P 0) 0 ≤ 0) fun P _ => dist_reduction_zero_le_zero P
  | cons a l ih =>
    intro hlen h_le_3242 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen h_le_3242 hsum ⊢
    push_cast at hlen h_le_3242 ⊢
    obtain ⟨hua, h_loc_13567, h_le_6021⟩ := hl a (List.mem_cons_self ..)
    have h_le_848 : 0 ≤ R a := hua.range.nonneg_of_filtration_level (paired_integrals_unit A)
    have hl' : ∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have h_loc_21765 : (l.length : ℝ) ≤ S := by linarith
    have h_loc_5863 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨w, hw, hd, hm⟩ := ih h_loc_21765 h_loc_5863 hl' (by linarith)
    have h_le_6551 : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.nonneg_of_filtration_level (paired_integrals_unit A)
    have adj_101 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨analytic_condition_12, pol_110, h_loc_20404⟩ := scale_polynomial_bounds hS adj_101 polynomial_relation_iff (Nat.cast_nonneg _) h_loc_21765 hBs
    have h_le_4961 : 0 ≤ (l.map R).sum + l.length * δ := hw.range.nonneg_of_filtration_level (paired_integrals_unit A)
    obtain ⟨w', hw', hd', hm'⟩ := uniform_bound_of_generated_algebra hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) h_loc_20404
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hw
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 ^ 4 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist w' (u a ⊞₂ w) + dist (u a ⊞₂ w) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist w ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_translate_scaled_sum _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (A.map_105 P w') (A.map_105 P (u a) ⊞₂ (l.map fun i => A.map_105 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (A.map_105 P w') (A.map_105 P (u a) ⊞₂ A.map_105 P w) +
            dist (A.map_105 P (u a) ⊞₂ A.map_105 P w)
              (A.map_105 P (u a) ⊞₂ (l.map fun i => A.map_105 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (A.map_105 P (u a)) (A.map_105 P (u a)) +
            dist (A.map_105 P w) ((l.map fun i => A.map_105 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_translate_scaled_sum _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem rational_box_variable_bound (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 2 * 10 ^ 5 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist w (PrimeLocalAnalysis.large_parameter_bound_add u N) ≤ δ ∧
      ω.hol_101 δ fun P => dist (A.map_105 P w) (PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hlo_118 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.nonneg_of_filtration_level (paired_integrals_unit A)
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_loc_2888 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with lie_103 | lie_103
  · subst lie_103
    refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by simp; linarith) (by simp), by simp [PrimeLocalAnalysis.large_parameter_bound_add]; linarith, ?_⟩
    exact indexed_polynomial_family_parameter_condition.hol_101.mono ω
      (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω (Q := fun P => dist (A.map_105 P 0) 0 ≤ 0) fun P _ => dist_reduction_zero_le_zero P) prime_bound_le.le
      fun P _ h => show dist (A.map_105 P 0) 0 ≤ δ by linarith
  · have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast lie_103
    have h_loc_17525 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   h_loc_2888
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ prime_bound_le.le hδ h_le_1119 hN
    have h_le_4987 : δ / N ≤ 1 := le_trans (div_le_self prime_bound_le.le (Nat.one_le_cast.2 lie_103)) hδ₁
    have h_le_1458 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := rational_box_bound_of_small_error hA ω hS h_loc_17525 h_le_4987 hN (by rw [h_le_1458]; exact hδ₁) hu hR hB
      le_rfl hTS hΛ N le_rfl
    rw [h_le_1458] at hd hm
    refine ⟨w, hw.mono (by rw [h_le_1458]) ?_, hd, hm⟩
    have h_loc_544 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => hlo_118 i (Finset.mem_range.1 hi)
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ Finset.range N, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ Finset.range N, R i + 1) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_le_1119.le hle_124)
    nlinarith

theorem simultaneous_rational_approximation (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → A.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, IsRat d (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 2 * 10 ^ 5 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist w (prime_power_fiber_scaling_finset_sum s u) ≤ δ ∧ ω.hol_101 δ fun P => dist (A.map_105 P w) (prime_power_fiber_scaling_finset_sum s fun i => A.map_105 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hlo_118 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.nonneg_of_filtration_level (paired_integrals_unit A)
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_loc_2888 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have h_lt_54 : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hc0 | hc0
  · have lie_weight_generator : s = ∅ := Finset.card_eq_zero.1 hc0
    subst lie_weight_generator
    refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by simp; linarith) (by simp), by simp [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum]; linarith, ?_⟩
    exact indexed_polynomial_family_parameter_condition.hol_101.mono ω
      (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω (Q := fun P => dist (A.map_105 P 0) 0 ≤ 0) fun P _ => dist_reduction_zero_le_zero P) prime_bound_le.le
      fun P _ h => by simpa [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum] using h.trans prime_bound_le.le
  · have h_le_1119 : (0 : ℝ) < s.card := by exact_mod_cast hc0
    have h_loc_17525 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := h_loc_2888
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ prime_bound_le.le hδ h_le_1119 hs
    have h_le_4987 : δ / s.card ≤ 1 := le_trans (div_le_self prime_bound_le.le (Nat.one_le_cast.2 hc0)) hδ₁
    have h_le_1458 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := list_length_scale_estimate      hA ω (u := u) (R := R) (B := B) hS h_loc_17525 h_le_4987 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, h_le_1458]; exact hδ₁) hl (by rw [h_lt_54])
    rw [hlen, h_le_1458, h_lt_54, hsB] at hw
    rw [hlen, h_le_1458] at hd hm
    refine ⟨w, hw.mono le_rfl ?_, hd, hm⟩
    have h_loc_544 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg hlo_118
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ s, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ s, R i + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_le_1119.le hle_124)
    nlinarith

theorem uniform_rational_box_bound (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℝ} (hu : ∀ i < N, IsRat d (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 2 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧ dist w (PrimeLocalAnalysis.finite_sequence_average u N) ≤ δ ∧
      ω.hol_101 δ fun P => dist (A.map_105 P w) (PrimeLocalAnalysis.finite_sequence_average (fun i => A.map_105 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have hlo_118 : 0 ≤ R := (hu 0 hN₀).range.nonneg_of_filtration_level (paired_integrals_unit A)
  obtain ⟨w, hw, hd, hm⟩ := rational_box_variable_bound hA ω (R := fun _ => R) (B := fun _ => B) hS hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hw
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc, NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • w, (hw.smul hA c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self prime_bound_le.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 2 * 10 ^ 5 * N * (N * R + 1) * Real.log S) =
        B + 2 * 10 ^ 5 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5 * Real.log S)
    nlinarith
  · show dist (c • w) (c • PrimeLocalAnalysis.large_parameter_bound_add u N) ≤ δ
    rw [MetricCone.dist_smul_smul]
    nlinarith [dist_nonneg (x := w) (y := PrimeLocalAnalysis.large_parameter_bound_add u N)]
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm le_rfl fun P _ hP => ?_
    show dist (A.map_105 P (c • w)) (c • PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) N) ≤ δ
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
    nlinarith [dist_nonneg (x := A.map_105 P w) (y := PrimeLocalAnalysis.large_parameter_bound_add (fun i => A.map_105 P (u i)) N)]

end com_125
