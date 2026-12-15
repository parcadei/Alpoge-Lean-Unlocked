module
public import P.ValuativeScaleFamily_M41321
public import P.ExtendCoordinateFamily_M91243
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FieldMeasureBounds
theorem auxiliary_power_estimate {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem exists_uniform_auxiliary_threshold {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (h_le_6979 : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have h_ne_zero_1056 : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have h_mem_2083 : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ h_ne_zero_1056 h_mem_2083 cF
  have h_loc_19774 : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ h_le_6979 hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (h_loc_19774 k) (pow_nonneg h_le_6979 _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := auxiliary_power_estimate hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [h_loc_19774 m]
theorem ultrascale_ball_parameter_comparison {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc₂ : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc₂ (finite_ball_data_1 g T) T σ p κ) (hβ : 1 ≤ g.β)
    (h_arg_5181 : K.Γ = discretization_index (place_index p) (ball_scale_1 g T)) :
    2 ≤ place_index p ∧ 1 < ball_scale_1 g T ∧ 100 ≤ T ∧ (discretization_index (place_index p) (ball_scale_1 g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ discretization_index (place_index p) (ball_scale_1 g T) := by
  have hT : 100 ≤ T := K.hundred_le_parameter
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.gamma_le_fourth_pow
  have has_independent_restrictions : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.scaled_beta_cube_le_gamma
  rw [h_arg_5181] at hle has_independent_restrictions
  have finite_module_eq : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < ball_scale_1 g T := by unfold ball_scale_1; linarith
  have differential_eq : (2 : ℝ) ≤ (discretization_index (place_index p) (ball_scale_1 g T) : ℝ) := by linarith
  have hle_102 : 2 ≤ discretization_index (place_index p) (ball_scale_1 g T) := by exact_mod_cast differential_eq
  obtain ⟨k, hk⟩ := K.exists_place_index_pow
  rw [h_arg_5181] at hk
  have hP2 : 2 ≤ place_index p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show place_index p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem ball_weight_place_coordinate {κ : Type} {Ps : Finset (PadicComplexValuation L)} (g : FiniteSetWithZeroAndFinset) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    ball_index_weight (Ps := Ps) g T n q (place_coordinate_index p j α) = scale_discretization_index (place_index p.1) (ball_scale_1 g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [place_coordinate_index, if_neg h0, ball_index_weight, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem ball_index_weight_apply {κ : Type} {Ps : Finset (PadicComplexValuation L)} (g : FiniteSetWithZeroAndFinset) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : ball_index_weight (Ps := Ps) g T n q (place_coordinate_index p 0 α) = q α := by
  simp only [place_coordinate_index, ↓reduceIte, ball_index_weight, Sum.elim_inl]

theorem conjugate_weight_coordinate_formula {κ : Type} {Ps : Finset (PadicComplexValuation L)} (g : FiniteSetWithZeroAndFinset) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    conjugate_weight_family (Ps := Ps) g σ n iA is_term_binary_apply S (place_coordinate_index p j α, τ') =
      (truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j τ').concatenate_intervals := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [place_coordinate_index, ↓reduceIte, conjugate_weight_family]
    rw [truncated_transform_zero]
  · simp only [place_coordinate_index, if_neg (show j ≠ 0 by omega), conjugate_weight_family, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def rescaled_rank_one_bounds (g : FiniteSetWithZeroAndFinset) (T : ℝ) (A : ValuativeRankOneBounds g) : ValuativeRankOneBounds (finite_ball_data_1 g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  pointwise_le := A.pointwise_le
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem concatenate_intervals_preserved (g : FiniteSetWithZeroAndFinset) (T : ℝ) (A : ValuativeRankOneBounds g) : (rescaled_rank_one_bounds g T A).concatenate_intervals = A.concatenate_intervals := by
  funext m μ
  have hK : (finite_ball_data_1 g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (finite_ball_data_1 g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.tendsto_centered_value_log i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.tendsto_centered_value_log i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.tendsto_centered_value_log (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem ball_interval_comparison (g : FiniteSetWithZeroAndFinset) (T : ℝ) {A B : ValuativeRankOneBounds g} {lo hi : ℝ} (h : rank_one_interval_comparison A B lo hi) :
    rank_one_interval_comparison (rescaled_rank_one_bounds g T A) (rescaled_rank_one_bounds g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [rescaled_rank_one_bounds, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [rescaled_rank_one_bounds, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem galois_comparison_of_bounded_indices {κ : Type} {Ps : Finset (PadicComplexValuation L)} (g : FiniteSetWithZeroAndFinset) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j₂ τ' =
      truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j₁ τ')
    (homogeneous_component_mem_move : rank_one_interval_comparison (truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j₁ τ)
      (truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j₂ τ) lo hi) :
    galois_interval_comparison (g := finite_ball_data_1 g T) (conjugate_weight_family (Ps := Ps) g σ n iA is_term_binary_apply S) (place_coordinate_index p j₁ α) (place_coordinate_index p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => rescaled_rank_one_bounds g T (truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j₁ τ'),
    fun τ' => rescaled_rank_one_bounds g T (truncated_geometric_transform g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, ball_interval_comparison g T homogeneous_component_mem_move⟩
  · rw [conjugate_weight_coordinate_formula g hσ n iA is_term_binary_apply S p α h₁, concatenate_intervals_preserved]
  · rw [conjugate_weight_coordinate_formula g hσ n iA is_term_binary_apply S p α h₂, concatenate_intervals_preserved]
  · simp only [hoff τ' h]

theorem discretization_index_step_bound {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (discretization_index P x : ℝ) ≤ (β * T) ^ 4) (continuous_matrix_eq : 1 ≤ discretization_index P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (discretization_index P x : ℝ) ^ 4 ≤ (scale_discretization_index P x n qα j : ℝ) := by
  have hne_106 : (0 : ℝ) ≤ discretization_index P x := Nat.cast_nonneg _
  have h_lt_1250 : (0 : ℝ) < discretization_index P x := by exact_mod_cast continuous_matrix_eq
  have uniform_point_valuation_bound : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := exists_uniform_auxiliary_threshold (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT hne_106 hG (by omega) (by omega) hq
  have hb := (discretization_power_mul_le P x n qα j).2
  have hs : (scale_index P x n : ℝ) = (discretization_index P x : ℝ) ^ (n + 3) := by rw [scale_index, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (discretization_index P x : ℝ) ^ 4 * (discretization_index P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (discretization_index P x : ℝ) ^ (4 + j) := by ring
  have e2 : (discretization_index P x : ℝ) ^ (n + 3) * (discretization_index P x : ℝ) ^ j = (discretization_index P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_1250 j)
  rw [e1]
  linarith

theorem discretization_index_bound {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (discretization_index P x : ℝ) ≤ (β * T) ^ 4) (continuous_matrix_eq : 1 ≤ discretization_index P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (scale_index P x n * discretization_index P x ^ n) : ℕ) : ℝ) ∧
      scale_index P x n * discretization_index P x ^ (2 * n + 1) ≤ qα := by
  have hne_106 : (0 : ℝ) ≤ discretization_index P x := Nat.cast_nonneg _
  have h_lt_1250 : (0 : ℝ) < discretization_index P x := by exact_mod_cast continuous_matrix_eq
  have uniform_point_valuation_bound : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((scale_index P x n * discretization_index P x ^ n : ℕ) : ℝ) = (discretization_index P x : ℝ) ^ (2 * n + 3) := by
    rw [scale_index]; push_cast; ring
  have hlt_101 : 0 < scale_index P x n * discretization_index P x ^ n := by
    unfold scale_index; positivity
  have hlt := Nat.lt_mul_div_succ qα hlt_101
  have hlt' : (qα : ℝ) < ((scale_index P x n * discretization_index P x ^ n : ℕ) : ℝ) *
      (((qα / (scale_index P x n * discretization_index P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := exists_uniform_auxiliary_threshold (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT hne_106 hG (by omega) (by omega) hq
  have first_period_eq : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have hlo_121 : 0 < (discretization_index P x : ℝ) ^ (2 * n + 3) := pow_pos h_lt_1250 _
  refine ⟨lt_of_mul_lt_mul_right (a := (discretization_index P x : ℝ) ^ (2 * n + 3)) ?_ hlo_121.le, ?_⟩
  · nlinarith
  · have h_loc_5268 := exists_uniform_auxiliary_threshold (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT hne_106 hG (by omega) (by omega) hq
    have hr : ((scale_index P x n * discretization_index P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [scale_index]; push_cast
      have spe_100 : (discretization_index P x : ℝ) ^ (n + 3) * (discretization_index P x : ℝ) ^ (2 * n + 1) =
          (discretization_index P x : ℝ) ^ (3 * n + 4) := by ring
      rw [spe_100]; simp only [pow_zero, mul_one] at h_loc_5268; linarith
    exact_mod_cast hr

end FieldMeasureBounds

theorem exists_rank_one_scale_threshold : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).RelativeDifferentialPointData (ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.hundred_le_thirtieth_power] : (1 : ℝ) ≤ sc.T)).trans hC.log_terms_le_fractional_powers.1.2.2.2.1
  obtain ⟨hP2, hx, hT, hlo_167, continuous_matrix_eq⟩ := FieldMeasureBounds.ultrascale_ball_parameter_comparison (U.ctx p hp) h_le_1699 (U.place_context_eq p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_scale]
  have hN : ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨eva_108, -, exh_100⟩ := (U.paired_bounds p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, form_nonneg_of_mem, h_mem_1528, adj_101, -⟩ := (U.ctx p hp).scale_parameters_eq
  obtain ⟨⟨-, hn2, -, h_le_5311, polynomial_relation_iff⟩, -⟩ := U.inner
  refine ⟨eva_108, ?_, ?_, exh_100⟩
  · rw [U.place_context_eq p hp, hN]
    unfold scale_discretization_index scale_index
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [form_nonneg_of_mem, h_mem_1528, adj_101, hn2, h_le_5311, polynomial_relation_iff, U.place_context_eq p hp, hN, Real.rpow_natCast]
    exact FieldMeasureBounds.discretization_index_step_bound hY h_le_1699 hT hlo_167 continuous_matrix_eq sc.one_le_parameter hc (by omega) (hC.side α)

theorem exists_rank_one_scale_threshold_1 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ (j + 1) α) =
      scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (j + 1) :=
    FieldMeasureBounds.ball_weight_place_coordinate g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.place_context_eq p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [FieldMeasureBounds.ball_index_weight_apply]
    have h := (discretization_power_mul_le (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ j α) =
        scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) j :=
      FieldMeasureBounds.ball_weight_place_coordinate g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact scale_index_succ_mul_le _ _ _ _ _

theorem exists_rank_one_threshold : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := scale_index (place_index p) (ball_scale_1 g sc.T) sc.n
        let ω := natural_cutoff (place_index p) (ball_scale_1 g sc.T) sc.n
        let coordinate_images_linear_independent := ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ sc.n α)
        let Nf := ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ (2 * sc.n + 1) α)
        place_index p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ coordinate_images_linear_independent ∧ s₀ ∣ Nf ∧ (U.ctx p hp).finite_scale_condition coordinate_images_linear_independent ∧ (U.ctx p hp).finite_scale_condition Nf ∧
          (U.ctx p hp).finite_scale_condition (coordinate_images_linear_independent / s₀) ∧ coordinate_images_linear_independent / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ coordinate_images_linear_independent := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.one_le_parameter
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.hundred_le_thirtieth_power] : (1 : ℝ) ≤ sc.T)).trans hC.log_terms_le_fractional_powers.1.2.2.2.1
  obtain ⟨hP2, hx, hT, hlo_167, continuous_matrix_eq⟩ := FieldMeasureBounds.ultrascale_ball_parameter_comparison (U.ctx p hp) h_le_1699 (U.place_context_eq p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_scale]
  have h_lt_359 : ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ sc.n α) =
      scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n :=
    FieldMeasureBounds.ball_weight_place_coordinate g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have h_loc_23878 : ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ (2 * sc.n + 1) α) =
      scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    FieldMeasureBounds.ball_weight_place_coordinate g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.paired_bounds p hp).2 (place_coordinate_index ⟨p, hp⟩ sc.n α)
  have h_finite_53 := (U.paired_bounds p hp).2 (place_coordinate_index ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [h_lt_359] at hSp
  rw [h_loc_23878] at h_finite_53
  rw [h_lt_359, h_loc_23878, U.place_context_eq p hp]
  obtain ⟨h_le_1245, -, h_loc_9808⟩ := scale_index_dvd_bounds (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n
  have h_loc_10630 := (scale_index_dvd_bounds (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have h_lt_1250 : 0 < discretization_index (place_index p) (ball_scale_1 g sc.T) := by omega
  have h_lt_549 : 0 < scale_index (place_index p) (ball_scale_1 g sc.T) sc.n := by unfold scale_index; exact pow_pos h_lt_1250 _
  have height_ratio_le : scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n / scale_index (place_index p) (ball_scale_1 g sc.T) sc.n =
      q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ sc.n) := by
    unfold scale_discretization_index; exact Nat.mul_div_cancel_left _ h_lt_549
  obtain ⟨h_loc_15676, analytic_norm_bound_eq⟩ := FieldMeasureBounds.discretization_index_bound hY h_le_1699 hT hlo_167 continuous_matrix_eq hn1 hc (hC.side α)
  have first_period_eq : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, form_nonneg_of_mem, h_mem_1528, adj_101, -⟩ := (U.ctx p hp).scale_parameters_eq
  obtain ⟨⟨-, hn2, -, h_le_5311, polynomial_relation_iff⟩, -⟩ := U.inner
  refine ⟨(discretization_index_spec hP2 hx).2.2.trans h_loc_9808, (scale_index_dvd_bounds (place_index p) (ball_scale_1 g sc.T) sc.n 0 0).2.1, h_le_1245, h_loc_10630,
    hSp, h_finite_53, ?_, ?_, ?_⟩
  · rw [height_ratio_le]
    have ha0 := lt_of_le_of_lt first_period_eq h_loc_15676
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [form_nonneg_of_mem, h_mem_1528, adj_101, hn2, h_le_5311, polynomial_relation_iff, Real.rpow_natCast]
      exact h_loc_15676.le
    · have hle : ((q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold scale_discretization_index; exact Nat.le_mul_of_pos_left _ h_lt_549)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [height_ratio_le]
    have hb1 : 0 < q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos analytic_norm_bound_eq (Nat.mul_pos h_lt_549 (pow_pos h_lt_1250 _))
    have hab : q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ sc.n) /
        discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (sc.n + 1) =
        q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ sc.n))
      (pow_pos h_lt_1250 (sc.n + 1))
    rw [hab] at hlt
    calc q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ sc.n) *
          discretization_index (place_index p) (ball_scale_1 g sc.T)
        ≤ discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (sc.n + 1) *
          (q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (2 * sc.n + 1)) + 1) *
          discretization_index (place_index p) (ball_scale_1 g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (sc.n + 2) *
          (q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right h_lt_1250 (by omega)) (by omega)
      _ = 2 * scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [scale_discretization_index, scale_index]; ring
  · calc scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (2 * sc.n + 1) * discretization_index (place_index p) (ball_scale_1 g sc.T)
        ≤ scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (2 * sc.n) := scale_index_succ_mul_le _ _ _ _ _
      _ ≤ scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n := by
        unfold scale_discretization_index
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_lt_1250 (by omega)))
          (Nat.mul_pos h_lt_549 (pow_pos h_lt_1250 _)))

theorem exists_uniform_rank_one_threshold : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, galois_interval_comparison (g := finite_ball_data_1 g sc.T) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S)
          (place_coordinate_index ⟨p, hp⟩ j α) (place_coordinate_index ⟨p, hp⟩ (j + 1) α) σ g.β (ball_scale g (ball_index_bound g (iA α) (place_index p)))) ∧
        galois_interval_comparison (g := finite_ball_data_1 g sc.T) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S)
          (place_coordinate_index ⟨p, hp⟩ sc.n α) (place_coordinate_index ⟨p, hp⟩ (sc.n + 1) α) 1 (ball_scale g (iA α)) (ball_scale g (is_term_binary_apply α)) ∧
        ∀ r < sc.n, galois_interval_comparison (g := finite_ball_data_1 g sc.T) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S)
          (place_coordinate_index ⟨p, hp⟩ (sc.n + 1 + r) α) (place_coordinate_index ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (ball_scale g (ball_index_bound g (iA α) (place_index p))) (ball_scale g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := truncated_transform_off_sigma g hσ sc.n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p)) (S α) hj
    exact FieldMeasureBounds.galois_comparison_of_bounded_indices g sc.T hσ sc.n iA is_term_binary_apply S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := truncated_transform_off_one g hσ sc.n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p)) (S α) hS
    exact FieldMeasureBounds.galois_comparison_of_bounded_indices g sc.T hσ sc.n iA is_term_binary_apply S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := truncated_transform_other_coordinates g hσ sc.n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index p)) (S α) hS0 hr
    exact FieldMeasureBounds.galois_comparison_of_bounded_indices g sc.T hσ sc.n iA is_term_binary_apply S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end com_125.Field.Quantitative_1.subspace_bound_condition

