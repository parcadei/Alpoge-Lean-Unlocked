module
public import P.FiniteUnionLeSum_M19182
public import P.ConcatenateIntervalsBound_M60849
public import P.ExistsUniformWeightPowerBound_M38826
public import P.MeasurableLogIntervalTerm_M74114
public import P.DividedDifferenceBound_M41307
public import P.WindowWidthPos_M36656

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open com_125

variable {g : FiniteSetWithZeroAndFinset}

def ball_scale (g : FiniteSetWithZeroAndFinset) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def rank_one_interval_comparison (A B : ValuativeRankOneBounds g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ ball_scale g i ∧ ball_scale g (i + 1) ≤ hi)

def rank_one_bounds (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : ValuativeRankOneBounds g where
  φ := fun _ => 1
  f := f
  pointwise_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def ball_index_bound (g : FiniteSetWithZeroAndFinset) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def iterated_index_bound (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def interval_rank_one_bounds (g : FiniteSetWithZeroAndFinset) (n iA is_term_binary_apply j : ℕ) : ValuativeRankOneBounds g :=
  if j ≤ n then g.rank_one_bounds_of_indices iA is_term_binary_apply else rank_one_bounds g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def truncated_geometric_transform (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g) (j : ℕ) : (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g :=
  conjugate_bound_family σ (interval_rank_one_bounds g n iA is_term_binary_apply j) (rank_one_bounds g (iterated_index_bound n iL S.f j))

namespace LocalMeasure

theorem valuative_rank_one_bounds_ext {A B : ValuativeRankOneBounds g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [ValuativeRankOneBounds.mk.injEq]
  exact ⟨hφ, hf⟩

theorem finite_ball_bound_mono (g : FiniteSetWithZeroAndFinset) {i k : ℕ} (h : i ≤ k) : ball_scale g i ≤ ball_scale g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.inv_sq_pos.le)) g.beta_condition.le

theorem beta_le_ball_scale (g : FiniteSetWithZeroAndFinset) (i : ℕ) : g.β ≤ ball_scale g i :=
  le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le))

theorem interval_rank_one_apply (g : FiniteSetWithZeroAndFinset) (n iA is_term_binary_apply j i : ℕ) :
    (interval_rank_one_bounds g n iA is_term_binary_apply j).f i = if j ≤ n then (if iA ≤ i ∧ i < is_term_binary_apply then 1 else 0) else 0 := by
  unfold interval_rank_one_bounds
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem iterated_coordinate_cases (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j τ').f i =
      (if τ' = 1 then (interval_rank_one_bounds g n iA is_term_binary_apply j).f i else 0) + (if τ' = σ then iterated_index_bound n iL S.f j i else 0) :=
  rfl

theorem iterated_coordinate_eq_bound {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA is_term_binary_apply iL : ℕ} {S : ValuativeRankOneBounds g} {j i : ℕ} :
    (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j σ).f i = iterated_index_bound n iL S.f j i := by
  rw [iterated_coordinate_cases, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem truncated_transform_one {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA is_term_binary_apply iL : ℕ} {S : ValuativeRankOneBounds g} {j i : ℕ} :
    (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j 1).f i = (interval_rank_one_bounds g n iA is_term_binary_apply j).f i := by
  rw [iterated_coordinate_cases, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem truncated_transform_eq_zero {g : FiniteSetWithZeroAndFinset} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA is_term_binary_apply iL : ℕ}
    {S : ValuativeRankOneBounds g} {j i : ℕ} : (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j τ').f i = 0 := by
  rw [iterated_coordinate_cases, if_neg h1, if_neg h2, add_zero]

end LocalMeasure

theorem truncated_transform_zero (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g) :
    truncated_geometric_transform g σ n iA is_term_binary_apply iL S 0 = conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) S := by
  funext τ'
  have h1 : interval_rank_one_bounds g n iA is_term_binary_apply 0 = g.rank_one_bounds_of_indices iA is_term_binary_apply := if_pos (Nat.zero_le n)
  have hd : ∀ i, iterated_index_bound n iL S.f 0 i = S.f i := fun i => by
    unfold iterated_index_bound
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine LocalMeasure.valuative_rank_one_bounds_ext rfl (funext fun i => ?_)
  rw [LocalMeasure.iterated_coordinate_cases, h1, hd]
  rfl

theorem truncated_transform_last (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (truncated_geometric_transform g σ n iA is_term_binary_apply iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : iterated_index_bound n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold iterated_index_bound
    rw [if_neg hn]
    split_ifs <;> omega
  rw [LocalMeasure.iterated_coordinate_cases, LocalMeasure.interval_rank_one_apply, if_neg hn, hd]
  simp

theorem truncated_transform_off_sigma (g : FiniteSetWithZeroAndFinset) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → truncated_geometric_transform g σ n iA is_term_binary_apply iL S (j + 1) τ' = truncated_geometric_transform g σ n iA is_term_binary_apply iL S j τ') ∧
      rank_one_interval_comparison (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j σ) (truncated_geometric_transform g σ n iA is_term_binary_apply iL S (j + 1) σ) g.β (ball_scale g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => LocalMeasure.valuative_rank_one_bounds_ext rfl (funext fun i => ?_), ?_⟩
  · rw [LocalMeasure.iterated_coordinate_cases, LocalMeasure.iterated_coordinate_cases, if_neg hτ', if_neg hτ', LocalMeasure.interval_rank_one_apply,
      LocalMeasure.interval_rank_one_apply, if_pos hj1, if_pos hj2]
  · intro i
    rw [LocalMeasure.iterated_coordinate_eq_bound hσ, LocalMeasure.iterated_coordinate_eq_bound hσ]
    unfold iterated_index_bound
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun eva_108 => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨LocalMeasure.beta_le_ball_scale g i, LocalMeasure.finite_ball_bound_mono g hi⟩
      · rw [if_neg hi, if_neg hi] at eva_108
        exact absurd rfl eva_108

theorem truncated_transform_off_one (g : FiniteSetWithZeroAndFinset) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → truncated_geometric_transform g σ n iA is_term_binary_apply iL S (n + 1) τ' = truncated_geometric_transform g σ n iA is_term_binary_apply iL S n τ') ∧
      rank_one_interval_comparison (truncated_geometric_transform g σ n iA is_term_binary_apply iL S n 1) (truncated_geometric_transform g σ n iA is_term_binary_apply iL S (n + 1) 1) (ball_scale g iA) (ball_scale g is_term_binary_apply) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => LocalMeasure.valuative_rank_one_bounds_ext rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, LocalMeasure.iterated_coordinate_eq_bound hσ, LocalMeasure.iterated_coordinate_eq_bound hσ]
      have := hS i
      unfold iterated_index_bound
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [LocalMeasure.truncated_transform_eq_zero hτ' h2, LocalMeasure.truncated_transform_eq_zero hτ' h2]
  · intro i
    rw [LocalMeasure.truncated_transform_one hσ, LocalMeasure.truncated_transform_one hσ, LocalMeasure.interval_rank_one_apply,
      LocalMeasure.interval_rank_one_apply, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun eva_108 => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < is_term_binary_apply
      · exact ⟨LocalMeasure.finite_ball_bound_mono g hi.1, LocalMeasure.finite_ball_bound_mono g hi.2⟩
      · rw [if_neg hi] at eva_108
        exact absurd rfl eva_108

theorem truncated_transform_other_coordinates (g : FiniteSetWithZeroAndFinset) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → truncated_geometric_transform g σ n iA is_term_binary_apply iL S (n + 2 + r) τ' = truncated_geometric_transform g σ n iA is_term_binary_apply iL S (n + 1 + r) τ') ∧
      rank_one_interval_comparison (truncated_geometric_transform g σ n iA is_term_binary_apply iL S (n + 1 + r) σ) (truncated_geometric_transform g σ n iA is_term_binary_apply iL S (n + 2 + r) σ)
        (ball_scale g iL) (ball_scale g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => LocalMeasure.valuative_rank_one_bounds_ext rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, LocalMeasure.truncated_transform_one hσ, LocalMeasure.truncated_transform_one hσ, LocalMeasure.interval_rank_one_apply,
        LocalMeasure.interval_rank_one_apply, if_neg h1, if_neg h2]
    · rw [LocalMeasure.truncated_transform_eq_zero h3 hτ', LocalMeasure.truncated_transform_eq_zero h3 hτ']
  · intro i
    rw [LocalMeasure.iterated_coordinate_eq_bound hσ, LocalMeasure.iterated_coordinate_eq_bound hσ]
    unfold iterated_index_bound
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun eva_108 => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at eva_108
        exact absurd rfl eva_108
      · rw [if_neg hi, if_neg hi] at eva_108
        have h_loc_1265 : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨LocalMeasure.finite_ball_bound_mono g (by omega), LocalMeasure.finite_ball_bound_mono g h_loc_1265⟩

theorem truncated_transform_self_le (g : FiniteSetWithZeroAndFinset) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA is_term_binary_apply iL : ℕ) (S : ValuativeRankOneBounds g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j σ).f i ≤ n ∧ (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (truncated_geometric_transform g σ n iA is_term_binary_apply iL S j τ').f i = 0 := by
  rw [LocalMeasure.iterated_coordinate_eq_bound hσ, LocalMeasure.truncated_transform_one hσ, LocalMeasure.interval_rank_one_apply]
  refine ⟨?_, ?_, fun τ' h1 h2 => LocalMeasure.truncated_transform_eq_zero h1 h2⟩
  · have := hS i
    unfold iterated_index_bound
    split_ifs <;> omega
  · split_ifs <;> omega

theorem ball_index_scale_le (g : FiniteSetWithZeroAndFinset) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * ball_scale g iA / P ≤ ball_scale g (ball_index_bound g iA P) ∧
      (0 < ball_index_bound g iA P → ball_scale g (ball_index_bound g iA P) ≤ 5 * ball_scale g iA / P) := by
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h_le_3288 : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have h_ne_zero_368 : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have exh_100 : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg exh_100 hη.le
  unfold ball_index_bound ball_scale
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have val_151 : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have valuation_condition_of_analytic_hypotheses : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr val_151).trans (Real.exp_log h_ne_zero_368).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log h_ne_zero_368).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr valuation_condition_of_analytic_hypotheses
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (exp_eta_le g).trans (by norm_num)
  have h_lt_565 := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have h_loc_14001 : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have map_zeta_ratio : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ h_lt_565]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ h_lt_565]
      linarith [mul_le_mul_of_nonneg_left he h_lt_565.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left map_zeta_ratio h_loc_14001
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 h_loc_14001
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have number_field_polynomial_4 : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left number_field_polynomial_4 hβ.le]

def finite_ball_cutoff (g : FiniteSetWithZeroAndFinset) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def scaled_ball_weight (g : FiniteSetWithZeroAndFinset) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.ball_pair_weight (iA + 1) (finite_ball_cutoff g iA Q)

theorem log_sub_le_weight_integral (g : FiniteSetWithZeroAndFinset) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ weight_family_integral 1 (scaled_ball_weight g iA Q) ∧ nonnegative_function_family_bound 1 (scaled_ball_weight g iA Q) ∧
      (∀ m μ, scaled_ball_weight g iA Q m μ ≤ 1) ∧
      (∀ m μ, scaled_ball_weight g iA Q m μ ≠ 0 → ball_scale g (iA + 1) < μ ∧ μ ≤ ball_scale g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have h_ne_zero_368 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have par_101 : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : finite_ball_cutoff g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → scaled_ball_weight g iA Q j μ = 0 := fun j μ hj => by
    simp [scaled_ball_weight, FiniteSetWithZeroAndFinset.ball_pair_weight, hj]
  have hemp : ¬ iA + 1 ≤ finite_ball_cutoff g iA Q → ∀ μ, scaled_ball_weight g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (finite_ball_cutoff g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [scaled_ball_weight, FiniteSetWithZeroAndFinset.ball_pair_weight, this]
  have hcast : iA + 1 ≤ finite_ball_cutoff g iA Q → ((finite_ball_cutoff g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : finite_ball_cutoff g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have h_le_3549 : ∀ j μ, scaled_ball_weight g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ finite_ball_cutoff g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, scaled_ball_weight, FiniteExponentialSum_1.ball_interval_indicator g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, scaled_ball_weight g iA Q j μ ≠ 0 → iA + 1 ≤ finite_ball_cutoff g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ finite_ball_cutoff g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((scaled_ball_weight g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [scaled_ball_weight, FiniteExponentialSum_1.ball_interval_indicator g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : nonnegative_function_family_bound 1 (scaled_ball_weight g iA Q) := by
    unfold nonnegative_function_family_bound
    refine ⟨fun j => LogarithmicBallEstimates.measurable_ball_pair_weight g _ _ j, ⟨1, h_le_3549⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, h_le_3549, fun j μ h => ?_⟩
  · simp only [weight_family_integral, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ finite_ball_cutoff g iA Q
    · have hc := hcast hI
      have hle_130 : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have h_loc_12016 : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η) := LocalMeasure.finite_ball_bound_mono g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans hle_130 hμ.1
      have h_loc_24996 : ∀ μ : ℝ, ((scaled_ball_weight g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [scaled_ball_weight, FiniteExponentialSum_1.ball_interval_indicator g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [h_loc_24996]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le h_loc_12016, integral_inv_of_pos hle_130 (hle_130.trans_le h_loc_12016),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (finite_ball_cutoff g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (finite_ball_cutoff g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have thr_100 : m ≤ 1 := by rw [htop] at hI; omega
      have h_le_1907 : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast thr_100
        linarith
      have := mul_le_mul_of_nonneg_right h_le_1907 hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : ball_scale g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold ball_scale
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log h_ne_zero_368]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (finite_ball_cutoff g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end com_125.Field.Quantitative_1.subspace_bound_condition

