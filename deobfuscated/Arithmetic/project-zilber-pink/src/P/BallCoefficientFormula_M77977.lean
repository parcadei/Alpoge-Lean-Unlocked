module
public import P.PeriodUniformization_M53389
public import P.IntervalIndexUnique_M72478
public import P.SevenLeScale_M02033
public import P.ConeOfNonnegativeFamily_M90789
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.TendstoOfFlatValuationTransfer_M08107
public import P.FinsetSumCharacterCongr_M81169

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.GaloisReduction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem scale_endpoint_mono (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.inv_sq_pos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.beta_condition.le

theorem ball_intervals_pairwise_disjoint (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := scale_endpoint_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := scale_endpoint_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem ball_coefficient_formula (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (fin_100 : ℝ) (k : ℕ) {i : ℕ}
    (h_loc_21171 : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) (m : ℕ) :
    rank_one_scale_bound g S hi s P fin_100 k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal := by
  unfold rank_one_scale_bound
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ eva_108
    have hn : μ ∉ g.tendsto_centered_value_log i' := fun h' => Set.disjoint_left.1 (ball_intervals_pairwise_disjoint g eva_108) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 h_loc_21171) h

theorem rank_one_scale_off_cell (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (fin_100 : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) (m : ℕ) : rank_one_scale_bound g S hi s P fin_100 k m μ = 0 := by
  unfold rank_one_scale_bound
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem ball_scale_weight_nonneg (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ ball_scale_weight g S hi s P i := by
  unfold ball_scale_weight
  split_ifs
  · exact le_min (mul_nonneg g.beta_condition.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem rank_one_scale_adjacent_bounds (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) {fin_100 : ℝ} (hs : 0 ≤ s)
    (h_measurable_7 : 0 < fin_100) (m : ℕ) (μ : ℝ) :
    rank_one_scale_bound g S hi s P fin_100 1 m μ ≤ rank_one_scale_bound g S hi s P fin_100 0 m μ ∧
      rank_one_scale_bound g S hi s P fin_100 0 (m + 1) μ ≤ rank_one_scale_bound g S hi s P fin_100 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, h_loc_21171, h_loc_12518⟩ := hμ
    rw [ball_coefficient_formula g S hi s P fin_100 1 h_loc_21171 h_loc_12518 m, ball_coefficient_formula g S hi s P fin_100 0 h_loc_21171 h_loc_12518 m,
      ball_coefficient_formula g S hi s P fin_100 0 h_loc_21171 h_loc_12518 (m + 1)]
    have hq : 0 ≤ ball_scale_weight g S hi s P i / fin_100 := div_nonneg (ball_scale_weight_nonneg g S hi P i hs) h_measurable_7.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [rank_one_scale_off_cell g S hi s P fin_100 _ hμ, le_refl, and_self]

theorem map_finset_sum_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp [c.relation_at_zero]
  | cons x l ih => simp [c.map_pair_add, ih]

theorem finset_sum_eq_zero_of_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : prime_power_fiber_scaling_finset_sum s u = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem prime_power_profile_estimate (w : FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, nonnegative_function_family_bound n (a k)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun ω k => E k ω) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun t => w.con_100 P n (a (e t)) (E (e t))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => w.con_100 P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.con_100 P n (a k) (E k) = (w.core P).exi_102 (sum_filtration_increments (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [FlatUltrafilterModel.con_100, hP]
    simp only [hc]
    rw [← map_finset_sum_1, ← map_finset_sum_1]
    congr 1
    obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := (w.sys P hP).exists_additive_pairing_cone_2 hE
    have hu : ∀ k, sum_filtration_increments (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.cone_of_nonnegative_family _ (ha k))
    rw [← Finset.map_univ_equiv e, PrimeAverages.sum_character_map h_arg_13434 e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.con_100 P n (a k) (E k) = 0 := by
      intro k
      simp [FlatUltrafilterModel.con_100, hP]
    rw [finset_sum_eq_zero_of_zero _ (fun t => hc (e t)), finset_sum_eq_zero_of_zero _ hc]

theorem galois_approximation_reindex (w : FlatUltrafilterModel) (sc : RationalUltrascale) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, nonnegative_function_family_bound sc.n (a k))
    {V : σ → characteristic_locus → ℤ} {x : w.A.M.F} (h : w.galois_approximation_condition sc a V x) :
    w.galois_approximation_condition sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, indexed_polynomial_family_parameter_condition.hol_101.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E h_loc_22855 h_loc_16582
  have hle_121 : siegel_uniformization_1 fun ω k => E (e.symm k) ω := siegel_uniformization_1.exists_integral_reindexing h_loc_22855 e.symm.injective
  have hp' : ∀ k, thi_100 (fun ω => E (e.symm k) ω ≠ derivation_residue_set _ (V k) ω) ≤ sc.τ := by
    intro k
    have := h_loc_16582 (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) hle_121 hp'
  have hb := prime_power_profile_estimate w P sc.n e ha hle_121
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem galois_uniform_pair_bound {exponents specialize_first_variable : ℕ} [NeZero exponents] [NeZero specialize_first_variable] {X : characteristic_locus → ZMod exponents} {Y : characteristic_locus → ZMod specialize_first_variable}
    (h : siegel_uniformization_1 (exi_114 X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * specialize_first_variable ≤ τ * exponents) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod exponents)) ω ≠ exists_uniform_adjoint_residual_bound X ω + (-(P : ℤ)) * exists_uniform_adjoint_residual_bound Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * exists_uniform_adjoint_residual_bound Y ω) :=
    hXY.mono (FiniteMeasureModels.random_variable_relation_refl X) (FiniteMeasureModels.observable_relation_comp_1 Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * exists_uniform_adjoint_residual_bound Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * specialize_first_variable := by
    intro ω
    have wed_100 : ((Y ω).val : ℝ) < specialize_first_variable := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [exists_uniform_adjoint_residual_bound]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left wed_100.le (Nat.cast_nonneg _)
  have hw := Ari_102.PrimeLocalAnalysis.measure_lift_add_error_le hX hi hm
  have h_loc_20222 : valuation_of_directional_difference X (fun ω => -(P : ℤ) * exists_uniform_adjoint_residual_bound Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod exponents) := by
    funext ω
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    push_cast
    ring
  rw [h_loc_20222] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < exponents := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponents)
  rw [div_le_iff₀ hq]
  linarith

def sum_index_degree_1 {σ : Type} (exponents specialize_first_variable : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim exponents specialize_first_variable

def galois_coordinate_family {σ : Type} [DecidableEq σ] {exponents specialize_first_variable : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, characteristic_locus → ZMod (exponents α))
    (upper_half_plane_quadruple : ∀ α, characteristic_locus → ZMod (specialize_first_variable α)) : ∀ k : σ ⊕ σ, characteristic_locus → ZMod (sum_index_degree_1 exponents specialize_first_variable k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (upper_half_plane_quadruple β ω).val : ℕ) : ZMod (exponents β))) else U β
  | .inr β => upper_half_plane_quadruple β

def split_distinguished_pair {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end com_125.GaloisReduction
