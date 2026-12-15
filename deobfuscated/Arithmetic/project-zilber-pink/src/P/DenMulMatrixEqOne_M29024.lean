module
public import P.PairedIntegralsEqDiagonal_M44762
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M57676
public import P.FinsetSumCharacterCongr_M94857
public import P.LiftedFiltrationMono_M08120
public import P.ExistsExponentialCountingParameters_M52070
public import P.ExistsBranchedFibersAndPullback_M13513
public import P.FinsetSumCharacterCongr_M81169
public import P.EntropyLeOfObservable_M67268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

theorem mea_101 : MeasurableSet (ima_100 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (inseparable_residue_comparison (p := p)).1.1

theorem residue_comparison_of_measurable_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : InseparableResidueComparison p (com_125.mat_100 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator mea_101, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (ima_100 p) f μ).trans (hB μ)

abbrev weighted_characteristic_integral (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := com_125.mat_100 p (a m - a (m + 1))

theorem residue_comparison_of_nonnegative (ha : nonnegative_function_family_bound n a) (m : ℕ) : InseparableResidueComparison p (weighted_characteristic_integral a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact residue_comparison_of_measurable_bounded ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem residue_comparison_of_bound (ha : nonnegative_function_family_bound n a) (m : ℕ) : InseparableResidueComparison p (com_125.mat_100 p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact residue_comparison_of_measurable_bounded (hm m) ⟨B, hB m⟩

theorem sum_filtration_increments_eq_sum : sum_filtration_increments S n a E = prime_power_fiber_scaling_finset_sum (Finset.range n) fun m => S.G (weighted_characteristic_integral a p m) n (m + 1) E := rfl

theorem box_cone_relations : BoxCone {x | Cone (S.exists_finite_bihomogeneous_relations n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem cone_of_filtration_step (ha : nonnegative_function_family_bound n a) {m : ℕ} (hm : m < n) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.G (weighted_characteristic_integral a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, residue_comparison_of_nonnegative ha m, hm, rfl⟩)

theorem sum_increments_mem_cone_1 (ha : nonnegative_function_family_bound n a) : Cone (S.exists_finite_bihomogeneous_relations n E) (sum_filtration_increments S n a E) := by
  rw [sum_filtration_increments_eq_sum]
  exact (box_cone_relations S).prime_power_fiber_scaling_finset_sum fun m hm => cone_of_filtration_step S ha (Finset.mem_range.1 hm)

abbrev generated_cone_subset_closure (S : DerivationEmbeddingInvariance D) (n : ℕ) (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.exists_finite_bihomogeneous_relations n E) x}

theorem weighted_characteristic_integral_add (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (m : ℕ) : weighted_characteristic_integral (a + b) p m = weighted_characteristic_integral a p m + weighted_characteristic_integral b p m := by
  funext μ
  simp only [weighted_characteristic_integral, com_125.mat_100, Pi.add_apply]
  by_cases h : μ ∈ ima_100 p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem weighted_characteristic_integral_smul (t : ℝ≥0) (m : ℕ) : weighted_characteristic_integral (t • a) p m = t • weighted_characteristic_integral a p m := by
  funext μ
  simp only [weighted_characteristic_integral, com_125.mat_100, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ ima_100 p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem uniformized_transform_zero (j : ℕ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) : S.G 0 n j E = 0 := by
  have h := S.eisenstein_series_scale (InseparableResidueComparison.exists_bounded_local_ideal_expansion (p := p)) 0 hj hE
  simpa using h

theorem sum_sub_last_eq_weighted_differences (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem double_sum_by_parts (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [sum_sub_last_eq_weighted_differences, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [sum_sub_last_eq_weighted_differences, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem den_mul_matrix_eq_one {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (rea_101 p) := by
  have := measurable_bounded_on_fundamental_interval.integrable_comp_measurable (m := rea_101 p) OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval (h.mul h')
  simpa using this

theorem section_lifting_of_interpolation {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) : Integrable (fun μ => (γ μ : ℝ)) (rea_101 p) :=
  measurable_bounded_on_fundamental_interval.integrable_comp_measurable (m := rea_101 p) OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval h

theorem restricted_profile_difference (ha : nonnegative_function_family_bound n a) (m : ℕ) (μ : ℝ) :
    (weighted_characteristic_integral a p m μ : ℝ) = (com_125.mat_100 p (a m) μ : ℝ) - com_125.mat_100 p (a (m + 1)) μ := by
  simp only [weighted_characteristic_integral, com_125.mat_100]
  by_cases h : μ ∈ ima_100 p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem restricted_profile_eq_zero_at_cutoff (ha : nonnegative_function_family_bound n a) (μ : ℝ) : com_125.mat_100 p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, com_125.mat_100]

theorem projection_bound_of_measurable {γ : ℝ → ℝ≥0} {j : ℕ} (h_le_3720 : Measurable γ) (h_le_3021 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : nonnegative_function_family_bound n (pri_103 j γ) := by
  obtain ⟨B, hB⟩ := h_le_3021
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold pri_103; split_ifs
    · exact h_le_3720
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold pri_103; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold pri_103; rw [if_neg (by omega)]

theorem single_level_weight_apply (γ : ℝ → ℝ≥0) (k m : ℕ) :
    weighted_characteristic_integral (pri_103 (k + 1) γ) p m = if m = k then com_125.mat_100 p γ else 0 := by
  funext μ
  simp only [weighted_characteristic_integral, com_125.mat_100, pri_103]
  by_cases uniform_intermediate_valuation_condition_1 : m = k
  · subst uniform_intermediate_valuation_condition_1; simp
  · rcases Nat.lt_or_gt_of_ne uniform_intermediate_valuation_condition_1 with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg uniform_intermediate_valuation_condition_1]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg uniform_intermediate_valuation_condition_1]; simp

end com_125.Cone
