module
public import P.BilinearOperationBound_M26065
public import P.UniformizationUnitProd_M02455
import P.FamilyBoundSmulOfLe_M42432
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.MatrixFactorZero_M50049
import P.UniformizationRowSum_M79874
import P.ExistsColumnChoiceForDetProduct_M70893
import P.SiegelUniformizationCompEquiv_M13429

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

section Local

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

private theorem bounded_family_of_measurable_nat {f : ℝ → ℕ} (hfm : Measurable f) (pairing_neg_left : ∀ μ, f μ ≤ n) : com_125.nonnegative_function_family_bound n (IsSaturated_1.algebraic_independent_of_adjoin_eq_top f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    split_ifs <;> simp
  · unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := pairing_neg_left μ
    simp only [IsSaturated_1.algebraic_independent_of_adjoin_eq_top, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem sign_order_condition_smul_1 {f : ℝ → ℕ} (hfm : Measurable f) (pairing_neg_left : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : sign_order_condition_1 n (t • IsSaturated_1.sign_order_data_of_coefficients c f) := fun i => by
  have : (t • IsSaturated_1.sign_order_data_of_coefficients c f) i = (t * (c i : ℝ≥0)) • IsSaturated_1.algebraic_independent_of_adjoin_eq_top f := by
    funext j μ
    simp [IsSaturated_1.sign_order_data_of_coefficients, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact family_bound_smul_of_le (bounded_family_of_measurable_nat hfm pairing_neg_left) _

private theorem optional_residue_weight_reindex_1 {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) (g : residue_coordinate_space) {E : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) (u : marked_geometric_fiber) : g • optional_residue_weight S n a E u = optional_residue_weight S n a (prime_power_lift_condition_reindex g E) u := by
  cases u with
  | none => exact (com_125.Cone.equivariant_of_nonnegative_bounds S (fun i => ha _)).eqv g E hE
  | some w => exact (com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (witt_coefficient_submodule_membership.uniformization_int_smul hE _)

private theorem congruent_factor_equivariant {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (pairing_neg_left : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (IsSaturated_1.exists_congruent_factor S n ϖ m k f) := by
  intro g E hE
  have hT₁ := sign_order_condition_smul_1 hfm pairing_neg_left (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := sign_order_condition_smul_1 hfm pairing_neg_left (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold IsSaturated_1.exists_congruent_factor
  rw [smul_comm g ϖ⁻¹, smul_real_place_factor]
  refine congrArg (fun z => ϖ⁻¹ • real_place_factor p (IsSaturated_1.projective_residue_finset p) z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))) (funext fun v => ?_)
  unfold IsSaturated_1.theta_triple_profile
  split_ifs
  · exact optional_residue_weight_reindex_1 S hT₃ g hE _
  · exact optional_residue_weight_reindex_1 S hT₁ g hE _
  · exact optional_residue_weight_reindex_1 S hT₁ g hE _

end Local

theorem ball_scale_le (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {n : ℕ} (pairing_neg_left : ∀ i, f i ≤ n) (μ : ℝ) : ball_scale_bound_1 g f μ ≤ n := by
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.tendsto_centered_value_log i → μ ∈ g.tendsto_centered_value_log j → i = j := by
    intro i j μ hi hj
    by_contra eva_108
    rcases Nat.lt_or_gt_of_ne eva_108 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.beta_condition.le
        · exact g.inv_sq_pos.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.beta_condition.le
        · exact g.inv_sq_pos.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  unfold ball_scale_bound_1
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, h_loc_21171, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i h_loc_21171 fun j _ hji => if_neg fun h_loc_6509 => hji (hdisj j i μ h_loc_6509 hμ)]
    rw [if_pos hμ]
    exact pairing_neg_left i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem measurable_ball_scale (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : Measurable (ball_scale_bound_1 g f) := by
  unfold ball_scale_bound_1
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem ultrafilter_prime_weight_equiv {w : com_125.FlatUltrafilterModel} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} (pairing_neg_left : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (ultrafilter_prime_weight (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [ultrafilter_prime_weight, dif_pos h]
    exact congruent_factor_equivariant (w.sys P h) (measurable_ball_scale g f) (ball_scale_le g pairing_neg_left) m k γ _ (uniformization_unit_prod hE)
  · simp only [ultrafilter_prime_weight, dif_neg h]
    exact pri_109 γ

theorem finite_ball_degree_estimate {w : com_125.FlatUltrafilterModel} (n m : ℕ) (hmn : m ≤ n) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) (P : Nat.Primes) :
    Eqv (fun E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) n (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (com_125.Cone.equivariant_of_nonnegative_bounds (w.sys P h) fun i => family_bound_smul_of_le (finite_ball_weight_bound g hmn i₀ kl linear_approximation_filter _) _).eqv γ _
      (uniformization_unit_prod hE)
  · simp only [dif_neg h]
    exact pri_109 γ

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
