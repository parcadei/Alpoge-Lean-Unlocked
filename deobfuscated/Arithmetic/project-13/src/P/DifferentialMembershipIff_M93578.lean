module

public import P.ExistsBoundedLocalIdealExpansion_M21534
public import P.ConfigurationMeasureData_M64361
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Fin_101

theorem configuration_space.FiniteLeftContinuousFiltration.coefficients_zero_of_linear_independent {x : configuration_space prime_measure_index} {I I' : Finset prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : x = .exists_bounded_local_ideal_expansion := by
  have h₀ := h.intertwining_of_right_inverse h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [coefficient_order_condition.configuration_step_apply]
  split_ifs with ht
  · rw [h₀.neg t ht, coefficient_order_condition.exceptional_empty, inf_bot_eq]
  · exact top_unique (coefficient_order_condition.valuation_bound_empty_eq_top.ge.trans (h₀.pos t (not_le.1 ht)))

theorem configuration_space.configuration_ne_boundary {I : Finset prime_measure_index} (hI : I.Nonempty) : configuration_space.F (exists_integral_tuple_of_valuation_bound I) ≠ .exists_bounded_local_ideal_expansion := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : exists_integral_tuple_of_valuation_bound I = ⊤ := by simpa [configuration_space.F, configuration_space.exists_bounded_local_ideal_expansion, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : exists_integral_tuple_of_valuation_bound I (fun _ => 0) fun k => ⟨1, SizedAtLeastTwo.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using coefficient_order_condition.invariant_pair_approximation_iff.1 h₂ n hn

namespace NormalizedMeasureModel
variable (m : NormalizedMeasureModel prime_measure_index)

abbrev differential_membership_iff (I : Finset prime_measure_index) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | int_102.GeneratedSublattice (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I) ι S}
abbrev top (I : Finset prime_measure_index) : m.M.F := m.F (.F (exists_integral_tuple_of_valuation_bound I))

variable {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}
theorem filtration_satisfies_family (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) : satisfies_submodule_family (m.differential_membership_iff I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem top_satisfies_submodule_family (I : Finset prime_measure_index) : satisfies_submodule_family (m.differential_membership_iff I) (m.top I) :=
  m.filtration_satisfies_family (configuration_space.chain_of_power_series_evaluation le_rfl) (configuration_space.filtration_of_evaluation_condition le_rfl)
theorem projection_action_eq_zero (I : Finset prime_measure_index) : (m.top I).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (m.rep.projection_coloring_eq configuration_chain_closed m.is_model_iff_integral_projective_family (configuration_space.chain_of_power_series_evaluation le_rfl)).1
theorem top_measure_singleton_eq_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).exists_computable_theta_level {a} = 0 :=
  m.rep.measure_singleton_eq_zero_1 configuration_chain_closed m.is_model_iff_integral_projective_family (configuration_space.chain_of_power_series_evaluation le_rfl) (configuration_space.configuration_ne_boundary hI) a
theorem filtration_lift_eq_smul_top (I : Finset prime_measure_index) (ϱ : ℝ≥0) : m.F (configuration_space.exists_bounded_local_ideal_expansion.lift ϱ I) = ϱ • m.top I := by
  rw [m.map_lift_configuration configuration_chain_closed.zero configuration_space.empty_configuration_filtration, m.rep.zero, box_zero_eq_top]
theorem top_add_lift_eq_lift_add (h : x.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) (hc : (x.lift ϱ I).ProjectiveKobayashiChain) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_lift_1, m.map_lift_configuration hc (h.lift h_loc_1054)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → configuration_space prime_measure_index) (β : κ → ℝ)

def index_pair_weight (I I' : Finset prime_measure_index) (ϱ h_loc_11591 : ℝ) : ℝ :=
  differentiable_at_jacobian_det v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_loc_11591 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem index_pair_weight_comm (ϱ h_loc_11591 : ℝ) : m.index_pair_weight v y y' β I I' ϱ h_loc_11591 = m.index_pair_weight v y' y β I' I h_loc_11591 ϱ := by
  simp only [index_pair_weight, binary_sum_comm (m.F ((y _).lift ϱ I))]

variable {v y y'} (wed_100 : integer_matrix_condition_4 v) (hd : Disjoint I I') (hy : ∀ i, (y i).FiniteLeftContinuousFiltration I) (hy' : ∀ i, (y' i).FiniteLeftContinuousFiltration I')
  {h_loc_3802 : ℝ} (h₀ : 0 ≤ h_loc_3802) (ch : ∀ ϱ ≥ h_loc_3802, ∀ i, ((y i).lift ϱ I).ProjectiveKobayashiChain) (ch' : ∀ ϱ ≥ h_loc_3802, ∀ i, ((y' i).lift ϱ I').ProjectiveKobayashiChain)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem theta_transform_union {ϱ : ℝ} (h_loc_1054 : h_loc_3802 ≤ ϱ) : m.index_pair_weight v y y' β I I' ϱ ϱ =
    configuration_measure m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : DerivationEmbeddingInvariance prime_measure_index ρ κ).transform_theta_relations (configuration_space.lift ϱ (I ∪ I'))) := by
  rw [theta_functional_eq, index_pair_weight]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ h_loc_1054 i) (ch' ϱ h_loc_1054 i) ((hy i).lift (h₀.trans h_loc_1054)) ((hy' i).lift (h₀.trans h_loc_1054)) hd,
    ← configuration_space.lift_add_union (hy i) (hy' i) hd (h₀.trans h_loc_1054)]
  rfl

include wed_100
theorem index_pair_weight_antitone_left {ϱ σ h_loc_11591 : ℝ} (h_loc_1054 : h_loc_3802 ≤ ϱ) (hσ : ϱ ≤ σ) (h_loc_5433 : h_loc_3802 ≤ h_loc_11591) :
    m.index_pair_weight v y y' β I I' σ h_loc_11591 ≤ m.index_pair_weight v y y' β I I' ϱ h_loc_11591 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := jacobian_det_projection_bound m.mass wed_100 (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_loc_11591 I')) β
  rw [Mri_100.residue_weight_eq_succ, projection_action_eq_zero, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [index_pair_weight]
  congr 1
  funext i
  rw [← m.top_add_lift_eq_lift_add (hy i) (h₀.trans h_loc_1054) (ch ϱ h_loc_1054 i)]
  exact Indep.independent_sum_assoc (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _)
    ((m.top_satisfies_submodule_family I).smul (int_102.generated_sublattice_closed _) τ) (m.filtration_satisfies_family (ch ϱ h_loc_1054 i) ((hy i).lift (h₀.trans h_loc_1054)))
    (m.filtration_satisfies_family (ch' h_loc_11591 h_loc_5433 i) ((hy' i).lift (h₀.trans h_loc_5433)))

theorem index_pair_lower_bound {L : ℝ} (lim : Tendsto (fun ϱ => m.index_pair_weight v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ h_loc_11591 : ℝ}
    (h_loc_1054 : h_loc_3802 ≤ ϱ) (h_loc_5433 : h_loc_3802 ≤ h_loc_11591) : L ≤ m.index_pair_weight v y y' β I I' ϱ h_loc_11591 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop h_loc_11591] with σ h h'
  refine (m.index_pair_weight_antitone_left β wed_100 hd hy hy' h₀ ch ch' h_loc_1054 h (h_loc_5433.trans h')).trans ?_
  rw [index_pair_weight_comm, m.index_pair_weight_comm v y]
  exact m.index_pair_weight_antitone_left β wed_100 hd.symm hy' hy h₀ ch' ch h_loc_5433 h' h_loc_1054

theorem differentiable_at_chart_composite {L : ℝ} (lim : Tendsto (fun ϱ => m.index_pair_weight v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_loc_1054 : h_loc_3802 ≤ ϱ) {η : ℝ} (B : NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') ϱ η) :
    differentiable_at_jacobian_det v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.index_pair_weight v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.filtration_satisfies_family (ch ϱ h_loc_1054 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.filtration_satisfies_family (ch' ϱ h_loc_1054 i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, h_loc_3802 ≤ ϱ + σ := fun σ => h_loc_1054.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower wed_100 _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper wed_100 _ _ β s s'⟩
  · rw [m.top_add_lift_eq_lift_add (hy' i) ϱ.coe_nonneg (ch' ϱ h_loc_1054 i)]
    exact m.filtration_satisfies_family (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.top_add_lift_eq_lift_add (hy i) ϱ.coe_nonneg (ch ϱ h_loc_1054 i),
      fun i => m.top_add_lift_eq_lift_add (hy' i) ϱ.coe_nonneg (ch' ϱ h_loc_1054 i)]
    exact m.index_pair_lower_bound β wed_100 hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : configuration_space prime_measure_index) : B.N.F :=
  if x = .exists_bounded_local_ideal_expansion then 0 else if x.FiniteLeftContinuousFiltration I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem weighted_fiber_estimate_zero_1 : approx B .exists_bounded_local_ideal_expansion = 0 := ite_eq_left rfl

theorem approximation_satisfies_projective (h : x.FiniteLeftContinuousFiltration I) (hc : (x.lift ϱ I).ProjectiveKobayashiChain) : satisfies_submodule_family B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.exists_bounded_local_ideal_expansion B.closed, B.steps _ (m.filtration_satisfies_family hc (h.lift ϱ.coe_nonneg))]

theorem approximation_satisfies_submodule (hd : Disjoint I I') (h : x.FiniteLeftContinuousFiltration I') (hc : (x.lift ϱ I').ProjectiveKobayashiChain) :
    satisfies_submodule_family B.submodule_sets (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.exists_bounded_local_ideal_expansion B.closed', absurd (h₁.coefficients_zero_of_linear_independent h hd) h₀,
    B.steps' _ (m.filtration_satisfies_family hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem dist_le_prime_weight_error (x : configuration_space prime_measure_index) :
    dist (approx B x) (B.G (m.F ((if x.FiniteLeftContinuousFiltration I then x else .exists_bounded_local_ideal_expansion).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.FiniteLeftContinuousFiltration I then .exists_bounded_local_ideal_expansion else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.homogeneous_system_change_of_basis
  have h₃ := (matrix_norm_nonneg _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := dist_translate_scaled_sum 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [box_zero_eq_top, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [filtration_lift_eq_smul_top, filtration_lift_eq_smul_top]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ configuration_space.empty_configuration_filtration) h
  · rw [filtration_lift_eq_smul_top, dist_add_right_1]; linarith
  · rw [filtration_lift_eq_smul_top, binary_sum_comm, dist_add_right_1]; linarith

theorem normalized_measure_condition.finite_approximation_bound {J : prime_measure_space_type prime_measure_index} (blo_104 : m.normalized_measure_condition J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ)
    (hs : s.theta_value_entry_nonvanishing fun x => x.FiniteLeftContinuousFiltration I ∨ x.FiniteLeftContinuousFiltration I') :
    Tendsto (fun n => configuration_measure (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have wed_100 : integer_matrix_condition_4 v := hs.2
  set y : κ → configuration_space prime_measure_index := fun i => if (x i).FiniteLeftContinuousFiltration I then x i else .exists_bounded_local_ideal_expansion with hy₀
  set y' : κ → configuration_space prime_measure_index := fun i => if (x i).FiniteLeftContinuousFiltration I then .exists_bounded_local_ideal_expansion else x i with h_loc_15600
  have hy : ∀ i, (y i).FiniteLeftContinuousFiltration I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, configuration_space.empty_configuration_filtration]
  have hy' : ∀ i, (y' i).FiniteLeftContinuousFiltration I' := fun i => by
    simp only [h_loc_15600]; split_ifs with h
    exacts [configuration_space.empty_configuration_filtration, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, h_loc_15600]; split_ifs
    exacts [configuration_space.add_zero_and_zero_add _, (configuration_space.add_comm' _ _).trans (configuration_space.add_zero_and_zero_add _)]
  have on : DerivationEmbeddingInvariance.power_series_evaluation_condition ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨h_loc_3802, h_arg_14460⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).eventually_lift_projective_chain).and
      (eventually_all.2 fun i => (hy' i).eventually_lift_projective_chain)))
  have h₀ := (h_arg_14460 h_loc_3802 le_rfl).1
  have ch := fun ϱ h => (h_arg_14460 ϱ h).2.1
  have ch' := fun ϱ h => (h_arg_14460 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.index_pair_weight v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (blo_104 ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, wed_100⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop h_loc_3802] with ϱ h_loc_1054
    rw [m.theta_transform_union β hd hy hy' h₀ ch ch' h_loc_1054, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have mab_100 : ∀ n : ℕ, |configuration_measure (approx (B n)) ⟨v, x, β⟩ - differentiable_at_jacobian_det v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [theta_functional_eq]
    refine (jacobian_difference_le_sum_dist (B n).mass wed_100 _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => dist_le_prime_weight_error (B n) (x i)
  have fil_101 : ∀ᶠ n : ℕ in atTop, h_loc_3802 ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop h_loc_3802
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [fil_101] with n hn
    have h₁ := (m.differentiable_at_chart_composite β wed_100 hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (mab_100 n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [fil_101] with n hn
    have h₁ := (m.differentiable_at_chart_composite β wed_100 hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (mab_100 n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end NormalizedMeasureModel
end Ari_102
