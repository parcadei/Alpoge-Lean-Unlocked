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
  funext t
  rw [coefficient_order_condition.configuration_step_apply]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact coefficient_order_condition.uniform_criterion_iff_congruent.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact coefficient_order_condition.uniform_criterion_iff_congruent.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let h_loc_8995 : local_residue_space prime_measure_index := fun n => if n ∈ I then ω n else ω' n
    have e₁ : exists_integral_tuple_of_valuation_bound I ω h_loc_8995 := coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => by simp [h_loc_8995, hn]
    have e₂ : exists_integral_tuple_of_valuation_bound I' h_loc_8995 ω' := coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => by
      simp [h_loc_8995, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem configuration_space.configuration_ne_boundary {I : Finset prime_measure_index} (hI : I.Nonempty) : configuration_space.F (exists_integral_tuple_of_valuation_bound I) ≠ .exists_bounded_local_ideal_expansion := by
  intro h
  have e := congrFun h 1
  norm_num [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := SizedAtLeastTwo.two_le n
  let ω : local_residue_space prime_measure_index := fun k => ⟨0, by have := SizedAtLeastTwo.two_le k; omega⟩
  let ω' : local_residue_space prime_measure_index := Function.update ω n ⟨1, by omega⟩
  have : exists_integral_tuple_of_valuation_bound I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (coefficient_order_condition.invariant_pair_approximation_iff.1 this n hn)
  simp [ω', ω] at this
  omega

namespace NormalizedMeasureModel
variable (m : NormalizedMeasureModel prime_measure_index)

abbrev differential_membership_iff (I : Finset prime_measure_index) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | int_102.GeneratedSublattice (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I) ι S}
abbrev top (I : Finset prime_measure_index) : m.M.F := m.F (.F (exists_integral_tuple_of_valuation_bound I))

variable {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}
theorem filtration_satisfies_family (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) : satisfies_submodule_family (m.differential_membership_iff I) (m.F x) :=
  fun a => int_102.GeneratedSublattice.gen ⟨x, a, hx, h, rfl⟩
theorem top_satisfies_submodule_family (I : Finset prime_measure_index) : satisfies_submodule_family (m.differential_membership_iff I) (m.top I) :=
  m.filtration_satisfies_family (configuration_space.chain_of_power_series_evaluation le_rfl) (configuration_space.filtration_of_evaluation_condition le_rfl)
theorem projection_action_eq_zero (I : Finset prime_measure_index) : (m.top I).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  ((configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).2.1 _ (configuration_space.chain_of_power_series_evaluation le_rfl)).1
theorem top_measure_singleton_eq_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).exists_computable_theta_level {a} = 0 :=
  m.rep.measure_singleton_eq_zero_1 configuration_chain_closed m.is_model_iff_integral_projective_family (configuration_space.chain_of_power_series_evaluation le_rfl) (configuration_space.configuration_ne_boundary hI) a
theorem filtration_lift_eq_smul_top (I : Finset prime_measure_index) (ϱ : ℝ≥0) : m.F (configuration_space.exists_bounded_local_ideal_expansion.lift ϱ I) = ϱ • m.top I := by
  rw [m.map_lift_configuration configuration_chain_closed.zero configuration_space.empty_configuration_filtration ϱ,
    (configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).1, MetricCone.box_zero_eq_top]
theorem top_add_lift_eq_lift_add (h : x.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) (hc : (x.lift ϱ I).ProjectiveKobayashiChain) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_lift_1 ϱ τ]
  exact (m.map_lift_configuration hc (h.lift h_loc_1054) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → configuration_space prime_measure_index) (β : κ → ℝ)

def index_pair_weight (I I' : Finset prime_measure_index) (ϱ h_loc_11591 : ℝ) : ℝ :=
  differentiable_at_jacobian_det v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_loc_11591 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem index_pair_weight_comm (ϱ h_loc_11591 : ℝ) : m.index_pair_weight v y y' β I I' ϱ h_loc_11591 = m.index_pair_weight v y' y β I' I h_loc_11591 ϱ :=
  congrArg (fun z => differentiable_at_jacobian_det v z β) (funext fun _ => MetricCone.binary_sum_comm _ _)

variable {v y y'} (wed_100 : integer_matrix_condition_4 v) (hd : Disjoint I I') (hy : ∀ i, (y i).FiniteLeftContinuousFiltration I) (hy' : ∀ i, (y' i).FiniteLeftContinuousFiltration I')
  {h_loc_3802 : ℝ} (h₀ : 0 ≤ h_loc_3802) (ch : ∀ ϱ ≥ h_loc_3802, ∀ i, ((y i).lift ϱ I).ProjectiveKobayashiChain) (ch' : ∀ ϱ ≥ h_loc_3802, ∀ i, ((y' i).lift ϱ I').ProjectiveKobayashiChain)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem theta_transform_union {ϱ : ℝ} (h_loc_1054 : h_loc_3802 ≤ ϱ) : m.index_pair_weight v y y' β I I' ϱ ϱ =
    configuration_measure m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : DerivationEmbeddingInvariance prime_measure_index ρ κ).transform_theta_relations (configuration_space.lift ϱ (I ∪ I'))) := by
  have h_loc_18401 := h₀.trans h_loc_1054
  rw [index_pair_weight, theta_functional_eq]
  refine congrArg (fun z => differentiable_at_jacobian_det v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [configuration_space.lift_add_union (hy i) (hy' i) hd h_loc_18401,
    m.add I I' _ _ (ch ϱ h_loc_1054 i) (ch' ϱ h_loc_1054 i) ((hy i).lift h_loc_18401) ((hy' i).lift h_loc_18401) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem lifted_family_sum_estimate {ϱ h_loc_11591 : ℝ} (h_loc_1054 : h_loc_3802 ≤ ϱ) (h_loc_5433 : h_loc_3802 ≤ h_loc_11591) (τ : ℝ≥0) :
    m.index_pair_weight v y y' β I I' (ϱ + τ) h_loc_11591 =
      differentiable_at_jacobian_det v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_loc_11591 I'))) β := by
  have h_loc_18401 := h₀.trans h_loc_1054
  rw [index_pair_weight]
  refine congrArg (fun z => differentiable_at_jacobian_det v z β) (funext fun i => ?_)
  rw [← m.top_add_lift_eq_lift_add (hy i) h_loc_18401 (ch ϱ h_loc_1054 i) τ]
  exact Fin_101.Indep.independent_sum_assoc (fun S hS T hT => m.prod I I' hd S T hS hT)
    (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _)
    ((m.top_satisfies_submodule_family I).smul (int_102.generated_sublattice_closed _) τ)
    (m.filtration_satisfies_family (ch ϱ h_loc_1054 i) ((hy i).lift h_loc_18401))
    (m.filtration_satisfies_family (ch' h_loc_11591 h_loc_5433 i) ((hy' i).lift (h₀.trans h_loc_5433)))

include wed_100
theorem index_pair_weight_antitone_left {ϱ σ h_loc_11591 : ℝ} (h_loc_1054 : h_loc_3802 ≤ ϱ) (hσ : ϱ ≤ σ) (h_loc_5433 : h_loc_3802 ≤ h_loc_11591) :
    m.index_pair_weight v y y' β I I' σ h_loc_11591 ≤ m.index_pair_weight v y y' β I I' ϱ h_loc_11591 := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := lifted_family_sum_estimate m (v := v) β hd hy hy' h₀ ch ch' h_loc_1054 h_loc_5433
  have uniform_bounds_of_local_estimates := add 0
  rw [NNReal.coe_zero, add_zero] at uniform_bounds_of_local_estimates
  rw [add, uniform_bounds_of_local_estimates]
  exact monotone_scaled_jacobian m.mass wed_100 (m.projection_action_eq_zero I) _ β (zero_le : 0 ≤ τ)

theorem index_pair_lower_bound {L : ℝ} (lim : Tendsto (fun ϱ => m.index_pair_weight v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ h_loc_11591 : ℝ}
    (h_loc_1054 : h_loc_3802 ≤ ϱ) (h_loc_5433 : h_loc_3802 ≤ h_loc_11591) : L ≤ m.index_pair_weight v y y' β I I' ϱ h_loc_11591 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop h_loc_11591] with s h₁ h₂
  calc _ ≤ m.index_pair_weight v y y' β I I' ϱ s :=
        index_pair_weight_antitone_left m β wed_100 hd hy hy' h₀ ch ch' h_loc_1054 h₁ (h_loc_5433.trans h₂)
    _ ≤ _ := by
        simpa only [index_pair_weight_comm m v y'] using index_pair_weight_antitone_left m β wed_100 hd.symm hy' hy h₀ ch' ch h_loc_5433 h₂ h_loc_1054

theorem differentiable_at_chart_composite {L : ℝ} (lim : Tendsto (fun ϱ => m.index_pair_weight v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_loc_1054 : h_loc_3802 ≤ ϱ) {η : ℝ} (B : NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') ϱ η) :
    differentiable_at_jacobian_det v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.index_pair_weight v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have uniform_bound_self_adjoint_integral_matrix := fun i => m.filtration_satisfies_family (ch ϱ h_loc_1054 i) ((hy i).lift ϱ.2)
  have exists_subst_hom_preserving_constant := fun i => m.filtration_satisfies_family (ch' ϱ h_loc_1054 i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, h_loc_3802 ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg h_loc_1054 τ.2
  refine ⟨B.lower wed_100 _ _ β uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant (fun σ i => ?_) L (fun τ σ => ?_), B.upper wed_100 _ _ β uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant⟩
  · convert m.filtration_satisfies_family (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.top_add_lift_eq_lift_add (hy' i) ϱ.2 (ch' ϱ h_loc_1054 i) σ
  · convert index_pair_lower_bound m β wed_100 hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => differentiable_at_jacobian_det v z β) (funext fun i => congrArg₂ MetricCone.box
      (m.top_add_lift_eq_lift_add (hy i) ϱ.2 (ch ϱ h_loc_1054 i) τ) (m.top_add_lift_eq_lift_add (hy' i) ϱ.2 (ch' ϱ h_loc_1054 i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : configuration_space prime_measure_index) : B.N.F :=
  if x = .exists_bounded_local_ideal_expansion then 0 else if x.FiniteLeftContinuousFiltration I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem weighted_fiber_estimate_zero_1 : approx B .exists_bounded_local_ideal_expansion = 0 := by
  simp [approx]

theorem approximation_satisfies_projective (h : x.FiniteLeftContinuousFiltration I) (hc : (x.lift ϱ I).ProjectiveKobayashiChain) : satisfies_submodule_family B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact satisfies_submodule_family.exists_bounded_local_ideal_expansion B.closed
  · exact B.steps _ (m.filtration_satisfies_family hc (h.lift ϱ.2))

theorem approximation_satisfies_submodule (hd : Disjoint I I') (h : x.FiniteLeftContinuousFiltration I') (hc : (x.lift ϱ I').ProjectiveKobayashiChain) :
    satisfies_submodule_family B.submodule_sets (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact satisfies_submodule_family.exists_bounded_local_ideal_expansion B.closed'
  · exact absurd (h1.coefficients_zero_of_linear_independent h hd) h0
  · exact B.steps' _ (m.filtration_satisfies_family hc (h.lift ϱ.2))

open Classical in
theorem dist_le_prime_weight_error (x : configuration_space prime_measure_index) :
    dist (approx B x) (B.G (m.F ((if x.FiniteLeftContinuousFiltration I then x else .exists_bounded_local_ideal_expansion).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.FiniteLeftContinuousFiltration I then .exists_bounded_local_ideal_expansion else x).lift ϱ I'))) ≤ 2 * η := by
  have eta_pos : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .exists_bounded_local_ideal_expansion
  ·
    subst h0
    simp only [ite_self, m.filtration_lift_eq_smul_top]
    have := MetricCone.dist_translate_scaled_sum (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [MetricCone.box_zero_eq_top, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.homogeneous_system_change_of_basis).trans_eq (two_mul η).symm)
  · by_cases h : x.FiniteLeftContinuousFiltration I
    · simp only [h0, h, ite_false, ite_true, m.filtration_lift_eq_smul_top, MetricCone.dist_add_right_1]
      linarith [B.homogeneous_system_change_of_basis]
    · simp only [h0, h, ite_false, m.filtration_lift_eq_smul_top, MetricCone.binary_sum_comm (B.G _), MetricCone.dist_add_right_1]
      linarith [B.small]

theorem normalized_measure_condition.finite_approximation_bound {J : prime_measure_space_type prime_measure_index} (blo_104 : m.normalized_measure_condition J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ)
    (hs : s.theta_value_entry_nonvanishing fun x => x.FiniteLeftContinuousFiltration I ∨ x.FiniteLeftContinuousFiltration I') :
    Tendsto (fun n => configuration_measure (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, wed_100⟩ := hs
  let y : κ → configuration_space prime_measure_index := fun i => if (s.x i).FiniteLeftContinuousFiltration I then s.x i else .exists_bounded_local_ideal_expansion
  let y' : κ → configuration_space prime_measure_index := fun i => if (s.x i).FiniteLeftContinuousFiltration I then .exists_bounded_local_ideal_expansion else s.x i
  have hy : ∀ i, (y i).FiniteLeftContinuousFiltration I := fun i => by
    by_cases h : (s.x i).FiniteLeftContinuousFiltration I <;> simp [y, h, configuration_space.empty_configuration_filtration]
  have hy' : ∀ i, (y' i).FiniteLeftContinuousFiltration I' := fun i => by
    by_cases h : (s.x i).FiniteLeftContinuousFiltration I <;> simp [y', h, configuration_space.empty_configuration_filtration, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).FiniteLeftContinuousFiltration I <;> simp [y, y', h, configuration_space.add_zero_and_zero_add, configuration_space.add_comm' configuration_space.exists_bounded_local_ideal_expansion]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).eventually_lift_projective_chain).and
    ((eventually_all.2 fun i => (hy' i).eventually_lift_projective_chain).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.index_pair_weight s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (blo_104 s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), wed_100⟩ fun i => (hx i).elim
      (·.finite_left_continuous_filtration_mono Finset.subset_union_left) (·.finite_left_continuous_filtration_mono Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ h_loc_1054
    rw [theta_transform_union m s.β hd hy hy' h₀ ch ch' h_loc_1054]
    simp only [hsum]
  have err (n : ℕ) : |configuration_measure (approx (B n)) s - differentiable_at_jacobian_det s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [theta_functional_eq]
    refine (jacobian_difference_le_sum_dist (B n).mass wed_100 _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => dist_le_prime_weight_error (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.index_pair_weight s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := differentiable_at_chart_composite m s.β wed_100 hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end NormalizedMeasureModel
end Ari_102
