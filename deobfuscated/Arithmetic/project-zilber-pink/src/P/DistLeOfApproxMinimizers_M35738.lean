module

public import P.EventuallyFixesFiltration_M19020

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102
open Had_100
namespace coprime_power_twist_height_bound

structure ApproximateStrongConcavity {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure PenalizedApproximateMaximum {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  height_bound_of_log_estimate : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ h_loc_7724 : F → ℝ} {y y' : F}

theorem ApproximateStrongConcavity.exists_penalized_approximate_maximum (h : ApproximateStrongConcavity 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, PenalizedApproximateMaximum 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, exi_138⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem PenalizedApproximateMaximum.fiber_diameter_bound (h : PenalizedApproximateMaximum 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.height_bound_of_log_estimate z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem PenalizedApproximateMaximum.dist_le_of_approx_minimizers (h : PenalizedApproximateMaximum 𝓕 π Λ ε Ψ y) (h' : PenalizedApproximateMaximum 𝓕 π Λ ε h_loc_7724 y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (exists_eval_growth_lipschitz : (Ψ y - h_loc_7724 y) - (Ψ y' - h_loc_7724 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.height_bound_of_log_estimate y' h'.mem
  have s2 := h'.height_bound_of_log_estimate y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have tendsto_inv_pow_at_top_zero := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have analytic_complexity_bound : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left analytic_complexity_bound (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [Had_100 X] [MulAction (configuration_permutation_subgroup prime_measure_index) X]
  [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X]
  (fix : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty)
include fix

theorem projection_mem_filtration (Z : RelationTerm prime_measure_index) (p : X) : proj (eventually_fixes_filtration X Z) p ∈ eventually_fixes_filtration X Z :=
  proj_mem (fixed_filtration_closed_convex fix Z) p

theorem dist_projection_le_triangle (Z : RelationTerm prime_measure_index) (p q : X) :
    dist p (proj (eventually_fixes_filtration X Z) p) ≤ dist p q + dist q (proj (eventually_fixes_filtration X Z) q) :=
  (dist_proj_le (fixed_filtration_closed_convex fix Z) p (projection_mem_filtration fix Z q)).trans (dist_triangle _ _ _)

theorem projection_distance_sq_bound {β : Type} (J : β → Finset prime_measure_index) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (dist_proj_sq_bound fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem inf_erased_unions_empty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset prime_measure_index}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem configuration_smul_mem {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset prime_measure_index} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : configuration_permutation_subgroup prime_measure_index, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_arg_8566 : ∀ (g : configuration_permutation_subgroup prime_measure_index) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (labelled_row_relation : ∀ s, ApproximateStrongConcavity 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (exists_eval_growth_lipschitz : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (labelled_row_relation .univ).exists_penalized_approximate_maximum ne hε
  have mab_100 : ∀ i, dist (π y) (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (labelled_row_relation (Finset.univ.erase i)).exists_penalized_approximate_maximum ne hε
    have orbit := dist_proj_le_of_displacement fix (exists_integral_tuple_of_valuation_bound ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← h_arg_8566, dist_comm]
        exact hy'.fiber_diameter_bound hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [dist_projection_le_triangle fix (exists_integral_tuple_of_valuation_bound ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.dist_le_of_approx_minimizers hy' hΛ hε.le ha (exists_eval_growth_lipschitz i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound ∅)) (π y), ?_, ?_⟩
  · rw [← fixed_locus_empty]
    exact projection_mem_filtration fix _ _
  have eval_sum_smul_basis := projection_distance_sq_bound fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [inf_erased_unions_empty hI] at eval_sum_smul_basis
  refine eval_sum_smul_basis.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (mab_100 i) 2).trans ?_)
  simp

end coprime_power_twist_height_bound
end Ari_102
