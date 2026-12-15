module

public import P.EventuallyFixesFiltration_M19020

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102
open Had_100
namespace coprime_power_twist_height_bound

structure ApproximateStrongConcavity {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) : Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure PenalizedApproximateMaximum {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  height_bound_of_log_estimate : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ h_loc_7724 : F → ℝ} {y y' : F}

theorem ApproximateStrongConcavity.exists_penalized_approximate_maximum (h : ApproximateStrongConcavity 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, PenalizedApproximateMaximum 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, mab_100⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]

theorem PenalizedApproximateMaximum.fiber_diameter_bound (h : PenalizedApproximateMaximum 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕) (e : Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have height_bound_of_log_estimate := h.height_bound_of_log_estimate z hz
  have : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]

theorem PenalizedApproximateMaximum.dist_le_of_approx_minimizers (h : PenalizedApproximateMaximum 𝓕 π Λ ε Ψ y) (h' : PenalizedApproximateMaximum 𝓕 π Λ ε h_loc_7724 y') (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (exists_eval_growth_lipschitz : (Ψ y - h_loc_7724 y) - (Ψ y' - h_loc_7724 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s₁ := h.height_bound_of_log_estimate y' h'.mem
  have s₂ := h'.height_bound_of_log_estimate y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε / Λ)
  set α := a / Λ
  have he : e ^ 2 * Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα : α * Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have exists_hermitian_quadratic_potential : t ^ 2 ≤ 2 * α * t + (4 * e) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2 * α * t + (4 * e) ^ 2) * Λ = 2 * (α * Λ) * t + 16 * (e ^ 2 * Λ) by ring, he, hα]
    linarith
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have α0 : 0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! exi_138
  nlinarith [mul_pos (sub_pos.2 exi_138) (show 0 < t + 4 * e by linarith), mul_nonneg α0 e0]
end Metric

variable {X : Type} [MetricSpace X] [Had_100 X] [MulAction (configuration_permutation_subgroup prime_measure_index) X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X]
  (fix : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty)
include fix

theorem projection_mem_filtration (Z : RelationTerm prime_measure_index) (p : X) : proj (eventually_fixes_filtration X Z) p ∈ eventually_fixes_filtration X Z :=
  ((bounded_lie_equations _ p).choose_spec (fixed_filtration_closed_convex fix Z)).1

theorem dist_projection_le_triangle (Z : RelationTerm prime_measure_index) (p q : X) :
    dist p (proj (eventually_fixes_filtration X Z) p) ≤ dist p q + dist q (proj (eventually_fixes_filtration X Z) q) := by
  have mab_100 := ((bounded_lie_equations _ p).choose_spec (fixed_filtration_closed_convex fix Z)).2 _ (projection_mem_filtration fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) mab_100

theorem projection_distance_sq_bound {β : Type} (J : β → Finset prime_measure_index) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (s.inf' hs J))) p) ^ 2 ≤ ∑ i ∈ s, dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (dist_proj_sq_bound fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem inf_erased_unions_empty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset prime_measure_index}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj

theorem configuration_smul_mem {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset prime_measure_index}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X} (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : configuration_permutation_subgroup prime_measure_index, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_arg_8566 : ∀ (g : configuration_permutation_subgroup prime_measure_index) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (labelled_row_relation : ∀ s, ApproximateStrongConcavity 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (exists_eval_growth_lipschitz : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  choose y hy using fun s => (labelled_row_relation s).exists_penalized_approximate_maximum ne hε
  have orbit : ∀ s, dist (π (y s)) (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (s.biUnion I))) (π (y s))) ≤ 4 * √(ε / Λ) := fun s =>
    dist_proj_le_of_displacement fix _ _ _ fun g hg => by
      rw [← h_arg_8566, dist_comm]
      exact (hy s).fiber_diameter_bound hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound ∅)) (π (y .univ)),
    fixed_locus_empty (X := X) ▸ projection_mem_filtration fix _ _, ?_⟩
  rw [← inf_erased_unions_empty hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (projection_distance_sq_bound fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have mab_100 := (hy .univ).dist_le_of_approx_minimizers (hy (Finset.univ.erase i)) hΛ hε.le ha (exists_eval_growth_lipschitz i _ (hy _).mem _ (hy _).mem)
  linarith [dist_projection_le_triangle fix (exists_integral_tuple_of_valuation_bound ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]

end coprime_power_twist_height_bound
end Ari_102
