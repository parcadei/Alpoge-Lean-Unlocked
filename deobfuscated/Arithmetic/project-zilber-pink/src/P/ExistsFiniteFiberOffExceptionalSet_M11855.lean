module

public import P.ExistsFractionOfAdjoinEq_M48059

import P.PrimeMeasureConditionIff_M99320

import P.InvFunApplyProjectiveLift_M19633

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (MeasureUltralimitData average_pairing_and_variance reduce_finsupp_mod_prime linear_independent_of_local_matrix)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.MeasureUltralimitData
export _root_.Ari_102.PrimeLocalAnalysis.MeasureUltralimitData (transfer_dist_and_add_of_eventually_additive)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.MeasureUltralimitData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
export _root_.Ari_102.PrimeLocalAnalysis.BoxCone (exists_seq_lift_with_algebraic_extension)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 ResidueLinearAlgebra

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem uniformization_even_coordinates (g : fib_100 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    siegel_uniformization_1 fun ω α => even_coordinate_form (exists_fraction_of_adjoin_eq g (i α)) ω :=
  siegel_uniformization_torsion_orbit_sum even_embedding g i

theorem even_embedding_coordinate_form (g : fib_100 p j) (l : ℕ) : (fiber_nilpotent_generators_1 even_embedding g l).Is (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) :=
  reindexed_orbit_condition even_embedding g l

theorem uniformization_of_reduction_ne_zero {a : weighted_polynomial_submodule_of_lattice_pairs p j} (h : reduce_finsupp_mod_prime a ≠ 0) : siegel_uniformization_1 (even_coordinate_form a) := by
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : exists_fraction_of_adjoin_eq g 0 = a)]
  exact uniformization_of_reindexed_orbit even_embedding g 0

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)

include h hG

private theorem reindexed_weight_eq_sum_mul {g : fib_100 p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) = (β.sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) := by
  have hN := lift_condition_of_prime_power_window h hG
  show matrix_family_bilinear_form (V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [generated_space_eq hN hg]
  exact weighted_pairing_eq_total_mul hN hβ

private theorem weighted_pairing_eq_sum_mul {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) = (β.sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) :=
  reindexed_weight_eq_sum_mul h hG hg hβ

private theorem pairing_reindexed_weight {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (β v)) := by
  have hn := lift_condition_of_prime_power_window h hG
  have hk : lifting_coefficient_condition G d ∈ reindexed_fiber_set W even_embedding g := Set.mem_of_eq_of_mem (generated_space_eq hn hg) (mem_reindexed_fiber hn.equivariant_filtration_assignment_of_approx.eqv)
  refine ((fiber_generator_pairing_bound even_embedding g C β).independent_sum_matrix_estimate _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((prime_power_scaling_reindex even_embedding g (β v)).independent_sum_matrix_estimate _ hk).symm

theorem fiber_reduction_congr (g g' : fib_100 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' s')) :
    fiber_reduction_term G g s = fiber_reduction_term G g' s' :=
  span_eq_implies_subspace_eq (ι := even_embedding) (lift_condition_of_prime_power_window h hG) e

theorem lifting_coefficient_eq_fiber_term (g : fib_100 p j) : ∀ᶠ d in atTop, (fiber_subobject_action W j).adjoint_sub_eq_smul_imaginary_unit g (lifting_coefficient_condition G d) = lifting_coefficient_condition G d ∧ lifting_coefficient_condition G d = fiber_reduction_term G g (Finset.range d) := by
  have hN := lift_condition_of_prime_power_window h hG
  filter_upwards [finitary_linear_group.eventually_finitary_condition g] with d hd
  have hr := generated_space_eq (ι := even_embedding) hN hd
  refine ⟨?_, hr⟩
  rw [fiber_action_eq_lie_smul]
  show lie_representation_of_adjoint_generation _ even_embedding g • V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d) = V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d)
  rw [smul_orbit_eq_mul hN.equivariant_filtration_assignment_of_approx.eqv, mul_one, hr]

theorem weight_reindex_even (g : fib_100 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) = (β.sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) := by
  filter_upwards [eventually_generated_and_support g β] with d hd
  exact reindexed_weight_eq_sum_mul h hG hd.1 hd.2

theorem weighted_bilinear_form_bound {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : fiber_weight_condition d g β u) : matrix_family_bilinear_form (lifting_coefficient_condition G d) u ≤ matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) := by
  rw [reindexed_weight_eq_sum_mul h hG hg hβ]
  exact pairing_le_total_weight_mul (lift_condition_of_prime_power_window h hG) hg hβ hu

theorem compare_generated_weighted_elements {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : fiber_weight_condition d g β u) (hu' : fiber_weight_condition d g β' u')
    (e : matrix_family_bilinear_form (lifting_coefficient_condition G d) u = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β)) (e' : matrix_family_bilinear_form (lifting_coefficient_condition G d) u' = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β')) :
    fiber_weight_condition d g (β + β') (u ⊞₂ u') ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d) (u ⊞₂ u') = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (β + β')) ∧
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (u ⊞₂ u') = matrix_family_bilinear_form (lifting_coefficient_condition G d) u + matrix_family_bilinear_form (lifting_coefficient_condition G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := ResidueLinearAlgebra.compare_generated_weighted_elements hu hu'
  have up := weighted_bilinear_form_bound h hG hg hs P
  have low : matrix_family_bilinear_form (lifting_coefficient_condition G d) u + matrix_family_bilinear_form (lifting_coefficient_condition G d) u' ≤ matrix_family_bilinear_form (lifting_coefficient_condition G d) (u ⊞₂ u') := by
    exact pairing_box_add_of_opposite (lifting_coefficient_condition G d) u u'
  have t := reindexed_weight_eq_sum_mul h hG hg hs
  rw [reindexed_weight_eq_sum_mul h hG hg hβ] at e
  rw [reindexed_weight_eq_sum_mul h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem fiber_weight_even_embedding (g : fib_100 p j) (β : ℕ →₀ ℝ) : fiber_weight_condition_1 G g β (reindexed_weighted_element W even_embedding g β) :=
  (eventually_generated_and_support g β).mono fun _ hd => ⟨fiber_weight_condition_reindex hd.1 hd.2, rfl⟩

theorem fiber_weight_zero (g : fib_100 p j) {y : W.M.F} (hy : prime_level_condition_1 p j y) : fiber_weight_condition_1 G g 0 y := by
  have hN := lift_condition_of_prime_power_window h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [finitary_linear_group.eventually_finitary_condition g] with d hd
  refine ⟨fibre_weight_zero_of_prime_level ⟨I, hI, hO⟩, ?_⟩
  rw [reindexed_weight_zero, bilinear_form_zero_right]
  show matrix_family_bilinear_form (V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [generated_space_eq hN hd]
  exact bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges (fun l => hO _) d).symm (filtration_mem_polar hN.equivariant_filtration_assignment_of_approx) (depends_on_prime_indices hN.equivariant_filtration_assignment_of_approx.eqv hd) hI

theorem fiber_single_of_pairing_eq (g : fib_100 p j) (i : ℕ) {x : ReductionCompatible W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • witt_lift_matrix_condition W E)
    (hip : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (x L) (G.up (j + 1) L) = ϱ * (j * det_scaled_evaluations_eq_smul η)) :
    fiber_weight_condition_1 G g (Finsupp.single i ϱ) (x (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  have hN := lift_condition_of_prime_power_window h hG
  filter_upwards [(finitary_linear_group.eventually_finitary_condition g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨coordinate_form_eq_pairing hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have h_loc_24651 := uniformization_of_reindexed_orbit even_embedding g i
  rw [reindexed_weight_eq_sum_mul h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ h_loc_24651, matrix_family_pairing_comm (x (exists_homogeneous_of_bounded_polynomial even_embedding g i))]
  show matrix_family_bilinear_form (V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [generated_space_eq hN hd]
  exact subspace_pairing_eq_orbit_pairing hN.equivariant_filtration_assignment_of_approx (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ h_loc_24651, hσ]

theorem fiber_weight_condition_1.box {g : fib_100 p j} {β β'} {u u' : W.M.F} (hu : fiber_weight_condition_1 G g β u) (hu' : fiber_weight_condition_1 G g β' u') :
    fiber_weight_condition_1 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_generated_and_support g β, eventually_generated_and_support g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (Ari_102.PrimeLocalAnalysis.compare_generated_weighted_elements h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem fiber_weight_condition_1.smul {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) (c : ℝ≥0) : fiber_weight_condition_1 G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨fiber_weight_condition_smul hp c, by rw [specialization_scale, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, e]⟩

theorem fiber_weight_condition_1.invariant_family_of_coefficient_bounds {g : fib_100 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, fiber_weight_condition_1 G g β (u i)) (N : ℕ) : fiber_weight_condition_1 G g β (disjoint_average_norm_dist_bounds u N) := by
  have off : ∀ i, prime_power_level_avoidance p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), fiber_weight_condition d g β (u i) ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d) (u i) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, eventually_generated_and_support g β] with d hd ⟨hg, hβ⟩
  have P := fiber_weight_condition_average off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (weighted_bilinear_form_bound h hG hg hβ P) ?_⟩
  have low := (average_pairing_and_variance u N).1 (lifting_coefficient_condition G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [matrix_family_pairing_comm, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [matrix_family_pairing_comm (reindexed_weighted_element W even_embedding g β) (lifting_coefficient_condition G d), matrix_family_pairing_comm (disjoint_average_norm_dist_bounds u N) (lifting_coefficient_condition G d)]

theorem fiber_weight_condition_1.exi_113 {g : fib_100 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, fiber_weight_condition_1 G g (β v) (z v)) (s) :
    fiber_weight_condition_1 G g (∑ v ∈ C, β v) (real_place_factor p C z s) := by
  have ev := (eventually_generated_and_support g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v wed_100 =>
    (hz v wed_100).and (eventually_generated_and_support g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, wed_100⟩
  have P := fiber_weight_condition_sum (fun v hv' => (wed_100 v hv').1.1) s
  refine ⟨P, le_antisymm (weighted_bilinear_form_bound h hG hd hs P) ?_⟩
  rw [reindexed_weight_eq_sum_mul h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sum_pairing_le_place_factor _)
  rw [(wed_100 v hv').1.2, reindexed_weight_eq_sum_mul h hG hd (wed_100 v hv').2.2]

theorem fiber_weight_condition_1.move {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) (g' : fib_100 p j) :
    fiber_weight_condition_1 G (g' * g) β (lie_representation_of_adjoint_generation _ even_embedding g' • u) := by
  have hN := lift_condition_of_prime_power_window h hG
  filter_upwards [hu, eventually_generated_and_support g β, finitary_linear_group.eventually_finitary_condition g', finitary_linear_group.eventually_finitary_condition (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' h_loc_21113
  refine ⟨fiber_weight_condition_mul hd hβ hd' hp, ?_⟩
  have fix : lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g' • lifting_coefficient_condition G d = lifting_coefficient_condition G d := by
    show lie_representation_of_adjoint_generation _ even_embedding g' • V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d) = V even_embedding (ReductionCompatible.up (j + 1) G) 1 (Finset.range d)
    rw [smul_orbit_eq_mul hN.equivariant_filtration_assignment_of_approx.eqv, mul_one, ← generated_space_eq hN hd']
  rw [reindexed_weight_eq_sum_mul h hG h_loc_21113 hβ, ← reindexed_weight_eq_sum_mul h hG hd hβ, ← e, ← bilinear_form_smul_invariant_1 (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g') (lifting_coefficient_condition G d) u, fix]

theorem fiber_weight_condition_1.congr {g g' : fib_100 p j} {β β'} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) (e : reindexed_weighted_element W even_embedding g β = reindexed_weighted_element W even_embedding g' β') :
    fiber_weight_condition_1 G g' β' u := by
  filter_upwards [hu, eventually_generated_and_support g β, eventually_generated_and_support g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := smul_reindexed_weighted_element W j d
  have hO : reindexed_weighted_element W scale_embedding g β = reindexed_weighted_element W scale_embedding g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, h_le_267, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, h_le_267, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem fiber_weight_of_span_eq (g g' : fib_100 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : reindexed_weighted_element W even_embedding g β = reindexed_weighted_element W even_embedding g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have definable_of_prime_presentations : ∀ {g g' : fib_100 p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' s') → observable_relation (fun ω (l : s) => exists_homogeneous_of_bounded_polynomial even_embedding g l ω) fun ω (l : s') => exists_homogeneous_of_bounded_polynomial even_embedding g' l ω :=
    fun e ω ω' hz => funext fun l => quadratic_orbit_observable (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', specialization_scale, specialization_scale, single_coordinate_valuation, single_coordinate_valuation, valuation_matrix_eq_of_same_fibers (definable_of_prime_presentations e) (definable_of_prime_presentations e.symm)]

theorem fiber_closed_box_cone (g : fib_100 p j) : BoxCone (local_model_submodule_2 G g) ∧ IsClosed (local_model_submodule_2 G g) := by
  refine ⟨BoxCone.exists_seq_lift_with_algebraic_extension ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, fiber_weight_condition_1.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, fiber_weight_condition_1.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [reindexed_weight_zero] using fiber_weight_even_embedding h hG g 0

private theorem coefficient_pairing_formula {g : fib_100 p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) :
    ∀ᶠ d in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G d) u = (β.sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) :=
  (hu.and (weight_reindex_even h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G))

theorem fiber_map_dist_and_add {g : fib_100 p j} {u u' : W.M.F} (hu : u ∈ local_model_submodule_2 G g) (hu' : u' ∈ local_model_submodule_2 G g) :
    dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' ∧ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ u') = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u' ∧
      matrix_family_bilinear_form (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = matrix_family_bilinear_form u u' := by
  set S : Set W.M.F := {u | ∃ β, fiber_weight_condition_1 G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit x.1) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (MeasureUltralimitData.transfer_dist_and_add_of_eventually_additive T ?_).1
    filter_upwards [coefficient_pairing_formula h hG hx, coefficient_pairing_formula h hG hy, coefficient_pairing_formula h hG (fiber_weight_condition_1.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit x.1) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.transfer_invariant_valuation_predicate.action_map_lipschitz.continuous; fun_prop) continuous_dist hmem
  have hip : matrix_family_bilinear_form (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = matrix_family_bilinear_form u u' := by
    have e := dist_sq_eq_symm_integral (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u')
    have e' := dist_sq_eq_symm_integral u u'
    rw [hdist, T.transfer_invariant_valuation_predicate.integral_test_invariant_2, T.transfer_invariant_valuation_predicate.integral_test_invariant_2] at e
    linarith
  exact ⟨hdist, T.transfer_invariant_valuation_predicate.shadow_map_add_pair hip, hip⟩

theorem adjoint_local_model_bound {g : fib_100 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ local_model_submodule_2 G g) (N : ℕ) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds u N) = disjoint_average_norm_dist_bounds (fun i => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (u i)) N :=
  map_average_bounds ((fiber_closed_box_cone h hG g).1.clo_100 isClosed_closure) (fun _ hx _ hy => (fiber_map_dist_and_add h hG T hx hy).1) hu N

theorem transfer_pair_sum_eq_card_smul {g : fib_100 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, fiber_weight_condition_1 G g (β v) (z v)) (s) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  refine T.bot C z s ?_
  have szp_100 : ∀ᶠ d in atTop, ∀ v ∈ C, matrix_family_bilinear_form (lifting_coefficient_condition G d) (z v) = ((β v).sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) :=
    (eventually_all_finset C).2 fun v wed_100 => coefficient_pairing_formula h hG (hz v wed_100)
  filter_upwards [szp_100, coefficient_pairing_formula h hG (fiber_weight_condition_1.exi_113 h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
