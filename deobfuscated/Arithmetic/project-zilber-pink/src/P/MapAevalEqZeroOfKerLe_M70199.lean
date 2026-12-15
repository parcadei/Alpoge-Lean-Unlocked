module

public import P.CompareLocalMeasureProfiles_M31024

import P.ArithmeticAction_M19421

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (move exi_106)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (moved_realization)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2
export _root_.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2 (coordinate_eq_iff)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (finite_coordinate_union lie_representation_support_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def finite_polynomial_system_estimate (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : fib_100 p j :=
  let t : weighted_polynomial_submodule_of_lattice_pairs p j →ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j :=
    (Finsupp.lapply a).smulRight (lie_preservation_equations b) + (Finsupp.lapply c).smulRight (lie_preservation_equations d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem paired_transvection_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : weighted_polynomial_submodule_of_lattice_pairs p j) :
    (finite_polynomial_system_estimate p j h).1 x = x + (x a • lie_preservation_equations b + x c • lie_preservation_equations d) := rfl

def transform_function_pair (p j a b : ℕ) : fib_100 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem swap_apply_generator (a b l : ℕ) : (transform_function_pair p j a b).1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap a b l) := by
  simp [transform_function_pair]

def fiber_index_right (p j i : ℕ) : fib_100 p j :=
  finite_polynomial_system_estimate p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def fiber_index_of_nat (p j i : ℕ) : fib_100 p j :=
  finite_polynomial_system_estimate p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def fiber_index_left (p j i : ℕ) : fib_100 p j := transform_function_pair p j 0 (2 * i + 2) * transform_function_pair p j 1 (2 * i + 3)

theorem normalize_nsmul (g h : fib_100 p j) (l : ℕ) : exists_fraction_of_adjoin_eq (g * h) l = g.1 (exists_fraction_of_adjoin_eq h l) := rfl

theorem paired_coordinate_update (i : ℕ) : exists_fraction_of_adjoin_eq (fiber_index_right p j i) (2 * i + 2) = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) ∧
    exists_fraction_of_adjoin_eq (fiber_index_right p j i) (2 * i + 3) = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → exists_fraction_of_adjoin_eq (fiber_index_right p j i) l = lie_preservation_equations l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [exists_fraction_of_adjoin_eq, fiber_index_right, paired_transvection_apply, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem paired_shear_apply (i : ℕ) :
    exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) 0 = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) ∧ exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) 1 = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) l = lie_preservation_equations l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [exists_fraction_of_adjoin_eq, fiber_index_of_nat, paired_transvection_apply, *]

theorem swap_coordinate_pairs_spec (i : ℕ) :
    exists_fraction_of_adjoin_eq (fiber_index_left p j i) 0 = lie_preservation_equations (2 * i + 2) ∧ exists_fraction_of_adjoin_eq (fiber_index_left p j i) 1 = lie_preservation_equations (2 * i + 3) ∧
    exists_fraction_of_adjoin_eq (fiber_index_left p j i) (2 * i + 2) = lie_preservation_equations 0 ∧ exists_fraction_of_adjoin_eq (fiber_index_left p j i) (2 * i + 3) = lie_preservation_equations 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → exists_fraction_of_adjoin_eq (fiber_index_left p j i) l = lie_preservation_equations l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [fiber_index_left, normalize_nsmul, swap_apply_generator, Equiv.swap_apply_def, *]

end Frames

theorem even_coordinate_form_equivariant (g : fib_100 p j) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g) (even_coordinate_form a) = even_coordinate_form (g.1 a) :=
  residue_coordinate_equivariance even_embedding (two_le_prime_pow_succ p j) g a

def fiber_nilpotent_generators (g : fib_100 p j) (a b : ℕ) : FilteredNilpotentGenerators := ⟨lie_representation_of_adjoint_generation _ even_embedding g, prime_index_block p j a b⟩

private theorem even_coordinate_pair_identity (g : fib_100 p j) (a b : ℕ) :
    prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g) (exi_114 (prime_power_residue_family p j a) (prime_power_residue_family p j b)) = exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b)) := by
  simp only [exists_fraction_of_adjoin_eq, ← even_coordinate_form_equivariant]; rfl

theorem even_form_action_compatible (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) :
    (fiber_nilpotent_generators g a b).Is (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) := by
  simpa [FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices, fiber_nilpotent_generators, even_coordinate_pair_identity] using
    FiniteMeasureModels.moved_realization (general_position_of_ne_1 (p := p) (j := j) h).is (lie_representation_of_adjoint_generation _ even_embedding g)

theorem even_embedding_uniform_bound (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) :
    (fiber_nilpotent_generators g a b).exi_106 W = (fiber_nilpotent_generators_1 even_embedding g a).exi_106 W ⊞₂ (fiber_nilpotent_generators_1 even_embedding g b).exi_106 W := by
  simp only [FilteredNilpotentGenerators.exi_106, fiber_nilpotent_generators, fiber_nilpotent_generators_1, prime_index_block]
  rw [finite_coordinate_union (by simpa [log_index_eq_iff (p := p) (j := j)] using h)]
  exact W.action_map_add _ _ _

theorem uniformization_reindex_1 (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) :
    siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) :=
  even_coordinate_pair_identity g a b ▸ (general_position_of_ne_1 (p := p) (j := j) h).eventually_norm_sub_fderiv_le_second_variable.prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g)

theorem paired_index_condition_eq (i : ℕ) : (fiber_nilpotent_generators (fiber_index_right p j i) 0 1).exi_106 W = prime_scale_element W j (2 * i + 2) (2 * i + 3) := by
  have blo_104 := general_position_of_ne_1 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (prime_index_block p j 0 1) (prime_index_block p j (2 * i + 2) (2 * i + 3)) :=
    disjoint_of_pairwise_ne (by omega)
  have hR : Renaming (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i)).1
      (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3)) := by
    refine (lie_representation_support_bound even_embedding (two_le_prime_pow_succ p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (paired_coordinate_update i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [prime_index_block, prime_power_coordinate_2]
      · simp only [fiber_index_right, paired_transvection_apply, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [prime_index_block, prime_power_coordinate_2]
  simp only [FilteredNilpotentGenerators.exi_106, fiber_nilpotent_generators]
  rw [blo_104.finite_coordinate_union_eq hd]
  have exists_extension_matrix_data : lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i) • finite_coordinate_element W (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3)) =
      finite_coordinate_element W (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3)) :=
    (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨_, _⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices _) hR.move_prefix_image.2).trans (one_smul _ _)
  rw [show ∀ (g : residue_coordinate_space) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.action_map_add, exists_extension_matrix_data,
    smul_local_observable _ blo_104.is.exists_column_choice_for_det_product, prime_scale_element, finite_measure_expression]
  congr 2
  rw [even_coordinate_pair_identity, (paired_coordinate_update i).1, (paired_coordinate_update i).2.1]
  funext ω
  exact Prod.ext (by simp [form_add_period]) (by simp [form_add_period])

theorem prime_model_unit_interval_spec (i : ℕ) : (fiber_nilpotent_generators (fiber_index_right p j i) 0 1).Is (relation_term_family p j 0 1) := by
  have := even_form_action_compatible (fiber_index_right p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(paired_coordinate_update i).2.2 0 (by omega) (by omega), (paired_coordinate_update i).2.2 1 (by omega) (by omega)] at this

theorem coordinate_eq_iff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : characteristic_locus) :
    exists_geometric_bound_of_generators q l x = exists_geometric_bound_of_generators q l y ↔ x (sum_sq_norm_inner_matrix_mul_vec_eq q l) = y (sum_sq_norm_inner_matrix_mul_vec_eq q l) :=
  ResidueLinearAlgebra_2.coordinate_eq_iff hq

theorem orbit_comparison_eq {g : fib_100 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : exists_fraction_of_adjoin_eq g m = lie_preservation_equations 0)
    (h₁ : exists_fraction_of_adjoin_eq g m' = lie_preservation_equations 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → exists_fraction_of_adjoin_eq g l = lie_preservation_equations l) :
    (fiber_nilpotent_generators g 0 1).local_orbit_comparison = exists_common_exceptional_integer (prime_index_block p j m m') := by
  obtain ⟨d, hd⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  set σ := (lie_representation_of_adjoint_generation _ even_embedding g).1.symm
  have h_ne_115 : ∀ n, (∀ l, prime_power_coordinate_2 p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((renaming_of_generated_algebra even_embedding (two_le_prime_pow_succ p j) hd).exi_104.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have exists_full_root_presentation : ∀ {l l'}, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l' → ∀ x y : characteristic_locus,
      (σ x (prime_power_coordinate_2 p j l) = σ y (prime_power_coordinate_2 p j l) ↔ x (prime_power_coordinate_2 p j l') = y (prime_power_coordinate_2 p j l')) := fun {l l'} e x y => by
    rw [← coordinate_eq_iff (two_le_prime_pow_succ p j), ← coordinate_eq_iff (two_le_prime_pow_succ p j), ← even_embedding_generator_bound, ← even_embedding_generator_bound]
    have t := even_coordinate_form_equivariant g (lie_preservation_equations l)
    rw [show g.1 (lie_preservation_equations l) = lie_preservation_equations l' from e] at t
    rw [prime_power_residue_family, prime_power_residue_family, ← t]; rfl
  have h_ne_167 : ∀ {a b n}, (∀ l, prime_power_coordinate_2 p j l ≠ n) → n ∉ prime_index_block p j a b := fun hn => by
    simp [prime_index_block, fun l => (hn l).symm]
  have out : ∀ {a b l}, prime_power_coordinate_2 p j l ∉ prime_index_block p j a b ↔ l ≠ a ∧ l ≠ b := by simp [prime_index_block, log_index_eq_iff]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, prime_power_coordinate_2 p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [fiber_nilpotent_generators, σ, h_ne_115 n hl] using congrFun e ⟨n, h_ne_167 hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | analytic_at_of_local_condition
    · exact (exists_full_root_presentation h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (exists_full_root_presentation h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (exists_full_root_presentation (h l analytic_at_of_local_condition l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨analytic_at_of_local_condition, l1⟩⟩)
  · obtain ⟨analytic_at_of_local_condition, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (exists_full_root_presentation h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | h_loc_10776
    · exact (exists_full_root_presentation h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (exists_full_root_presentation (h l analytic_at_of_local_condition l1 lm h_loc_10776) x y).2 (congrFun e ⟨_, out.2 ⟨lm, h_loc_10776⟩⟩)

omit [Fact p.Prime] in
theorem exists_translate_dist_sq (I : Finset prime_measure_index) :
    ∃ m, ∀ i ≥ m, Disjoint (prime_index_block p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, even_embedding l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [prime_index_block, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [prime_power_coordinate_2, sum_sq_norm_inner_matrix_mul_vec_eq, hE] at h₁ <;> omega

theorem even_embedding_counterexample_bound (g : fib_100 p j) (a : ℕ) (θ : ℝ≥0) :
    reindexed_weighted_element W even_embedding g (Finsupp.single a (-(θ : ℝ))) = θ • (fiber_nilpotent_generators_1 even_embedding g a).exi_106 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [reindexed_weighted_element, prime_power_fiber_scaling_finset_sum]
  · rw [reindexed_weighted_element, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [prime_power_fiber_scaling_finset_sum, norm_kronecker_eq_mul, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def finite_prime_weights (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem finite_prime_weights_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    finite_prime_weights s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [finite_prime_weights, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem pair_weight_eq_add_single {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    finite_prime_weights {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [finite_prime_weights, Finset.sum_pair h]

abbrev GermExpressionBound (g : fib_100 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s)

omit [Fact p.Prime] in
theorem germ_pair_congr {g g' : fib_100 p j} {a b a' b' : ℕ} (h : exists_fraction_of_adjoin_eq g a = exists_fraction_of_adjoin_eq g' a') (h' : exists_fraction_of_adjoin_eq g b = exists_fraction_of_adjoin_eq g' b') :
    GermExpressionBound g {a, b} = GermExpressionBound g' {a', b'} := by
  simp [GermExpressionBound, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem exists_finite_eval_expansion (g : fib_100 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : exists_fraction_of_adjoin_eq g l ∈ GermExpressionBound g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem germ_span_eq_of_mutual_mem {g g' : fib_100 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, exists_fraction_of_adjoin_eq g l ∈ GermExpressionBound g' s')
    (h' : ∀ l ∈ s', exists_fraction_of_adjoin_eq g' l ∈ GermExpressionBound g s) : GermExpressionBound g s = GermExpressionBound g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def reduction_fiber_set (G : ReductionCompatible W j) (g : fib_100 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | fiber_weight_condition_1 G g (finite_prime_weights s ϱ) x}

theorem reduction_fiber_set.mem_fiber_of_mem_restriction {G : ReductionCompatible W j} {g : fib_100 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ reduction_fiber_set G g s ϱ) : x ∈ local_model_submodule_2 G g :=
  closure_mono (fun y (hy : fiber_weight_condition_1 G g (finite_prime_weights s ϱ) y) => (⟨finite_prime_weights s ϱ, hy⟩ : ∃ β, fiber_weight_condition_1 G g β y)) h

theorem mem_fiber_of_witness {G : ReductionCompatible W j} {g : fib_100 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : fiber_weight_condition_1 G g β x) :
    x ∈ local_model_submodule_2 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {g g' : fib_100 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem transfer_condition_of_germ_eq (e : GermExpressionBound g s = GermExpressionBound g' s') (hx : fiber_weight_condition_1 G g (finite_prime_weights s ϱ) x) : fiber_weight_condition_1 G g' (finite_prime_weights s' ϱ) x :=
  hx.congr h hG (fiber_weight_of_span_eq h hG g g' s s' e ϱ _ _ (finite_prime_weights_apply s ϱ) (finite_prime_weights_apply s' ϱ))

theorem reduction_fiber_set.map_aeval_eq_zero_of_ker_le (e : GermExpressionBound g s = GermExpressionBound g' s') (hx : x ∈ reduction_fiber_set G g s ϱ) : x ∈ reduction_fiber_set G g' s' ϱ :=
  closure_mono (fun _ hy => transfer_condition_of_germ_eq h hG e hy) hx

theorem reduction_fiber_set.move (hx : x ∈ reduction_fiber_set G g s ϱ) (g' : fib_100 p j) : lie_representation_of_adjoint_generation _ even_embedding g' • x ∈ reduction_fiber_set G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (lie_representation_of_adjoint_generation _ even_embedding g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem reduction_fiber_set.box (hd : Disjoint s s') (hx : x ∈ reduction_fiber_set G g s ϱ) (hy : y ∈ reduction_fiber_set G g s' ϱ) :
    x ⊞₂ y ∈ reduction_fiber_set G g (s ∪ s') ϱ := by
  rw [reduction_fiber_set, show finite_prime_weights (s ∪ s') ϱ = finite_prime_weights s ϱ + finite_prime_weights s' ϱ by simp [finite_prime_weights, Finset.sum_union hd]]
  exact map_mem_closure₂ continuous_pair_add hx hy fun a ha b hb => ha.box h hG hb

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
