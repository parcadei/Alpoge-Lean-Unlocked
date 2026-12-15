module

public import P.CompareLocalMeasureProfiles_M24654

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def finite_polynomial_system_estimate (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : fib_100 p j :=
  let t : weighted_polynomial_submodule_of_lattice_pairs p j →ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j :=
    (Finsupp.lapply a).smulRight (lie_preservation_equations b) + (Finsupp.lapply c).smulRight (lie_preservation_equations d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem paired_transvection_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : weighted_polynomial_submodule_of_lattice_pairs p j) :
    (finite_polynomial_system_estimate p j h).1 x = x + (x a • lie_preservation_equations b + x c • lie_preservation_equations d) := rfl
def transform_function_pair (p j a b : ℕ) : fib_100 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem swap_apply_generator (a b l : ℕ) : (transform_function_pair p j a b).1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap a b l) := by simp [transform_function_pair]

def fiber_index_right (p j i : ℕ) : fib_100 p j := finite_polynomial_system_estimate p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def fiber_index_of_nat (p j i : ℕ) : fib_100 p j := finite_polynomial_system_estimate p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def fiber_index_left (p j i : ℕ) : fib_100 p j := transform_function_pair p j 0 (2 * i + 2) * transform_function_pair p j 1 (2 * i + 3)

theorem normalize_nsmul (g h : fib_100 p j) (l : ℕ) : exists_fraction_of_adjoin_eq (g * h) l = g.1 (exists_fraction_of_adjoin_eq h l) := rfl
theorem paired_coordinate_update (i : ℕ) : exists_fraction_of_adjoin_eq (fiber_index_right p j i) (2 * i + 2) = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) ∧
    exists_fraction_of_adjoin_eq (fiber_index_right p j i) (2 * i + 3) = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → exists_fraction_of_adjoin_eq (fiber_index_right p j i) l = lie_preservation_equations l :=
  ⟨by rw [add_comm (lie_preservation_equations 0)]; simp [fiber_index_right, paired_transvection_apply], by rw [add_comm (lie_preservation_equations 1)]; simp [fiber_index_right, paired_transvection_apply], fun l h h' => by
    simp [fiber_index_right, paired_transvection_apply, h.symm, h'.symm]⟩
theorem paired_shear_apply (i : ℕ) : exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) 0 = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) ∧ exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) 1 = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) l = lie_preservation_equations l :=
  ⟨by simp [fiber_index_of_nat, paired_transvection_apply], by simp [fiber_index_of_nat, paired_transvection_apply], fun l h h' => by
    simp [fiber_index_of_nat, paired_transvection_apply, h.symm, h'.symm]⟩
theorem swap_coordinate_pairs_spec (i : ℕ) : exists_fraction_of_adjoin_eq (fiber_index_left p j i) 0 = lie_preservation_equations (2 * i + 2) ∧ exists_fraction_of_adjoin_eq (fiber_index_left p j i) 1 = lie_preservation_equations (2 * i + 3) ∧
    exists_fraction_of_adjoin_eq (fiber_index_left p j i) (2 * i + 2) = lie_preservation_equations 0 ∧ exists_fraction_of_adjoin_eq (fiber_index_left p j i) (2 * i + 3) = lie_preservation_equations 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → exists_fraction_of_adjoin_eq (fiber_index_left p j i) l = lie_preservation_equations l := by
  simp +contextual [fiber_index_left, normalize_nsmul, swap_apply_generator, Equiv.swap_apply_def]
end Frames

theorem even_coordinate_form_equivariant (g : fib_100 p j) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g) (even_coordinate_form a) = even_coordinate_form (g.1 a) := residue_coordinate_equivariance even_embedding (two_le_prime_pow_succ p j) g a
def fiber_nilpotent_generators (g : fib_100 p j) (a b : ℕ) : FilteredNilpotentGenerators := ⟨lie_representation_of_adjoint_generation _ even_embedding g, prime_index_block p j a b⟩
theorem even_form_action_compatible (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) : (fiber_nilpotent_generators g a b).Is (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) := by
  rw [FilteredNilpotentGenerators.Is, ← even_coordinate_form_equivariant, ← even_coordinate_form_equivariant]
  exact (ker_reindex_eq_move (lie_representation_of_adjoint_generation _ even_embedding g) (relation_term_family p j a b)).trans (congrArg _ (general_position_of_ne_1 h).is)
theorem even_embedding_uniform_bound (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) :
    (fiber_nilpotent_generators g a b).exi_106 W = (fiber_nilpotent_generators_1 even_embedding g a).exi_106 W ⊞₂ (fiber_nilpotent_generators_1 even_embedding g b).exi_106 W :=
  (adjoint_spectral_condition_of_disjoint (lie_representation_of_adjoint_generation _ even_embedding g) (by simpa [log_index_eq_iff] using h)).level_seven_fiber_relations.2.1
theorem uniformization_reindex_1 (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) : siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) := by
  rw [← even_coordinate_form_equivariant, ← even_coordinate_form_equivariant]
  exact (general_position_of_ne_1 h).eventually_norm_sub_fderiv_le_second_variable.prime_power_lift_condition_reindex _

theorem paired_index_condition_eq (i : ℕ) : (fiber_nilpotent_generators (fiber_index_right p j i) 0 1).exi_106 W = prime_scale_element W j (2 * i + 2) (2 * i + 3) := by
  have exists_polynomial_lift_with_support : Renaming (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i)).1 (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3)) := by
    refine (lie_representation_support_bound even_embedding (two_le_prime_pow_succ p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (paired_coordinate_update i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (g₂ := lie_preservation_equations (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p j)) (g₂ := lie_preservation_equations (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (paired_coordinate_update i).1] at s₁
    rw [← (paired_coordinate_update i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [prime_index_block]
    · simp [prime_index_block]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [prime_index_block, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [prime_index_block, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (adjoint_spectral_condition_of_disjoint (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i))
    (disjoint_of_pairwise_ne (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).level_seven_fiber_relations (W := W)
  rw [fiber_nilpotent_generators, s.2.2, ← fiber_nilpotent_generators, (even_form_action_compatible _ (by omega)).top,
    FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨_, _⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices _) exists_polynomial_lift_with_support.move_prefix_image.2,
    extract_coordinates_eq, (paired_coordinate_update i).1, (paired_coordinate_update i).2.1, even_coordinate_form, even_coordinate_form, form_add_period, form_add_period]
  rfl
theorem prime_model_unit_interval_spec (i : ℕ) : (fiber_nilpotent_generators (fiber_index_right p j i) 0 1).Is (relation_term_family p j 0 1) := by
  have := even_form_action_compatible (fiber_index_right p j i) zero_ne_one
  rwa [(paired_coordinate_update i).2.2 0 (by omega) (by omega), (paired_coordinate_update i).2.2 1 (by omega) (by omega)] at this

theorem coordinate_eq_iff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : characteristic_locus) : exists_geometric_bound_of_generators q l x = exists_geometric_bound_of_generators q l y ↔ x (sum_sq_norm_inner_matrix_mul_vec_eq q l) = y (sum_sq_norm_inner_matrix_mul_vec_eq q l) := by
  have : Setoid.ker (exists_geometric_bound_of_generators q l) x y ↔ exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q l} x y := by rw [factorial_exp_bound_spec hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem orbit_comparison_eq {g : fib_100 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : exists_fraction_of_adjoin_eq g m = lie_preservation_equations 0) (h₁ : exists_fraction_of_adjoin_eq g m' = lie_preservation_equations 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → exists_fraction_of_adjoin_eq g l = lie_preservation_equations l) : (fiber_nilpotent_generators g 0 1).local_orbit_comparison = exists_common_exceptional_integer (prime_index_block p j m m') := by
  obtain ⟨d, hd⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  have exists_polynomial_lift_with_support := (renaming_of_generated_algebra even_embedding (two_le_prime_pow_succ p j) hd).exi_104
  ext x y
  have named : ∀ l l', exists_fraction_of_adjoin_eq g l = lie_preservation_equations l' → ((lie_representation_of_adjoint_generation _ even_embedding g).1.symm x (prime_power_coordinate_2 p j l) = (lie_representation_of_adjoint_generation _ even_embedding g).1.symm y (prime_power_coordinate_2 p j l) ↔
      x (prime_power_coordinate_2 p j l') = y (prime_power_coordinate_2 p j l')) := fun l l' e => by
    rw [← coordinate_eq_iff (two_le_prime_pow_succ p j), ← coordinate_eq_iff (two_le_prime_pow_succ p j), ← even_embedding_generator_bound, ← even_embedding_generator_bound]
    have := even_coordinate_form_equivariant g (lie_preservation_equations l)
    rw [show g.1 (lie_preservation_equations l) = lie_preservation_equations l' from e] at this
    rw [prime_power_residue_family, prime_power_residue_family, ← this]
    rfl
  have other : ∀ n, (∀ l, prime_power_coordinate_2 p j l ≠ n) → ∀ z, (lie_representation_of_adjoint_generation _ even_embedding g).1.symm z n = z n := fun n hn z =>
    congrFun (exists_polynomial_lift_with_support.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have nonproportional_of_distinct_unit_residues : ∀ a b n, (∀ l, prime_power_coordinate_2 p j l ≠ n) → n ∉ prime_index_block p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, prime_power_coordinate_2 p j l ∉ prime_index_block p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [prime_index_block, log_index_eq_iff]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, prime_power_coordinate_2 p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, nonproportional_of_distinct_unit_residues 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, prime_power_coordinate_2 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, nonproportional_of_distinct_unit_residues m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, prime_power_coordinate_2 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem exists_translate_dist_sq (I : Finset prime_measure_index) : ∃ m, ∀ i ≥ m, Disjoint (prime_index_block p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → prime_power_coordinate_2 p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [prime_index_block, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem even_embedding_counterexample_bound (g : fib_100 p j) (a : ℕ) (θ : ℝ≥0) :
    reindexed_weighted_element W even_embedding g (Finsupp.single a (-(θ : ℝ))) = θ • (fiber_nilpotent_generators_1 even_embedding g a).exi_106 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [reindexed_weighted_element, prime_power_fiber_scaling_finset_sum]
  · rw [reindexed_weighted_element, Finsupp.support_single _ (by simpa using h), sum_character_eq_single (Finset.mem_singleton_self a) (by simp)]
    simp [norm_kronecker_eq_mul, Real.toNNReal_of_nonpos]

def finite_prime_weights (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem finite_prime_weights_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : finite_prime_weights s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [finite_prime_weights, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem pair_weight_eq_add_single {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : finite_prime_weights {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev GermExpressionBound (g : fib_100 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s)
omit [Fact p.Prime] in
theorem germ_pair_congr {g g' : fib_100 p j} {a b a' b' : ℕ} (h : exists_fraction_of_adjoin_eq g a = exists_fraction_of_adjoin_eq g' a') (h' : exists_fraction_of_adjoin_eq g b = exists_fraction_of_adjoin_eq g' b') :
    GermExpressionBound g {a, b} = GermExpressionBound g' {a', b'} := by simp only [GermExpressionBound, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem exists_finite_eval_expansion (g : fib_100 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : exists_fraction_of_adjoin_eq g l ∈ GermExpressionBound g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem germ_span_eq_of_mutual_mem {g g' : fib_100 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, exists_fraction_of_adjoin_eq g l ∈ GermExpressionBound g' s') (h' : ∀ l ∈ s', exists_fraction_of_adjoin_eq g' l ∈ GermExpressionBound g s) :
    GermExpressionBound g s = GermExpressionBound g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def reduction_fiber_set (G : ReductionCompatible W j) (g : fib_100 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | fiber_weight_condition_1 G g (finite_prime_weights s ϱ) x}

theorem reduction_fiber_set.mem_fiber_of_mem_restriction {G : ReductionCompatible W j} {g : fib_100 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ reduction_fiber_set G g s ϱ) : x ∈ local_model_submodule_2 G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem mem_fiber_of_witness {G : ReductionCompatible W j} {g : fib_100 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : fiber_weight_condition_1 G g β x) : x ∈ local_model_submodule_2 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {g g' : fib_100 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem transfer_condition_of_germ_eq (e : GermExpressionBound g s = GermExpressionBound g' s') (hx : fiber_weight_condition_1 G g (finite_prime_weights s ϱ) x) : fiber_weight_condition_1 G g' (finite_prime_weights s' ϱ) x :=
  hx.congr h hG (fiber_weight_of_span_eq h hG g g' s s' e ϱ _ _ (finite_prime_weights_apply s ϱ) (finite_prime_weights_apply s' ϱ))
theorem reduction_fiber_set.map_aeval_eq_zero_of_ker_le (e : GermExpressionBound g s = GermExpressionBound g' s') (hx : x ∈ reduction_fiber_set G g s ϱ) : x ∈ reduction_fiber_set G g' s' ϱ :=
  closure_mono (fun _ hx => transfer_condition_of_germ_eq h hG e hx) hx
theorem reduction_fiber_set.move (hx : x ∈ reduction_fiber_set G g s ϱ) (g' : fib_100 p j) : lie_representation_of_adjoint_generation _ even_embedding g' • x ∈ reduction_fiber_set G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (lie_representation_of_adjoint_generation _ even_embedding g')).continuous hx fun _ hx => hx.move h hG g'
theorem reduction_fiber_set.box (hd : Disjoint s s') (hx : x ∈ reduction_fiber_set G g s ϱ) (hy : y ∈ reduction_fiber_set G g s' ϱ) : x ⊞₂ y ∈ reduction_fiber_set G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) continuous_pair_add hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, finite_prime_weights, Finset.sum_union hd]
    exact hx.box h hG hy

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
