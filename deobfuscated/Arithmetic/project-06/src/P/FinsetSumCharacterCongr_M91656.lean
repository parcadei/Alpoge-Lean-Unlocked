module

public import P.ReduceLieEquation_M12329

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeLinearIndependence_1

theorem even_embedding_level_eq (g : fib_100 p j) (i : ℕ) :
    prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g)⁻¹ (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) = exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i) := by
  rw [← map_inv, residue_coordinate_equivariance even_embedding two_le_prime_pow_succ, ← gram_single_eq]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem siegel_uniformization_even (g : fib_100 p j) (i : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) := uniformization_of_reduction_ne_zero (reduce_fiber_coordinate_ne_zero g i)

theorem power_series_condition_of_bounded {g : fib_100 p j} {i : ℕ} {y : W.M.F} (hy : bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) y) : (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition y :=
  hy.on (le_of_eq (even_embedding_coordinate_form g i).symm)

theorem mem_even_image_iff {q i : ℕ} {s : Finset ℕ} : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding i) ∈ s.image (fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) fun _ _ e => even_embedding.injective (congrArg Prod.snd e)

theorem mem_index_set_iff {q n i : ℕ} : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding i) ∈ prime_measure_indices q even_embedding n ↔ i < n := mem_even_image_iff.trans Finset.mem_range

theorem power_series_supported_on_prime_indices {g : fib_100 p j} {i n : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g n) (hi : i < n) {y : W.M.F}
    (hy : (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition y) : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding n) y := by
  have := (supported_on_variables.mono hy (Finset.singleton_subset_iff.2 (mem_index_set_iff.2 hi))).renaming (renaming_of_generated_algebra even_embedding two_le_prime_pow_succ hg)
  rwa [fiber_nilpotent_generators_1, smul_inv_smul] at this

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem uniform_criterion_even_embedding {g : fib_100 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : bou_100 (fun ω α => even_coordinate_form (exists_fraction_of_adjoin_eq g (ι α)) ω) y) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y := by
  have dep : DependsOn (prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g)⁻¹ fun ω α => even_coordinate_form (exists_fraction_of_adjoin_eq g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding l) : Finset prime_measure_index) : Set prime_measure_index) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (even_embedding_level_eq g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, e _ (Finset.mem_coe.2 (mem_even_image_iff.2 (by simp)))]
  refine ((hy.smul _).supported_on_of_depends_on dep).exists_common_exceptional_integer ?_
  rw [fiber_nilpotent_generators_1, Finset.disjoint_singleton_left, mem_even_image_iff]
  simpa using hι

theorem even_fiber_uniform_criterion {g : fib_100 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) y) :
    (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y :=
  uniform_criterion_even_embedding (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem uniform_polynomial_criterion_of_embedding {g : fib_100 p j} {i : ℕ} (hg : ∀ l < i, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l) {y : W.M.F}
    (hy : bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding i)) y) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y := by
  refine uniform_criterion_even_embedding (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, even_coordinate_form, gram_single_eq] at this
  rw [weighted_indices_spec even_embedding two_le_prime_pow_succ i] at this
  exact this

theorem uniform_polynomial_criterion_of_support {g : fib_100 p j} {i n : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g n) (hi : i < n) {I : Finset prime_measure_index}
    (hI : Disjoint (prime_measure_indices (p ^ (j + 1)) even_embedding n) I) {y : W.M.F} (hy : supported_on_variables I y) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y := by
  have fix : (lie_representation_of_adjoint_generation _ even_embedding g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (renaming_of_generated_algebra even_embedding two_le_prime_pow_succ hg) hI.symm).symm
  rw [FilteredNilpotentGenerators.uniform_polynomial_criterion, fiber_nilpotent_generators_1, fix]
  exact hy.exists_common_exceptional_integer (hI.mono_left (Finset.singleton_subset_iff.2 (mem_index_set_iff.2 hi)))

theorem pairing_add_of_polar {B : FilteredNilpotentGenerators} {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) (hu : B.uniform_polynomial_criterion W u) :
    matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  have cone : BoxCone (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, MetricCone.nnreal_zero_smul x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_add_smul_same a b x).symm⟩⟩
  have := dist_sum_sq_eq_of_box_cone (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (box_cone_and_is_closed B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem exists_finite_measure_representation (g : fib_100 p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, mem_polar_cone_1 (x l) ∧ bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 (uniformization_even_coordinates g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem sum_character_erase (g : fib_100 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, mem_polar_cone_1 (x l) ∧ bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) (x l)) : prime_power_fiber_scaling_finset_sum s x = x i ⊞₂ prime_power_fiber_scaling_finset_sum (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := exists_finite_measure_representation g s hx
  rw [← uniformized_polar_family_bound h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem finset_sum_character_congr_1 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : prime_power_fiber_scaling_finset_sum s x = prime_power_fiber_scaling_finset_sum s y := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem exists_even_variable_support {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {φ : CommonFormallyEtaleHypersurfaceChart p}
    (hφ : etale_chart_condition p φ) {n : ℕ} (hn : etale_chart_condition_1 p n φ) :
    ∃ I, Disjoint (prime_measure_indices (p ^ (j + 1)) even_embedding n) I ∧ supported_on_variables I (chart_measure_element D η l G φ) := by
  obtain ⟨m, hm⟩ := (etale_chart_condition.eventually_chart_single_eq_zero hφ).exists
  refine ⟨_, ?_, (chart_measure_supported_on_image h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_index_set_iff, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG

theorem equivariant_filtration_of_le : EquivariantFiltrationAssignment (G.up (j + 1)) := (hG.lifted_filtration_properties h j.le_succ).1

theorem up_even_mem_polar_and_bounded {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    mem_polar_cone_1 (G.up (j + 1) (even_coordinate_form a)) ∧ bou_100 (even_coordinate_form a) (G.up (j + 1) (even_coordinate_form a)) :=
  ⟨(equivariant_filtration_of_le h hG).preserved_under_nonneg_shift _ (uniformization_of_reduction_ne_zero ha), (equivariant_filtration_of_le h hG).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero ha)⟩

theorem even_coordinate_reduction_bounded {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : mem_polar_cone_1 (reduction_compatible_succ G (even_coordinate_form a)) ∧ bou_100 (even_coordinate_form a) (reduction_compatible_succ G (even_coordinate_form a)) :=
  ⟨(hG.filtration_assignment_equivariant h).preserved_under_nonneg_shift _ (uniformization_of_reduction_ne_zero ha), (hG.filtration_assignment_equivariant h).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero ha)⟩

theorem even_form_mem {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : mem_polar_cone_1 (val_166 D η l j (even_coordinate_form a)) ∧ bou_100 (even_coordinate_form a) (val_166 D η l j (even_coordinate_form a)) :=
  ⟨(hG.invariant_valuation_filtration h).preserved_under_nonneg_shift _ (uniformization_of_reduction_ne_zero ha), (hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero ha)⟩

theorem local_test_integral_sq {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : isi_100 (G.up (j + 1) (even_coordinate_form a)) ^ 2 = j * det_scaled_evaluations_eq_smul η :=
  hG.norm_sq_eq_step_sum h ((uniformization_of_reduction_ne_zero ha).comp (residue_map_of_le j.le_succ))

theorem uniform_criterion_erase (g : fib_100 p j) (i : ℕ) (s : Finset ℕ) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W (fiber_reduction_term G g (s.erase i)) :=
  (fiber_nilpotent_generators_1 even_embedding g i).polynomial_criterion_closed_box_cone.1.prime_power_fiber_scaling_finset_sum fun k hk =>
    even_fiber_uniform_criterion (Finset.ne_of_mem_erase hk) (up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g k)).2

theorem fiber_reduction_erase (g : fib_100 p j) (i : ℕ) : ∀ᶠ n in atTop,
    lifting_coefficient_condition G n = G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ fiber_reduction_term G g ((Finset.range n).erase i) := by
  filter_upwards [lifting_coefficient_eq_fiber_term h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact sum_character_erase g (Finset.mem_range.2 hi) fun k => up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g k)

theorem eventually_projective_reduction (g : fib_100 p j) (i : ℕ) : ∀ᶠ n in atTop, projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)}) n =
    reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ fiber_reduction_term G g ((Finset.range n).erase i) := by
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop i] with n hn hi
  rw [index_eq_of_invariant_span h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, reduction_finset_element,
    sum_character_erase g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), fiber_reduction_term]
  · exact congrArg _ (finset_sum_character_congr_1 fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [even_coordinate_reduction_bounded h hG (reduce_fiber_coordinate_ne_zero g k), up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g k)]

theorem fibre_reduction_pairing {g : fib_100 p j} {i : ℕ} {u : W.M.F} (hu : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W u) : ∀ᶠ n in atTop,
    matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)}) n) u = matrix_family_bilinear_form (lifting_coefficient_condition G n) u ∧
    matrix_family_bilinear_form (fiber_reduction_term G g ((Finset.range n).erase i)) u = matrix_family_bilinear_form (lifting_coefficient_condition G n) u := by
  filter_upwards [fiber_reduction_erase h hG g i, eventually_projective_reduction h hG g i] with n hV hz
  have hf := even_coordinate_reduction_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have hG' := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  rw [hV, hz, pairing_add_of_polar hf.1 (power_series_condition_of_bounded hf.2) (uniform_criterion_erase h hG g i _) hu,
    pairing_add_of_polar hG'.1 (power_series_condition_of_bounded hG'.2) (uniform_criterion_erase h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem eventually_lifting_bilinear_form {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (hle : Le x (witt_lift_matrix_condition W))
    (hip : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (x L) (G.up (j + 1) L) = j * det_scaled_evaluations_eq_smul η) : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (x (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨g, rfl⟩ := exists_fiber_lift ha
  filter_upwards [fiber_single_of_pairing_eq h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    weight_reindex_even h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem linear_coeff_reduction_succ {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (reduction_compatible_succ G (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η :=
  eventually_lifting_bilinear_form h hG ha (hG.filtration_assignment_equivariant h).eqv (hG.measure_le_matrix_condition h) fun _ hL => (hG.exists_compatible_cone_pencil h hL).1

theorem linear_coefficient_weight_eq_mul {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (witt_lift_matrix_condition W (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η :=
  eventually_lifting_bilinear_form h hG ha valuation_assignment_equivariant valuation_matrix_le_self (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1

theorem linear_coeff_up_succ {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (G.up (j + 1) (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η :=
  (support_eventually_subset_range a).mono fun n hn => by rw [← residue_set_bot h hG, period_pairing_successor h hG bot_le ha hn]

theorem lifting_coefficient_eq (n : ℕ) : matrix_family_bilinear_form (lifting_coefficient_condition G n) (lifting_coefficient_condition G n) = n * (j * det_scaled_evaluations_eq_smul η) := by
  rw [← residue_set_bot h hG, (bilinear_form_eq_intersection_formula h hG bot_le bot_le).1]
  simp

theorem reduction_family_degree {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} {n : ℕ} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p n) :
    matrix_family_bilinear_form (lifting_coefficient_condition G n) (projective_reduction_family G AnalyticParametrization n) = n * (j * det_scaled_evaluations_eq_smul η) := by
  rw [← residue_set_bot h hG, (bilinear_form_eq_intersection_formula h hG bot_le hB).1]
  simp

theorem line_norm_sq_formula {d : finite_coordinate_space p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ period_map_absolute_value_bound p n) :
    isi_100 (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * det_scaled_evaluations_eq_smul η) + Real.log p := by
  rw [← pairing_self_eq_norm_sq, (bilinear_form_eq_intersection_formula h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem projective_reduction_span_singleton (d : finite_coordinate_space p) : SmallRangeSequence (lifting_coefficient_condition G) (projective_reduction_family G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (eventually_span_singleton_le_bound d).exists
  small_range_of_absolute_value_bound h hG hn

end PrimeLinearIndependence_1

end Ari_102.PrimeLocalAnalysis
