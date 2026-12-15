module

public import P.ReduceLieEquation_M95857

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (polynomial_criterion_closed_box_cone)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (finite_coordinate_projection_depends_on reindex_inv_cancel)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
export _root_.Ari_102.PrimeLocalAnalysis.supported_on_variables (mono)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (dist_sum_sq_eq_of_box_cone valuation_matrix_le_self)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeLinearIndependence_1

theorem even_embedding_level_eq (g : fib_100 p j) (i : ℕ) :
    prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding g)⁻¹ (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) = exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i) := by
  have h := FiniteMeasureModels.reindex_inv_cancel (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g)⁻¹ (even_coordinate_form (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j))
  rw [inv_inv, residue_coordinate_equivariance even_embedding two_le_prime_pow_succ] at h
  exact h.trans (gram_single_eq even_embedding i)

theorem siegel_uniformization_even (g : fib_100 p j) (i : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) := PrimeMeasureTheory_1.siegel_uniformization_of_fibre g i

theorem power_series_condition_of_bounded {g : fib_100 p j} {i : ℕ} {y : W.M.F} (hy : bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) y) :
    (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition y := by
  have h := hy.smul (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g)⁻¹
  rw [even_embedding_level_eq] at h
  exact h.supported_on_of_depends_on (I := {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)}) fun x y e => by
    simp only [exists_geometric_bound_of_generators]; rw [e _ (by simp)]

theorem mem_even_image_iff {q i : ℕ} {s : Finset ℕ} :
    sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding i) ∈ s.image (fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← even_embedding.injective (congrArg Prod.snd e : even_embedding l = even_embedding i)]

theorem mem_index_set_iff {q n i : ℕ} : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding i) ∈ prime_measure_indices q even_embedding n ↔ i < n := by
  rw [prime_measure_indices, mem_even_image_iff, Finset.mem_range]

theorem power_series_supported_on_prime_indices {g : fib_100 p j} {i n : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g n) (hi : i < n) {y : W.M.F}
    (hy : (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition y) : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding n) y := by
  have h := (supported_on_variables.mono hy (Finset.singleton_subset_iff.2 (mem_index_set_iff.2 hi))).renaming
    (renaming_of_generated_algebra even_embedding two_le_prime_pow_succ hg)
  simpa only [fiber_nilpotent_generators_1, smul_inv_smul] using h

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  FiniteMeasureModels.finite_coordinate_projection_depends_on I

variable [W.IsDense]

private theorem coordinate_eq_of_generator_eq {q l : ℕ} (hq : 2 ≤ q) {ω ω' : characteristic_locus} (h : exists_geometric_bound_of_generators q l ω = exists_geometric_bound_of_generators q l ω') :
    ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq q l) := by
  have hs : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq q l) = q := by simp [sum_sq_norm_inner_matrix_mul_vec_eq, SizedAtLeastTwo.size]; omega
  have := congrArg ZMod.val h
  simp only [exists_geometric_bound_of_generators] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem uniform_criterion_even_embedding {g : fib_100 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : bou_100 (fun ω α => even_coordinate_form (exists_fraction_of_adjoin_eq g (ι α)) ω) y) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y := by
  classical
  refine ((hy.smul (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g)⁻¹).supported_on_of_depends_on
    (I := Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding (ι α)))
    fun x x' e => funext fun α => ?_).exists_common_exceptional_integer
    (Finset.disjoint_singleton_left.2 ?_)
  · show prime_power_lift_condition_reindex _ (even_coordinate_form (exists_fraction_of_adjoin_eq g (ι α))) x = prime_power_lift_condition_reindex _ (even_coordinate_form (exists_fraction_of_adjoin_eq g (ι α))) x'
    rw [even_embedding_level_eq]; simp only [exists_geometric_bound_of_generators]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (even_embedding.injective (congrArg Prod.snd e))

theorem even_fiber_uniform_criterion {g : fib_100 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) y) :
    (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y :=
  uniform_criterion_even_embedding (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem uniform_polynomial_criterion_of_embedding {g : fib_100 p j} {i : ℕ} (hg : ∀ l < i, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l) {y : W.M.F}
    (hy : bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding i)) y) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y := by
  refine uniform_criterion_even_embedding (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, gram_single_eq even_embedding l] at this
  exact coordinate_eq_of_generator_eq two_le_prime_pow_succ this

theorem uniform_polynomial_criterion_of_support {g : fib_100 p j} {i n : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g n) (hi : i < n) {I : Finset prime_measure_index}
    (hI : Disjoint (prime_measure_indices (p ^ (j + 1)) even_embedding n) I) {y : W.M.F} (hy : supported_on_variables I y) :
    (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W y := by
  have e : (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g)⁻¹ • y = y := hy _ _ (renaming_of_generated_algebra even_embedding two_le_prime_pow_succ hg).exi_104 hI.symm
  show finite_prime_integrable_all_steps W {sum_sq_norm_inner_matrix_mul_vec_eq _ _} ((lie_representation_of_adjoint_generation _ even_embedding g)⁻¹ • y)
  rw [e]
  exact hy.exists_common_exceptional_integer (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (mem_index_set_iff.2 hi)))

theorem pairing_add_of_polar {B : FilteredNilpotentGenerators} {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y)
    (hu : B.uniform_polynomial_criterion W u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  have hK : BoxCone (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, MetricCone.nnreal_zero_smul x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_add_smul_same a b x).symm⟩⟩
  have := (dist_sum_sq_eq_of_box_cone hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [bilinear_form_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (box_cone_and_is_closed B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, MetricCone.nnreal_zero_smul x⟩ hy hu).2.1
  rwa [zero_box_add_1, bilinear_form_zero_right, zero_add] at this

theorem exists_finite_measure_representation (g : fib_100 p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, mem_polar_cone_1 (x l) ∧ bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, h_loc_5357, hx', -⟩ := exists_pairing_cone_subset_polar (σ := s) (Z := fun α => even_coordinate_form (exists_fraction_of_adjoin_eq g α))
    (joint_iff_marginals_and_independence.1 (uniformization_even_coordinates g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, h_loc_5357, fun l hl => hx' ⟨l, hl⟩⟩

theorem sum_character_erase (g : fib_100 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, mem_polar_cone_1 (x l) ∧ bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) (x l)) : prime_power_fiber_scaling_finset_sum s x = x i ⊞₂ prime_power_fiber_scaling_finset_sum (s.erase i) x := by
  classical
  obtain ⟨𝒦, h_loc_5357, hK⟩ := exists_finite_measure_representation g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact uniformized_polar_family_bound h_loc_5357 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem finset_sum_character_congr_1 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    prime_power_fiber_scaling_finset_sum s x = prime_power_fiber_scaling_finset_sum s y := PrimeMeasureTheory_1.finset_sum_character_congr_1 e

theorem exists_even_variable_support {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
    {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) {n : ℕ} (hn : etale_chart_condition_1 p n φ) :
    ∃ I, Disjoint (prime_measure_indices (p ^ (j + 1)) even_embedding n) I ∧ supported_on_variables I (chart_measure_element D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := PrimeMeasureTheory_1.exists_supported_etale_lift (j := j) hφ
  refine ⟨t.image fun i => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (chart_measure_supported_on_image h hG hφ).2 t fun m hm => not_not.1 fun eva_108 => hm ((ht m).2 eva_108)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (mem_even_image_iff.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)

include h hG

theorem equivariant_filtration_of_le : EquivariantFiltrationAssignment (G.up (j + 1)) := (Num_100.lifted_filtration_properties h hG (Nat.le_succ j)).1

theorem up_even_mem_polar_and_bounded {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    mem_polar_cone_1 (G.up (j + 1) (even_coordinate_form a)) ∧ bou_100 (even_coordinate_form a) (G.up (j + 1) (even_coordinate_form a)) :=
  ⟨(equivariant_filtration_of_le h hG).preserved_under_nonneg_shift _ (uniformization_of_reduction_ne_zero ha),
    fun g hg => ((equivariant_filtration_of_le h hG).eqv g _ (uniformization_of_reduction_ne_zero ha)).trans (by rw [hg])⟩

theorem even_coordinate_reduction_bounded {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : mem_polar_cone_1 (reduction_compatible_succ G (even_coordinate_form a)) ∧ bou_100 (even_coordinate_form a) (reduction_compatible_succ G (even_coordinate_form a)) :=
  have d := PrimeMeasureTheory_1.successor_polar_pair h hG (uniformization_of_reduction_ne_zero ha); ⟨d.preserved_under_nonneg_shift, d.fix⟩

theorem even_form_mem {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    mem_polar_cone_1 (val_166 D η l j (even_coordinate_form a)) ∧ bou_100 (even_coordinate_form a) (val_166 D η l j (even_coordinate_form a)) :=
  PrimeMeasureTheory_1.det_restriction_mem_of_eigenvalues h hG (uniformization_of_reduction_ne_zero ha)

theorem local_test_integral_sq {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : isi_100 (G.up (j + 1) (even_coordinate_form a)) ^ 2 = j * det_scaled_evaluations_eq_smul η :=
  Num_100.norm_sq_eq_step_sum h hG ((uniformization_of_reduction_ne_zero ha).comp (residue_map_of_le (Nat.le_succ j)))

theorem uniform_criterion_erase (g : fib_100 p j) (i : ℕ) (s : Finset ℕ) : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W (fiber_reduction_term G g (s.erase i)) :=
  (FilteredNilpotentGenerators.polynomial_criterion_closed_box_cone _).1.prime_power_fiber_scaling_finset_sum fun l hl =>
    even_fiber_uniform_criterion (Finset.ne_of_mem_erase hl) (up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g l)).2

theorem fiber_reduction_erase (g : fib_100 p j) (i : ℕ) : ∀ᶠ n in atTop,
    lifting_coefficient_condition G n = G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ fiber_reduction_term G g ((Finset.range n).erase i) := by
  filter_upwards [lifting_coefficient_eq_fiber_term h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, fiber_reduction_term, fiber_reduction_term, sum_character_erase g (Finset.mem_range.2 hi) fun l => up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g l)]

theorem eventually_projective_reduction (g : fib_100 p j) (i : ℕ) :
    ∀ᶠ n in atTop, projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)}) n =
      reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ fiber_reduction_term G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [index_eq_of_invariant_span h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, reduction_finset_element,
    sum_character_erase g hi' fun l => by
      split_ifs
      exacts [even_coordinate_reduction_bounded h hG (reduce_fiber_coordinate_ne_zero g l), up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g l)], fiber_reduction_term]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (finset_sum_character_congr_1 fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem fibre_reduction_pairing {g : fib_100 p j} {i : ℕ} {u : W.M.F} (hu : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W u) : ∀ᶠ n in atTop,
    matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)}) n) u = matrix_family_bilinear_form (lifting_coefficient_condition G n) u ∧
    matrix_family_bilinear_form (fiber_reduction_term G g ((Finset.range n).erase i)) u = matrix_family_bilinear_form (lifting_coefficient_condition G n) u := by
  filter_upwards [fiber_reduction_erase h hG g i, eventually_projective_reduction h hG g i] with n hV hz
  have hr := uniform_criterion_erase h hG g i (Finset.range n)
  have hG' := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have hf := even_coordinate_reduction_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  rw [hz, hV, pairing_add_of_polar hG'.1 (power_series_condition_of_bounded hG'.2) hr hu, pairing_add_of_polar hf.1 (power_series_condition_of_bounded hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem eventually_lifting_bilinear_form {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (hle : Le x (witt_lift_matrix_condition W))
    (hip : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (x L) (G.up (j + 1) L) = j * det_scaled_evaluations_eq_smul η) :
    ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (x (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨g, rfl⟩ := exists_fiber_lift ha
  have hU := fiber_single_of_pairing_eq h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, weight_reindex_even h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem linear_coeff_reduction_succ {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (reduction_compatible_succ G (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η :=
  eventually_lifting_bilinear_form h hG ha (Num_100.filtration_assignment_equivariant h hG).eqv (Num_100.measure_le_matrix_condition h hG) fun _ hL => (Num_100.exists_compatible_cone_pencil h hG hL).1

theorem linear_coefficient_weight_eq_mul {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (witt_lift_matrix_condition W (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η :=
  eventually_lifting_bilinear_form h hG ha valuation_assignment_equivariant valuation_matrix_le_self (Num_100.lifted_filtration_properties h hG (Nat.le_succ j)).2.2.2.2.1

theorem linear_coeff_up_succ {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (G.up (j + 1) (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← residue_set_bot h hG (d := n)]
  exact period_pairing_successor h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem lifting_coefficient_eq (n : ℕ) : matrix_family_bilinear_form (lifting_coefficient_condition G n) (lifting_coefficient_condition G n) = n * (j * det_scaled_evaluations_eq_smul η) := by
  have := (bilinear_form_eq_intersection_formula h hG (AnalyticParametrization := ⊥) (h_arg_12193 := ⊥) (d := n) bot_le bot_le).1
  rwa [residue_set_bot h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem reduction_family_degree {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} {n : ℕ} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p n) :
    matrix_family_bilinear_form (lifting_coefficient_condition G n) (projective_reduction_family G AnalyticParametrization n) = n * (j * det_scaled_evaluations_eq_smul η) := by
  have := (bilinear_form_eq_intersection_formula h hG (AnalyticParametrization := ⊥) (h_arg_12193 := AnalyticParametrization) bot_le hB).1
  rwa [residue_set_bot h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem line_norm_sq_formula {d : finite_coordinate_space p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ period_map_absolute_value_bound p n) :
    isi_100 (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * det_scaled_evaluations_eq_smul η) + Real.log p := by
  have e := (bilinear_form_eq_intersection_formula h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, pairing_self_eq_norm_sq]

theorem projective_reduction_span_singleton (d : finite_coordinate_space p) : SmallRangeSequence (lifting_coefficient_condition G) (projective_reduction_family G (Submodule.span (ZMod p) {d})) := by
  refine small_range_of_absolute_value_bound h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end PrimeLinearIndependence_1

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
