module

public import P.ReduceLieEquation_M95857

public import P.FinsetSumCharacterCongr_M94857

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (add_smul_add_smul_same)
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

section siegel_uniformization_1

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : characteristic_locus → Γ} {E' h_loc_9778 : characteristic_locus → Δ}

theorem siegel_uniformization_1.conj (h₀ : siegel_uniformization_1 E₀) (h : siegel_uniformization_1 E) : ∃ g : residue_coordinate_space, PrimeLocalAnalysis.prime_power_lift_condition_reindex g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem siegel_uniformization_1.weight_three_modular_form_comparison (h₀ : siegel_uniformization_1 (exi_114 E₀ h_loc_9778)) (h : siegel_uniformization_1 (exi_114 E E')) :
    ∃ g : residue_coordinate_space, PrimeLocalAnalysis.prime_power_lift_condition_reindex g E₀ = E ∧ PrimeLocalAnalysis.prime_power_lift_condition_reindex g h_loc_9778 = E' :=
  FiniteMeasureModels.weight_three_modular_form_comparison h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem siegel_uniformization_1.exists_level_three_translate (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E := (uniform_pair_iff.1 h).1

theorem siegel_uniformization_1.snd (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E' := (uniform_pair_iff.1 h).2.1

theorem siegel_uniformization_1.alg_100 (h : siegel_uniformization_1 (exi_114 E E')) : Indep E E' := (uniform_pair_iff.1 h).2.2

theorem siegel_uniformization_1.swap (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 (exi_114 E' E) :=
  h.comp (uniform_fibers_of_equiv (Equiv.prodComm Γ Δ))

theorem siegel_uniformization_1.finite_polynomial_system_estimate (h : siegel_uniformization_1 (exi_114 E E')) (e : Δ → Γ ≃ Γ) :
    siegel_uniformization_1 (exi_114 (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := uniform_pair_iff.1 h
  let ⟨v, w⟩ := i.finite_polynomial_system_estimate u e
  uniform_pair_iff.2 ⟨v, u', w⟩

theorem siegel_uniformization_1.siegel_uniformization_add_right_function [AddCommGroup Γ] (h : siegel_uniformization_1 (exi_114 E E')) (κ : Δ → Γ) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω + κ (E' ω)) E') :=
  h.finite_polynomial_system_estimate fun d => Equiv.addRight (κ d)

theorem siegel_uniformization_1.uniform_pair_to_vector {E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 fun ω α => ![E, E'] α ω := by
  convert h.comp (uniform_fibers_of_equiv (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem siegel_uniformization_1.exists_filtered_generators (h : siegel_uniformization_1 E) : ∃ B : FilteredNilpotentGenerators, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.periodic_relation_of_coefficients (Z := fun _ => ()) (indep_of_disjoint_supports hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {x y : (characteristic_locus → Γ) → W.M.F}

theorem Eqv.independent_sum_matrix_estimate (hx : Eqv x) (hy : Eqv y) (h₀ : siegel_uniformization_1 E₀) (h : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (x E) (y E) = matrix_family_bilinear_form (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, bilinear_form_smul_invariant_1]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smul_box_add, hx g E hE, hy g E hE]

theorem Le.smul_mono_of_nonnegative [AddCommGroup Γ] (hx : Le x x) {ϱ h_loc_11591 : ℝ≥0} (h_loc_1054 : ϱ ≤ h_loc_11591) :
    Le (fun E => ϱ • x E) fun E => h_loc_11591 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_loc_1054
  simp only
  rw [← add_smul_add_smul_same, ← add_smul_add_smul_same, ← smul_metric_cone_box, ← smul_metric_cone_box, hx E E' hE]

end siegel_uniformization_1

private theorem even_fiber_top_eq (g : fib_100 p j) (l : ℕ) : (fiber_nilpotent_generators_1 even_embedding g l).top W = witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) := by
  unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition
  rw [even_embedding_coordinate_form]

open PrimeLinearIndependence_1

namespace PrimeMeasureIndependence

theorem ray_zero_eq_cast (x : ZMod (p ^ (j + 1))) :
    admissible_ray_of_local_bounds p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [admissible_ray_of_local_bounds]

theorem reduce_lie_equations_ne_zero (i : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := by simp [reduce_lie_equation]

theorem even_coordinate_uniformization (g : fib_100 p j) (i : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) := uniformization_of_reduction_ne_zero (reduce_fiber_coordinate_ne_zero g i)

theorem lie_equations_uniformization (i : ℕ) : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j)) := uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero i)

theorem uniformization_even_coordinate_pair (g : fib_100 p j) : siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) := by
  obtain ⟨c, hc⟩ := exists_limit_model_of_coprime_sequences g
  have li := (linear_independent_single_pair (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := siegel_uniformization_of_reduction even_embedding ![exists_fraction_of_adjoin_eq g 0, exists_fraction_of_adjoin_eq g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, reduce_lie_equation])
  exact this.comp (uniform_fibers_of_equiv (piFinTwoEquiv _))

theorem exists_fiber_index_with_endpoints {a b : weighted_polynomial_submodule_of_lattice_pairs p j} (h : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime a, reduce_finsupp_mod_prime b]) :
    ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = a ∧ exists_fraction_of_adjoin_eq g 1 = b := by
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end PrimeMeasureIndependence

open PrimeMeasureIndependence

theorem Eqv.smul_even_coordinate {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    lie_representation_of_adjoint_generation _ even_embedding g • x (even_coordinate_form a) = x (even_coordinate_form (g.1 a)) := by
  rw [hx _ _ (uniformization_of_reduction_ne_zero ha), residue_coordinate_equivariance even_embedding (two_le_prime_pow_succ (p := p) (j := j))]

theorem Eqv.even_coordinate_polynomial_criterion [W.IsDense] {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (g : fib_100 p j) {i i' : ℕ}
    (h : i ≠ i') : (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W (x (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) := by
  have u := even_coordinate_uniformization (1 : fib_100 p j) i'
  have e : x (even_coordinate_form (exists_fraction_of_adjoin_eq g i')) = lie_representation_of_adjoint_generation _ even_embedding g • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i')) :=
    (hx.smul_even_coordinate g (reduce_fiber_coordinate_ne_zero 1 i')).symm
  rw [e, FilteredNilpotentGenerators.uniform_polynomial_criterion, fiber_nilpotent_generators_1, inv_smul_smul]
  refine ((hx.exists_base_coordinates_of_galois_stable_line u).supported_on_of_depends_on (I := {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i')}) fun ω ω' hω => ?_).exists_common_exceptional_integer
    (Finset.disjoint_singleton.2 fun e => h (even_embedding.injective (congrArg Prod.snd e)))
  rw [is_algebraic_of_polynomial_relation, even_coordinate_form, lie_preservation_equations, gram_single_eq]
  unfold exists_geometric_bound_of_generators
  rw [hω _ (by simp)]

namespace PrimeMeasureIndependence

private theorem sum_pair_eq_binary_sum {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : prime_power_fiber_scaling_finset_sum {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [prime_power_fiber_scaling_finset_sum, h, MetricCone.box_zero_eq_top]
  exact MetricCone.binary_sum_comm _ _

theorem sum_character_eq_pair {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : prime_power_fiber_scaling_finset_sum s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [prime_power_fiber_scaling_finset_sum, MetricCone.box_zero_eq_top]
    · exact sum_pair_eq_binary_sum hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [prime_power_fiber_scaling_finset_sum, hu, hab, MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1]

theorem radial_map_eq_smul {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (n n' : X) (c : ℝ≥0) :
    norm_kronecker_eq_mul n n' c = c • n := by
  simp [norm_kronecker_eq_mul, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), MetricCone.box_zero_eq_top]

theorem reindexed_weighted_element_two_single (g : fib_100 p j) (a b : ℝ≥0) :
    reindexed_weighted_element W even_embedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ b • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) := by
  unfold reindexed_weighted_element
  rw [sum_character_eq_pair zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [norm_kronecker_eq_mul])]
  · simp [radial_map_eq_smul, even_fiber_top_eq]
  · contrapose! hi
    simp_all

theorem normalized_log_height_bound (g : fib_100 p j) (a : ℝ≥0) :
    reindexed_weighted_element W even_embedding g (Finsupp.single 0 (a : ℝ)) = a • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) := by
  simpa using reindexed_weighted_element_two_single (W := W) g a 0

theorem even_embedding_counterexample_bound (g : fib_100 p j) (i : ℕ) :
    reindexed_weighted_element W even_embedding g (Finsupp.single i (-1)) = (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W := by
  simp [reindexed_weighted_element, prime_power_fiber_scaling_finset_sum, norm_kronecker_eq_mul, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end PrimeMeasureIndependence

theorem fiber_weight_condition_1.pow_mul_mem_of_span_mul_le {G : ReductionCompatible W j} {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) : u ∈ local_model_submodule_2 G g :=
  subset_closure ⟨β, hu⟩

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
