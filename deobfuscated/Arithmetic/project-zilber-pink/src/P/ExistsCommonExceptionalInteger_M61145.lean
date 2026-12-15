module

public import P.ExistsFiniteFiberOffExceptionalSet_M11855

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (finite_configuration_1 singleton_configuration_card depends_on_of_observable depends_on_of_finite_support depends_on_pair_union exists_residue_reindex)
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (is_iff_ker_eq uniformizations_equivalent joint_law_eq_of_uniform_indep siegel_uniformization_fst_of_prod_1 siegel_uniformization_of_card_eq uniformization_right)
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (reindex_mul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
export _root_.Ari_102.PrimeLocalAnalysis.Loc (exi_114)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (disjoint_average_norm_dist_bounds exists_surjective_reduction_mod_prime finite_projection_uniformization siegel_uniformization_of_reduction uniformization_projective_transform joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

private theorem ray_zero_eq_cast (x : ZMod (p ^ (j + 1))) :
    admissible_ray_of_local_bounds p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem reduce_finsupp_smul (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) :
    reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a :=
  Finsupp.ext fun _ => residue_zero_mul _ _

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b :=
  Finsupp.ext fun _ => residue_digit_zero_add _ _

theorem reduce_finsupp_smul_1 (s : ZMod p) (a : weighted_polynomial_submodule_of_lattice_pairs p j) :
    reduce_finsupp_mod_prime ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduce_finsupp_mod_prime a := by
  rw [reduce_finsupp_smul, ray_zero_eq_cast, map_natCast, ZMod.natCast_zmod_val]

theorem reduce_lie_equation (i : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single i 1 := by
  ext m; simp [reduce_finsupp_mod_prime, lie_preservation_equations, Finsupp.single_apply, ray_zero_eq_cast]

private theorem fiber_reduction_apply (g : fib_100 p j) (l : ℕ) :
    ((exists_surjective_reduction_mod_prime (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l) := by
  rw [← reduce_lie_equation]; exact (exists_surjective_reduction_mod_prime (p := p) (n := j)).choose_spec.2.1 g _

private theorem reduce_fiber_element_ne_zero (g : fib_100 p j) (l : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l) ≠ 0 := by
  rw [← fiber_reduction_apply]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((exists_surjective_reduction_mod_prime (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem linear_independent_reduced_pair (g : fib_100 p j) : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0), reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((exists_surjective_reduction_mod_prime (p := p) (n := j)).choose g).1.toLinearMap
    ((exists_surjective_reduction_mod_prime (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (fiber_reduction_apply g _).symm

def exists_conjugate_correspondence : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem ne_conjugate_correspondence (s : OnePoint (ZMod p)) : s ≠ exists_conjugate_correspondence s := by
  induction s using OnePoint.rec <;> simp [exists_conjugate_correspondence]

theorem projective_conjugate_pair_compatible {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![projective_linear_combination_1 p d d' s, projective_linear_combination_1 p d d' (exists_conjugate_correspondence s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [projective_linear_combination_1, exists_conjugate_correspondence] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem projective_linear_combination_ne_zero {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    projective_linear_combination_1 p d d' s ≠ 0 :=
  (projective_conjugate_pair_compatible h s).ne_zero 0

structure FiberLineRelation (g g' : fib_100 p j) (s : OnePoint (ZMod p)) : Prop where
  line : even_coordinate_form (exists_fraction_of_adjoin_eq g' 0) = projective_linear_combination (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s
  even_form_second_eq : even_coordinate_form (exists_fraction_of_adjoin_eq g' 1) = projective_cases (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s
  reduce_first_eq : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' 0) = projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) s
  reduce_second_eq : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' 1) = projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) (exists_conjugate_correspondence s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' ({0, 1} : Finset ℕ))

theorem comparison_generators_eq (g : fib_100 p j) (s : OnePoint (ZMod p)) : ∃ g', FiberLineRelation g g' s := by
  have h := linear_independent_reduced_pair g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := linear_independent_of_local_matrix ![exists_fraction_of_adjoin_eq g 1, exists_fraction_of_adjoin_eq g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : exists_fraction_of_adjoin_eq g' 0 = exists_fraction_of_adjoin_eq g 1 := hg 0
    have e₁ : exists_fraction_of_adjoin_eq g' 1 = exists_fraction_of_adjoin_eq g 0 := hg 1
    refine ⟨g', congrArg even_coordinate_form e₀, congrArg even_coordinate_form e₁, congrArg reduce_finsupp_mod_prime e₀, by simp [e₁, projective_linear_combination_1, exists_conjugate_correspondence], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have disjoint_average_norm_dist_bounds : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • exists_fraction_of_adjoin_eq g 1) =
        reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0) + s • reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1) := by
      rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1]
    obtain ⟨g', hg⟩ := linear_independent_of_local_matrix ![exists_fraction_of_adjoin_eq g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • exists_fraction_of_adjoin_eq g 1, exists_fraction_of_adjoin_eq g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact disjoint_average_norm_dist_bounds
        · rfl)
      Fin.valEmbedding
    have e₀ : exists_fraction_of_adjoin_eq g' 0 = exists_fraction_of_adjoin_eq g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • exists_fraction_of_adjoin_eq g 1 := hg 0
    have e₁ : exists_fraction_of_adjoin_eq g' 1 = exists_fraction_of_adjoin_eq g 1 := hg 1
    refine ⟨g', ?_, congrArg even_coordinate_form e₁, (congrArg reduce_finsupp_mod_prime e₀).trans disjoint_average_norm_dist_bounds, congrArg reduce_finsupp_mod_prime e₁, ?_⟩
    · rw [e₀, even_coordinate_form, form_add_period, gram_form_smul]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem is_algebraic_of_polynomial_relation (i : ℕ) : even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i) = exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i) :=
  gram_single_eq even_embedding i

theorem uniformization_even_coordinate_pair (g : fib_100 p j) : siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv (siegel_uniformization_of_reduction even_embedding ![exists_fraction_of_adjoin_eq g 0, exists_fraction_of_adjoin_eq g 1] (by
    convert linear_independent_reduced_pair g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem siegel_uniformization_even (g : fib_100 p j) (i : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) :=
  (joint_iff_marginals_and_independence.1 (siegel_uniformization_of_reduction even_embedding (fun _ : Fin 1 => exists_fraction_of_adjoin_eq g i)
    (linearIndependent_unique_iff.2 (reduce_fiber_element_ne_zero g i)))).1 0

theorem exists_disjoint_reindexing {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ E₁ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) ∧ prime_power_lift_condition_reindex σ E₂ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1) :=
  FiniteMeasureModels.weight_three_modular_form_comparison hE.1 (uniformization_even_coordinate_pair 1).1
    (FiniteMeasureModels.uniformizations_equivalent hE (uniformization_even_coordinate_pair 1))

private theorem generator_depends_on_singleton (q l : ℕ) : DependsOn (exists_geometric_bound_of_generators q l) ({sum_sq_norm_inner_matrix_mul_vec_eq q l} : Finset prime_measure_index) :=
  fun ω ω' h => by simp only [exists_geometric_bound_of_generators, h (sum_sq_norm_inner_matrix_mul_vec_eq q l) (by simp)]

theorem exists_residue_reindexing {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z) :
    ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ E₁ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) ∧ prime_power_lift_condition_reindex σ E₂ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1) ∧
      characteristic_label_condition p j (prime_power_lift_condition_reindex σ Z) := by
  have hq := two_le_prime_pow_succ p j
  obtain ⟨I₁, hI₁⟩ := int_109.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (FiniteMeasureModels.finite_configuration_1 (insert (sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [FiniteMeasureModels.finite_configuration_1, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ SizedAtLeastTwo.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1) + 1) k) I₁ with blo_104
  set N := Fintype.card (FiniteMeasureModels.finite_configuration_1 J) with h_arg_2983
  have hn : sum_sq_norm_inner_matrix_mul_vec_eq N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (FiniteMeasureModels.finite_configuration_1 {sum_sq_norm_inner_matrix_mul_vec_eq N k'}) = N :=
    FiniteMeasureModels.singleton_configuration_card (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have h_loc_1234 : (FilteredNilpotentGenerators.extract_weighted_indices {sum_sq_norm_inner_matrix_mul_vec_eq N k'}).Is fun ω => e (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq N k'} ω) :=
    FiniteMeasureModels.is_iff_ker_eq.2 (by rw [← ker_finite_coordinate_projection {sum_sq_norm_inner_matrix_mul_vec_eq N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have h_loc_20584 : siegel_uniformization_1 fun ω => e (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq N k'} ω) := FiniteMeasureModels.siegel_uniformization_of_card_eq h_loc_1234 hcard
  obtain ⟨g, h_loc_2516, -⟩ := FiniteMeasureModels.exists_residue_reindex (Finset.disjoint_singleton_left.2 hn)
    h_loc_1234 (FiniteMeasureModels.is_iff_ker_eq.2 (ker_finite_coordinate_projection J)) h_loc_20584 (finite_projection_uniformization J)
  have h_lt_599 : DependsOn (prime_power_lift_condition_reindex g Z) ↑({sum_sq_norm_inner_matrix_mul_vec_eq N k'} : Finset prime_measure_index) := by
    refine FiniteMeasureModels.depends_on_of_observable (FiniteMeasureModels.depends_on_of_finite_support h_loc_1234) ?_
    rw [← h_loc_2516]
    have hJ' : DependsOn Z (J : Set prime_measure_index) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : observable_relation Z (fin_110 J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (fin_110 J)) ω ω' := e
      rw [ker_finite_coordinate_projection] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have h_linIndep_45 : ∀ l, DependsOn (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) l)) ↑({sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding l)} : Finset prime_measure_index) :=
    fun l => by rw [is_algebraic_of_polynomial_relation]; exact generator_depends_on_singleton _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have h_le_5885 : Indep (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1))) (prime_power_lift_condition_reindex g Z) := by
    refine indep_of_disjoint_supports (FiniteMeasureModels.depends_on_pair_union (h_linIndep_45 0) (h_linIndep_45 1)) h_lt_599
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := uniformization_even_coordinate_pair (1 : fib_100 p j)
  obtain ⟨h, h_loc_4725, h_le_8398⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (Loc.exi_114 (siegel_uniformization_1.prime_power_lift_condition_reindex hE g).1 ⟨_, h_lt_599⟩)
      (Loc.exi_114 hU.1 ⟨_, h_lt_599⟩)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep (Indep.prime_power_lift_condition_reindex int_109 g) h_le_5885
        (FiniteMeasureModels.uniformizations_equivalent (siegel_uniformization_1.prime_power_lift_condition_reindex hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{sum_sq_norm_inner_matrix_mul_vec_eq N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [FiniteMeasureModels.reindex_mul]; exact congrArg (fun F ω => (F ω).1) h_loc_4725
  · rw [FiniteMeasureModels.reindex_mul]; exact congrArg (fun F ω => (F ω).2) h_loc_4725
  · rw [FiniteMeasureModels.reindex_mul, h_le_8398]; exact h_lt_599
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem local_integrality_smul (σ : residue_coordinate_space) (x : W.M.F) : isi_100 (σ • x) = isi_100 x :=
  (congrArg (dist _) (pri_109 σ).symm).trans (dist_smul σ x 0)

theorem pair_sum_reindex {q y : ReductionCompatible W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (σ : residue_coordinate_space) (s) : σ • scaled_pair_sum q y E₁ E₂ s = scaled_pair_sum q y (prime_power_lift_condition_reindex σ E₁)
        (prime_power_lift_condition_reindex σ E₂) s := by
  have hl := uniformization_projective_transform hE s
  rw [scaled_pair_sum, scaled_pair_sum, smul_box_add, hq σ _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hl.1),
    hy σ _ (FiniteMeasureModels.uniformization_right hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem uniform_criterion_even_embedding {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (g : fib_100 p j) : (fiber_nilpotent_generators_1 even_embedding g 0).uniform_polynomial_criterion W
    (x (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) := by
  have hq := two_le_prime_pow_succ p j
  have wed_100 : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g)⁻¹ (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1) := by
    rw [← map_inv, even_coordinate_form, residue_coordinate_equivariance even_embedding hq]
    congr 1
    show (g⁻¹ * g).1 (lie_preservation_equations 1) = lie_preservation_equations 1
    rw [inv_mul_cancel]
    rfl
  change finite_prime_integrable_all_steps W {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding 0)} ((lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g)⁻¹ • x (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)))
  rw [hx _ _ (siegel_uniformization_even g 1), wed_100]
  have hl : supported_on_variables {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding 1)} (x (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1))) :=
    bou_100.supported_on_of_depends_on (Eqv.exists_base_coordinates_of_galois_stable_line hx (siegel_uniformization_even 1 1))
      (by rw [is_algebraic_of_polynomial_relation]; exact generator_depends_on_singleton _ _)
  refine supported_on_variables.exists_common_exceptional_integer hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem prime_level_condition_1.exists_common_exceptional_integer {y : W.M.F} (hy : prime_level_condition_1 p j y) (i : ℕ) : (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).uniform_polynomial_criterion W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change finite_prime_integrable_all_steps W {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)} ((lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact supported_on_variables.exists_common_exceptional_integer hI (Finset.disjoint_singleton_left.2 (hA _))

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
