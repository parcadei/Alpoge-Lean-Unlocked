module

public import P.ExistsUniformTraceBound_M40156
public import P.TransferPairSumEqCardSmul_M69044

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteAverages
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime]

section NormalizedActionData
theorem linear_independent_pair_of_kernel {d d' : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem coordinate_projection_condition_2 (a : ℕ) : etale_chart_condition p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
  {d d' : finite_coordinate_space p} {φ φ' : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ')
include hγ hγ' hφ hφ'
theorem filtration_estimate_of_indep (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.independence_condition k)
    (hk' : B.independence_condition k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.adj_100 hγ hφ h₁
  have o₂ := B.adj_100 hγ' hφ' h₂
  have p₁ : ∀ k, B.independence_condition k → MetricCone.HomogeneousEliminationData (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.filtration_split_iff k).1 ((hk.frame_vanishing_and_independence hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.independence_condition k → MetricCone.HomogeneousEliminationData (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.filtration_split_iff k).1 ((hk.frame_vanishing_and_independence hγ').2.2 d' φ' hφ' h₂)
  have p₃ : MetricCone.HomogeneousEliminationData (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [MetricCone.HomogeneousEliminationData, B.bilinear_eq_zero_of_linear_independent hγ hγ' (linear_independent_pair_of_kernel hd h₃ h₂), B.pairing_zero_of_chart_vanishes hγ hγ' hφ' hd h₃, add_zero]
  rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc o₂ (MetricCone.HomogeneousEliminationData.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), binary_sum_comm _ k',
    ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc o₁ (p₁ k' hk') (p₁ k hk), binary_sum_comm k' k,
    MetricCone.HomogeneousEliminationData.indep_pair_reassoc o₂ (p₂ _ (B.admissible_locus_structure.cone.box _ hk _ hk')) p₃]
theorem integral_sq_le_pairing (hδ : measurable_bounded_on_fundamental_interval p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ matrix_family_bilinear_form (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := linear_independent_pair_of_kernel hd h₃ (h₄.trans_ne one_ne_zero)
  have h_loc_8641 := linear_independent_pair_of_kernel (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : etale_chart_condition p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_pairing_cone_of_dual_family ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have h_loc_2410 := hγ.fg_adjoin_and_is_transcendence_basis hδ.1
  have h_loc_24820 := hγ'.fg_adjoin_and_is_transcendence_basis hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.add_independent_shear_invariant hδ li, binary_sum_comm _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.configuration_add_eq_union hδ h_loc_2410 hd', B.configuration_add_eq_union hδ h_loc_24820 hs]
    exact partial_add_interchange flat (mem _ 0 hδ).1 (mem _ 0 h_loc_2410).1 (mem _ 1 hδ).1 (mem _ 1 h_loc_24820).1
  have i₁ := pairing_box_add_of_opposite (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := pairing_box_add_of_opposite (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := pairing_box_add_of_opposite (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.bilinear_form_eq_integral_mul hδ hδ hd, B.bilinear_eq_zero_of_linear_independent hδ hδ li] at i₂
  rw [B.bilinear_eq_zero_of_linear_independent hδ h_loc_2410 li, B.bilinear_eq_zero_of_linear_independent hδ h_loc_24820 h_loc_8641] at i₃
  rw [split]
  linarith
end NormalizedActionData

variable {W : prime_measure_space_2 p} {j : ℕ}
theorem reduce_lie_equation (m : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single m 1 := by
  rw [reduce_finsupp_mod_prime, Finsupp.mapRange_single, first_digit_one]
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b := Finsupp.mapRange_add residue_digit_zero_add a b
theorem reduce_lie_equations_ne_zero (m : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := by simp [reduce_lie_equation]
theorem sequence_locus_even_coordinate_form : sequence_locus_condition fun m => even_coordinate_form (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) := fun _ _ _ i => uniformization_even_coordinates 1 i
theorem lie_equations_split_at_zero {m : ℕ} (hm : m ≠ 0) : ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = lie_preservation_equations 0 + lie_preservation_equations m ∧ exists_fraction_of_adjoin_eq g m = lie_preservation_equations m := by
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix (p := p) (n := j) ![lie_preservation_equations m, lie_preservation_equations 0 + lie_preservation_equations m] (by
    convert linear_independent_pair_of_kernel (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [reduce_finsupp_mod_prime_add, reduce_lie_equation]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem reindexed_weighted_element_two_single (g : fib_100 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    reindexed_weighted_element W even_embedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) ⊞₂ t • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), norm_kronecker_eq_mul n n' c = c • n := fun n n' c => by
    simp [norm_kronecker_eq_mul, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [reindexed_weighted_element, supp, sum_pair_eq_binary_sum hab, (even_embedding_coordinate_form g a).top, (even_embedding_coordinate_form g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l)
  (hG : Num_100 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : ReductionCompatible W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem eqv_smul_valuation (c : ℝ≥0) : Eqv fun E : characteristic_locus → ZMod (p ^ (j + 1)) => c • witt_lift_matrix_condition W E := fun g E hE => by
  rw [smul_comm, smul_local_observable g hE.1]
include h hG
theorem even_coordinate_valuation_condition (g : fib_100 p j) (i : ℕ) (c : ℝ≥0) : fiber_weight_condition_1 G g (Finsupp.single i c) (c • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  fiber_single_of_pairing_eq h hG g i (eqv_smul_valuation c) (valuation_matrix_le_self.smul c) fun L hL => by
    rw [bilinear_form_smul_left, (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem even_coordinate_average (hc : c ≠ 0) (le : c ≤ ϱ) :
    fiber_weight_condition_1 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m))) := by
  obtain ⟨g, g₀, g₁⟩ := lie_equations_split_at_zero (p := p) (j := j) hm
  have h_loc_1054 : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := fiber_weight_condition_1.box h hG (hx.lift_single_coordinate_1 h hG g m) (even_coordinate_valuation_condition h hG g 0 c)
  rw [g₀, g₁, even_coordinate_form, even_coordinate_form, form_add_period] at this
  refine fiber_weight_condition_1.congr h hG this ?_
  rw [reindexed_weighted_element_two_single g hm h_loc_1054 hc, reindexed_weighted_element_two_single 1 hm h_loc_1054 hc, g₀, g₁, even_coordinate_form, even_coordinate_form, form_add_period, binary_sum_comm, binary_sum_comm (ϱ • _)]
  exact Le.valuation_bound_mono_1 (eqv_smul_valuation c) (valuation_matrix_le_self.smul c) le _ _ (sequence_locus_even_coordinate_form.exi_114 hm.symm)

theorem coordinate_measure_sum_relation (le : c ≤ ϱ) : O.transfer_invariant_valuation_predicate (local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m))) =
    ((ϱ • O.G' (lie_preservation_equations m) ⊞₂ c • O.G' (lie_preservation_equations 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.transfer_invariant_valuation_predicate (c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) := by
  obtain ⟨g, g₀, g₁⟩ := lie_equations_split_at_zero (p := p) (j := j) hm
  have pair := sequence_locus_even_coordinate_form (p := p) (j := j).exi_114 hm.symm
  have relative_measure_eq_exp : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (even_coordinate_form (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j)) (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j))) := by
    rw [even_coordinate_form, even_coordinate_form, form_add_period]
    exact siegel_uniformization_sum_transfer pair
  have hS := uniformization_right relative_measure_eq_exp
  have disjoint_average_norm_dist_bounds : reduce_finsupp_mod_prime (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [reduce_finsupp_mod_prime_add, reduce_lie_equation, reduce_lie_equation]
  have h_loc_636 : reduce_finsupp_mod_prime (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := fun e => by simpa [disjoint_average_norm_dist_bounds, hm.symm] using DFunLike.congr_fun e 0
  have affine_lie_morphism_of_torsion_fixed := (O.unit_lift h hG).smul h hG c
  have length_sq_le := fun c => (O.exists_successor_lift h hG).smul h hG c
  simp only [mul_one] at affine_lie_morphism_of_torsion_fixed length_sq_le
  have split : local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m)) = (x (even_coordinate_form (lie_preservation_equations m)) ⊞₂ c • reduction_compatible_succ G (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) ⊞₂
      c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m)) := by
    rw [← (indep_dist_and_assoc (indep_of_joint_uniformization relative_measure_eq_exp) (hx.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ (siegel_uniformization_fst_of_prod_1 relative_measure_eq_exp)) (hx.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 relative_measure_eq_exp))
      (affine_lie_morphism_of_torsion_fixed.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hS) ((box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ ((hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line hS))).2, ← smul_metric_cone_box, hG.measure_decomposition h hS,
      even_coordinate_form, even_coordinate_form, even_coordinate_form, form_add_period]
    rfl
  have u₁ := hx.lift_single_coordinate_1 h hG g m
  have finite_index_system_data := affine_lie_morphism_of_torsion_fixed.lift_single_coordinate_1 h hG g 0
  have u₃ := even_coordinate_valuation_condition h hG g 0 c
  have v₁ := (length_sq_le ϱ).lift_single_coordinate_1 h hG g m
  have v₂ := (length_sq_le c).lift_single_coordinate_1 h hG g 0
  have w₁ := (length_sq_le ϱ).lift_single_coordinate_1 h hG 1 m
  have w₂ := (length_sq_le c).lift_single_coordinate_1 h hG 1 0
  have C0 := (projective_reduction_pairing_bound h hG g 0).2
  rw [g₀] at finite_index_system_data u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G d) ((x (even_coordinate_form (lie_preservation_equations m)) ⊞₂ c • reduction_compatible_succ G (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) ⊞₂
      c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (x (even_coordinate_form (lie_preservation_equations m)) ⊞₂ c • reduction_compatible_succ G (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) +
        matrix_family_bilinear_form (lifting_coefficient_condition G d) (c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) := by
    filter_upwards [fiber_weight_condition_1.box h hG u₁ finite_index_system_data, fiber_weight_condition_1.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [residue_set_bot h hG] at e₃
    rw [← split, e₁.2, matrix_family_bilinear_form_smul_right, e₃, mul_zero, add_zero, ← e₂.2, even_coordinate_form, even_coordinate_form, even_coordinate_form, form_add_period]
    rfl
  have h_loc_13139 : ϱ • O.G' (lie_preservation_equations m) ⊞₂ c • O.G' (lie_preservation_equations 0 + lie_preservation_equations m) = ϱ • O.G' (lie_preservation_equations m) ⊞₂ c • O.G' (lie_preservation_equations 0) := by
    have e := (length_sq_le c).mono h hG (length_sq_le ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← form_add_period, binary_sum_comm, binary_sum_comm (c • _)] at e
    simp only [← O.T.map_nnreal_smul_1]
    rw [← (fiber_map_dist_and_add h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (fiber_map_dist_and_add h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have local_derivation_defect_le : ∀ (c : ℝ≥0) (a : weighted_polynomial_submodule_of_lattice_pairs p j), reduce_finsupp_mod_prime a ≠ 0 → O.Z.independence_condition (c • O.G' a) := fun c a ha =>
    O.Z.admissible_locus_structure.cone.smul c _ (O.image_condition_of_nonzero_reduction h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, PrimeLinearModel.transfer_invariant_valuation_predicate, (O.T.transfer_dist_and_add_of_eventually_additive add).2, (fiber_map_dist_and_add h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, finite_index_system_data⟩)).2.1,
    ← PrimeLinearModel.transfer_invariant_valuation_predicate, ← PrimeLinearModel.transfer_invariant_valuation_predicate, hx.transfer_even_coordinate_form h hG (reduce_lie_equations_ne_zero m), affine_lie_morphism_of_torsion_fixed.transfer_even_coordinate_form h hG h_loc_636, disjoint_average_norm_dist_bounds, reduce_lie_equation, const,
    filtration_estimate_of_indep O.Z hx.frame_vanishing_and_independence (measurable_bounded_on_fundamental_interval.const c) (coordinate_projection_condition_2 m) (coordinate_projection_condition_2 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (local_derivation_defect_le _ _ (reduce_lie_equations_ne_zero m)) (local_derivation_defect_le _ _ h_loc_636), h_loc_13139]

omit hx hm in
theorem generator_size_sq (m : ℕ) : isi_100 (O.G' (lie_preservation_equations m)) ^ 2 = j * det_scaled_evaluations_eq_smul η := by
  rw [PrimeLinearModel.G', PrimeLinearModel.transfer_invariant_valuation_predicate, Fin_101.MeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit, (Mri_100.pairing_le_and_norm_eq _ _ _ _ 0).2]
  exact hG.norm_sq_eq_step_sum h ((uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero m)).comp (residue_map_of_le j.le_succ))

theorem eventually_plane_integral_estimate (le : c ≤ ϱ) : c * c * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m))))
      (c • O.G' (lie_preservation_equations 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : measurable_bounded_on_fundamental_interval p ((fun _ => c) ⊓ β) := (measurable_bounded_on_fundamental_interval.const c).min hx.frame_vanishing_and_independence.1
  have pair := sequence_locus_even_coordinate_form (p := p) (j := j).exi_114 hm.symm
  have relative_measure_eq_exp : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j))) := by
    rw [even_coordinate_form, even_coordinate_form, form_add_period]
    exact uniformization_add_left pair
  have h_le_391 := (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx
  have exists_cartan_fixed_pointwise : bou_100 (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j)) (c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ ((hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_right relative_measure_eq_exp))
  have k₀ := O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero 0)
  have k₁ := O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero m)
  have cone := O.Z.admissible_locus_structure.cone
  have ne : ∀ m, (Finsupp.single m 1 : finite_coordinate_space p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : finite_coordinate_space p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ matrix_family_bilinear_form (O.G' (lie_preservation_equations 0)) (O.G' (lie_preservation_equations m)) :=
    (bilinear_form_eq_zero_of_indep (indep_of_joint_uniformization pair) (h_le_391.preserved_under_nonneg_shift _ (siegel_uniformization_fst_of_prod_1 pair)) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 pair))
      (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_right pair))).ge.trans (Mri_100.pairing_le_and_norm_eq _ _ _ _ _).1
  have a₂ : 0 ≤ matrix_family_bilinear_form (O.G' (lie_preservation_equations 0)) (O.transfer_invariant_valuation_predicate (c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m)))) :=
    (bilinear_form_eq_zero_of_indep (indep_of_joint_uniformization relative_measure_eq_exp) (h_le_391.preserved_under_nonneg_shift _ (siegel_uniformization_fst_of_prod_1 relative_measure_eq_exp)) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 relative_measure_eq_exp)) exists_cartan_fixed_pointwise).ge.trans
      (Mri_100.pairing_le_and_norm_eq _ _ _ _ _).1
  have a₃ := pairing_box_add_of_opposite (O.G' (lie_preservation_equations 0)) (ϱ • O.G' (lie_preservation_equations m)) (c • O.G' (lie_preservation_equations 0))
  have a₄ := pairing_box_add_of_opposite (O.G' (lie_preservation_equations 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, generator_size_sq h hG] at a₃
  rw [(k₀.frame_vanishing_and_independence hx.frame_vanishing_and_independence).1 _ (ne m), (k₀.frame_vanishing_and_independence (measurable_bounded_on_fundamental_interval.const c)).1 _ ne'] at a₄
  have b₁ := (NormalizedActionData.independence_condition.frame_vanishing_and_independence (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_sq_le_pairing O.Z hx.frame_vanishing_and_independence (measurable_bounded_on_fundamental_interval.const c) (coordinate_projection_condition_2 0) (coordinate_projection_condition_2 m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.localized_indicator_weight_sub_eq h hG hδ (exists_cartan_fixed_pointwise.mono (Z' := fin_110 (prime_measure_indices _ even_embedding _)) fun _ _ e =>
    depends_on_of_support_subset_range even_embedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, matrix_family_bilinear_form z k + matrix_family_bilinear_form z b + matrix_family_bilinear_form z w ≤ matrix_family_bilinear_form z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (pairing_box_add_of_opposite z k b) le_rfl).trans (pairing_box_add_of_opposite z _ w)
  rw [coordinate_measure_sum_relation h hG hx hm le]
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (O.G' _), matrix_family_pairing_comm _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [matrix_family_pairing_comm] at b₁
    linarith

end Ari_102.PrimeLocalAnalysis.FiniteAverages
