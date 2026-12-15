module

public import P.TwoPointTestFunction_M45839

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}

section NormalizedActionData
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {B : NormalizedActionData p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : finite_coordinate_space p}
theorem coordinate_projection_condition_2 (i : ℕ) : etale_chart_condition p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem elimination_of_coord_ne_zero (hγ : measurable_bounded_on_fundamental_interval p γ) (hy : B.independence_condition y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.HomogeneousEliminationData (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  elimination_data_of_compatible_pair (B.adj_100 hγ (coordinate_projection_condition_2 i) hd) ((hy.frame_vanishing_and_independence hγ).2.2 d _ (coordinate_projection_condition_2 i) hd)
theorem add_frame_right_comm (hγ : measurable_bounded_on_fundamental_interval p γ) (hy : B.independence_condition y) (hy' : B.independence_condition y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [binary_sum_comm _ y', binary_sum_comm y y', MetricCone.HomogeneousEliminationData.indep_pair_reassoc (B.adj_100 hγ (coordinate_projection_condition_2 i) hi) (elimination_of_coord_ne_zero hγ hy' hi)
    (elimination_of_coord_ne_zero hγ hy hi)]
theorem mixed_sum_interchange (hγ : measurable_bounded_on_fundamental_interval p γ) (hy : B.independence_condition y) (hy' : B.independence_condition y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have adj_100 := B.adj_100 hγ (coordinate_projection_condition_2 i) hd
  have par : MetricCone.HomogeneousEliminationData (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [MetricCone.HomogeneousEliminationData, matrix_family_pairing_comm, B.bilinear_eq_zero_of_linear_independent hγ hγ ind, B.pairing_zero_of_chart_vanishes hγ hγ (coordinate_projection_condition_2 i) ne hd', add_zero]
  rw [binary_sum_comm, ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 (MetricCone.HomogeneousEliminationData.box adj_100 (elimination_of_coord_ne_zero hγ hy' hd) par) (elimination_of_coord_ne_zero hγ hy hd),
    add_frame_right_comm hγ hy' hy ne, binary_sum_comm y' y, binary_sum_comm (B.F γ d),
    MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 (elimination_of_coord_ne_zero hγ (B.admissible_locus_structure.cone.box _ hy _ hy') hd) par]
end NormalizedActionData

omit [Fact p.Prime] in
theorem exceptional_relation_invariance {γ : residue_coordinate_space} {I J : Finset prime_measure_index} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : characteristic_locus}
    (h : exists_common_exceptional_integer J a b) : exists_common_exceptional_integer J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem TwoPointTestFunction.preserved_under_nonneg_shift (hΦ : TwoPointTestFunction O u Φ) : mem_polar_cone_1 Φ := by
  obtain ⟨Ξ, h_arg_3910, R⟩ := exists_invariant_orthogonality_data W j 2
  have p₁ := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η l) (measurable_bounded_interval_profile (p := p) η l)
  have p₂ := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η l) (measurable_bounded_on_fundamental_interval.const (p := p) 0)
  have g₀ := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  have mab_100 : SquareCornerBounds Ξ Φ (scale_transition_filtration D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.supported_on_of_depends_on (joint_parameter_comparison (residue_profile_equivariant p₁).eqv (residue_profile_equivariant p₂).eqv g₀.eventually_norm_sub_fderiv_le_second_variable))).trans hΦ.mab_100
  simpa using mab_100.preserved_under_nonneg_shift R.adj_100 ((box_cone_of_compatible_pair R.adj_100).box _ (R.residue_profile_orthogonality D p₁ two_pos) _ (R.residue_profile_orthogonality D p₂ one_lt_two))
    (polar_cone_add (residue_profile_equivariant p₁) (residue_profile_equivariant p₂) g₀.eventually_norm_sub_fderiv_le_second_variable) R.inv 0

include h hG
theorem adjoint_equivariant_1 (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul, (equivariant_filtration_up_succ h hG).eqv _ _ (uniformization_of_reduction_ne_zero ha), even_coordinate_form_equivariant]
theorem TwoPointTestFunction.move (hΦ : TwoPointTestFunction O u Φ) (g : fib_100 p j) : lie_representation_of_adjoint_generation _ even_embedding g • Φ ∈ reduction_fiber_set G g {0, 1} (RationalSymplecticTransport η l) ∧
    O.transfer_invariant_valuation_predicate (lie_representation_of_adjoint_generation _ even_embedding g • Φ) = prime_model_pair O (exists_fraction_of_adjoin_eq g 0) (exists_fraction_of_adjoin_eq g 1) ∧ (fiber_nilpotent_generators g 0 1).power_series_evaluation_condition (lie_representation_of_adjoint_generation _ even_embedding g • Φ) := by
  refine ⟨by simpa using reduction_fiber_set.move h hG hΦ.eventually_one_le_weighted_norm_sq g, ?_, by simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, fiber_nilpotent_generators] using hΦ.on⟩
  rw [PrimeLinearModel.transfer_invariant_valuation_predicate, ← fiber_action_eq_lie_smul, ← O.T.smul_transfer_eq_transfer_smul, ← PrimeLinearModel.transfer_invariant_valuation_predicate, hΦ.transfer_invariant_valuation_predicate, prime_model_pair, prime_model_pair, ← adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 0),
    ← adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 1), ← O.map_step_move h hG (measurable_bounded_interval_profile η l) g (reduce_lie_equations_ne_zero 0)]
  simp only [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, Fin_101.map_binary_sum, Fin_101.map_cone_smul]

theorem lift_mem_prime_fiber (O : PrimeLinearModel D η l G) (g : fib_100 p j) (a : ℕ) : G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) ∈ local_model_submodule_2 G g :=
  mem_fiber_of_witness ((O.exists_successor_lift h hG).lift_single_coordinate_1 h hG g a)
theorem lift_even_coordinate_sum (g : fib_100 p j) (a b c d : ℕ) : (O.G' (exists_fraction_of_adjoin_eq g a) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g b)) ⊞₂ (O.G' (exists_fraction_of_adjoin_eq g c) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g d)) =
    O.transfer_invariant_valuation_predicate ((G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) ⊞₂
      (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g c)) ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g d)))) := by
  have mem := lift_mem_prime_fiber h hG O g
  have cone := (fiber_closed_box_cone h hG g).1
  rw [PrimeLinearModel.transfer_invariant_valuation_predicate, (fiber_map_dist_and_add h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (fiber_map_dist_and_add h hG O.T (mem a) (mem b)).2.1, (fiber_map_dist_and_add h hG O.T (mem c) (mem d)).2.1]

theorem prime_model_pair_decomposition (i : ℕ) :
    prime_model_pair O (lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2)) (lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3)) ⊞₂ prime_model_pair O (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) =
      prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1) ⊞₂ prime_model_pair O (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := paired_shear_apply (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have local_derivation_defect_le : ∀ {a b : weighted_polynomial_submodule_of_lattice_pairs p j}, reduce_finsupp_mod_prime a ≠ 0 → reduce_finsupp_mod_prime b ≠ 0 → O.Z.independence_condition (RationalSymplecticTransport η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.admissible_locus_structure.cone.smul _ _ (pair_add_of_nonzero_reductions O h hG ha hb)
  have ind := linear_independent_reduced_pair (fiber_index_of_nat p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have bounded_decomposition_of_component_bounds : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j), reduce_finsupp_mod_prime (lie_preservation_equations (2 * i + 2) : weighted_polynomial_submodule_of_lattice_pairs p j)] :=
    linear_independent_reduced_pair 1 (by omega)
  have V := lift_even_coordinate_sum (O := O) h hG (fiber_index_of_nat p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := lift_even_coordinate_sum (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.lifted_filtration_properties h j.le_succ).2.1
  have e := bilinear_sum_mono (equivariant_filtration_up_succ h hG) (equivariant_filtration_up_succ h hG) (equivariant_filtration_up_succ h hG).eqv (equivariant_filtration_up_succ h hG).eqv flat flat _ _
    ((general_position_of_ne_1 zero_ne_one).exi_114 (general_position_of_ne_1 (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_of_pairwise_ne (by omega))).eventually_norm_sub_fderiv_le_second_variable
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, even_coordinate_form, even_coordinate_form, form_add_period, form_add_period] at V
  rw [prime_model_pair, prime_model_pair, prime_model_pair, mixed_sum_interchange hψ (local_derivation_defect_le (b₀ ▸ reduce_fiber_coordinate_ne_zero _ 0) (b₁ ▸ reduce_fiber_coordinate_ne_zero _ 1))
      (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) ind (i := 0) (by simp [reduce_finsupp_mod_prime_add, reduce_lie_equation]) (by simp [reduce_lie_equation]),
    mixed_sum_interchange hψ (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) bounded_decomposition_of_component_bounds (i := 0)
      (by simp [reduce_lie_equation]) (by simp [reduce_lie_equation]), reduce_finsupp_mod_prime_add, O.Z.add_independent_shear_invariant hψ bounded_decomposition_of_component_bounds, ← smul_metric_cone_box, ← smul_metric_cone_box, V]
  exact congrArg₂ (fun x y => RationalSymplecticTransport η l • x ⊞₂ y) ((congrArg O.transfer_invariant_valuation_predicate e).trans V'.symm) rfl

theorem TwoPointTestFunction.flat (hΦ : TwoPointTestFunction O u Φ) (i : ℕ) : lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ =
    Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := paired_coordinate_update (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := paired_shear_apply (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := swap_coordinate_pairs_spec (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 0 = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) := by rw [normalize_nsmul, c₀, ← a₀]
  have e₁ : exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 1 = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) := by rw [normalize_nsmul, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (fiber_index_right p j i * fiber_index_left p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (fiber_index_left p j i)
  have disjoint_span_image_1 : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_loc_20820 := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (g' := 1) c₀ c₁) m₂
  have sp : GermExpressionBound (fiber_index_of_nat p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = GermExpressionBound 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => exists_finite_eval_expansion (1 : fib_100 p j) hl
    have exists_residue_matrix_witness := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => exists_finite_eval_expansion (fiber_index_of_nat p j i) hl
    refine germ_span_eq_of_mutual_mem ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one exists_residue_matrix_witness ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at exists_residue_matrix_witness
      exact ⟨⟨(Submodule.add_mem_iff_left _ exists_residue_matrix_witness.2.1).1 exists_residue_matrix_witness.1.1,
        (Submodule.add_mem_iff_left _ exists_residue_matrix_witness.2.2).1 exists_residue_matrix_witness.1.2⟩, exists_residue_matrix_witness.2⟩
  rw [← dist_eq_zero, ← (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG sp (reduction_fiber_set.box h hG disjoint_span_image_1 m₃ m₄)))
      (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.box h hG disjoint_span_image_1 hΦ.eventually_one_le_weighted_norm_sq h_loc_20820))).1, (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction m₃) (reduction_fiber_set.mem_fiber_of_mem_restriction m₄)).2.1,
    (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (reduction_fiber_set.mem_fiber_of_mem_restriction h_loc_20820)).2.1, dist_eq_zero]
  change O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _ = O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _
  rw [g₁, g₂, hΦ.transfer_invariant_valuation_predicate, e₀, e₁, c₀, c₁, prime_model_pair_decomposition h hG]

theorem TwoPointTestFunction.exists_base_coordinates_of_galois_stable_line (hΦ : TwoPointTestFunction O u Φ) : bou_100 (relation_term_family p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, nonproportional_of_distinct_unit_residues⟩ := exists_translate_dist_sq (p := p) (j := j) I
  replace nonproportional_of_distinct_unit_residues := nonproportional_of_distinct_unit_residues i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := paired_coordinate_update (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := swap_coordinate_pairs_spec (p := p) (j := j) i
  have ultrascale_bound_1 := general_position_of_ne_1 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, prime_power_lift_condition_reindex γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.reindex_eq_self_of_depends_on hI nonproportional_of_distinct_unit_residues.symm ultrascale_bound_1.exists_polynomial_relation_of_finrank_lt)
  have local_orbit_comparison := orbit_comparison_eq (g := fiber_index_left p j i) (by omega) c₂ c₃ c₄
  have cov' := orbit_comparison_eq (g := fiber_index_right p j i * fiber_index_left p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [normalize_nsmul, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [normalize_nsmul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [normalize_nsmul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := even_form_action_compatible (fiber_index_left p j i) zero_ne_one
  have is' := even_form_action_compatible (fiber_index_right p j i * fiber_index_left p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [normalize_nsmul, normalize_nsmul, c₀, c₁, ← exists_fraction_of_adjoin_eq, ← exists_fraction_of_adjoin_eq, a₀, a₁, even_coordinate_form, even_coordinate_form, form_add_period, form_add_period] at is'
  have on : supported_on_variables (prime_index_block p j (2 * i + 2) (2 * i + 3)) (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ) :=
    eval_condition_iff_supported.1 ((FilteredNilpotentGenerators.relation_congr (is.symm.trans ultrascale_bound_1.is) local_orbit_comparison _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ = lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ :=
    orbit_preserving_action_fixed (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ exceptional_relation_invariance hI nonproportional_of_distinct_unit_residues (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box_add] at e
  rw [fixed, on γ I hI nonproportional_of_distinct_unit_residues, hΦ.flat h hG i] at e
  have off := hΦ.on.exists_common_exceptional_integer (W := W) (disjoint_of_pairwise_ne (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (dist_translate_and_assoc (hΦ.preserved_under_nonneg_shift.g _) (eval_condition_iff_supported.2 on) (uniform_polynomial_criterion_iff.2 (off.g hI nonproportional_of_distinct_unit_residues)) (uniform_polynomial_criterion_iff.2 off)).1,
    binary_sum_comm, ← e, binary_sum_comm, dist_self]

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
