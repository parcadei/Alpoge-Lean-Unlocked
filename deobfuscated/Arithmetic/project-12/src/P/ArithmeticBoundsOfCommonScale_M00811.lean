module

public import P.ExistsComplementOfEquivariant_M51024
public import P.MapPreservesBilinearForm_M69934
public import P.UniformTestBounds_M18542

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : Fin_101.{0} K}

theorem exists_lift_of_mem_range_1 (j : N.toint_102.Hom M.toint_102) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toint_102.Hom M.toint_102) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toint_102.Hom N.toint_102, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.app_sup, hf, hf, hf, φ.app_sup]
  · exact (hf ι _).trans (by rw [j.app_inf, φ.app_inf]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.app_top, φ.app_top])
  · exact (hf ι _).trans (by rw [j.app_bot, φ.app_bot])
  · exact (hf _ _).trans (by rw [j.map_polynomial_action, φ.map_polynomial_action]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.matrix_identity_2, φ.matrix_identity_2]; exact congrArg _ (hf _ A).symm)

theorem generated_measure_action_exists (a : AdmissibleSubobjectAction G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : AdmissibleSubobjectAction G (M.gen 𝒰)) (j : AdmissibleActionHom a₀ a), j.hom = M.generated_measure_inclusion 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.generated_measure_inclusion 𝒰).app ι) :=
    fun ι _ => Fin_101.subspace_multiplier_bound _ (M.generated_subobject_ratio_multiplier 𝒰)
  choose ψ hψ using fun g => exists_lift_of_mem_range_1 (M.generated_measure_inclusion 𝒰) inj ((a.hom g).comp (M.generated_measure_inclusion 𝒰)) fun ι _ A =>
    (M.mem_inclusion_range_iff 𝒰).2 (Fin_101.map_subspace_divisor_data (a.eta_100 g ι) (h g) ((M.mem_inclusion_range_iff 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.generated_measure_inclusion 𝒰, fun ι _ => M.generated_subobject_ratio_multiplier 𝒰, hψ⟩, rfl⟩
  · rw [hψ, int_102.Hom.hom_comp_app, a.one]
  · rw [hψ, hψ, int_102.Hom.hom_comp_app, int_102.Hom.hom_comp_app, hψ, int_102.Hom.hom_comp_app, a.mul]
  · rw [← M.generated_subobject_ratio_multiplier 𝒰, hψ, int_102.Hom.hom_comp_app, a.eta_100, M.generated_subobject_ratio_multiplier]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily

theorem EquivariantVectorCovectorFamily.exists_common_number_field (j : AdmissibleActionHom b a) (X : EquivariantVectorCovectorFamily a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.adjoint_sub_eq_smul_imaginary_unit)
    (hH : ∀ φ, etale_chart_condition p φ → X.H φ ∈ Set.range j.adjoint_sub_eq_smul_imaginary_unit) : ∃ Y : EquivariantVectorCovectorFamily b, Eqv (Y.coordinate_le_of_le j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.adjoint_sub_eq_smul_imaginary_unit := (induced_map_isometry _ _).injective
  have upper_half_plane_twist : ∀ {v}, v ≠ 0 → j.adjoint_sub_eq_smul_imaginary_unit (Function.invFun j.adjoint_sub_eq_smul_imaginary_unit (X.F v)) = X.F v :=
    fun wed_100 => Function.invFun_eq (hF _ wed_100)
  have scaled_pairing_coeff_square_bound : ∀ {φ}, etale_chart_condition p φ → j.adjoint_sub_eq_smul_imaginary_unit (Function.invFun j.adjoint_sub_eq_smul_imaginary_unit (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = j.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ j.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum _ _
  have h_loc_9755 : ∀ x y, matrix_family_bilinear_form x y = matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) (j.adjoint_sub_eq_smul_imaginary_unit y) := fun x y => (map_preserves_bilinear_form_1 _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
  have h_loc_14620 : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := by
    rw [← basis_eq_coordinate_functional, ← basis_eq_coordinate_functional, ← chart_of_coordinates_add]
    exact etale_chart_of_ne_zero e₀₁
  refine ⟨{ F v := Function.invFun j.adjoint_sub_eq_smul_imaginary_unit (X.F v)
            H φ := Function.invFun j.adjoint_sub_eq_smul_imaginary_unit (X.H φ)
            equivariant_on_nonzero g d hd := inj ?_
            dual_equivariant g φ hφ := inj ?_
            map_smul_of_ne_zero c d hc := by rw [X.map_smul_of_ne_zero c d hc]
            h_smul c φ hc := by rw [X.h_smul c φ hc]
            mean := ?_
            adj_100 := (compatible_pair_map_iff j.hom (j.eta_100 Unit)).1 ?_
            residue_eq := ?_
            prime_measure_compatibility := ?_
            residue_identity := ?_
            add_independent_shear_invariant := inj ?_
            index_injectivity := inj ?_ }, upper_half_plane_twist (exponent_ne_zero_1 0), scaled_pairing_coeff_square_bound (coordinate_functional_condition 0)⟩
  · rw [j.map_action_1, upper_half_plane_twist hd, upper_half_plane_twist (g.1.map_ne_zero_iff.2 hd), X.equivariant_on_nonzero g d hd]
  · rw [j.map_action_1, scaled_pairing_coeff_square_bound hφ, scaled_pairing_coeff_square_bound (hφ.chart_action_reindex g), X.dual_equivariant g φ hφ]
  · exact (cone_map_preserves_coordinate j.hom (j.eta_100 Unit) _).symm.trans ((congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (upper_half_plane_twist (exponent_ne_zero_1 0))).trans X.mean)
  · exact (congrArg₂ Mri_100.compatible_ring_filtrations (upper_half_plane_twist (exponent_ne_zero_1 0)) (scaled_pairing_coeff_square_bound (coordinate_functional_condition 0))).mpr X.adj_100
  · rw [h_loc_9755, upper_half_plane_twist (exponent_ne_zero_1 0), upper_half_plane_twist (exponent_ne_zero_1 1), X.residue_eq]
  · rw [h_loc_9755, upper_half_plane_twist (exponent_ne_zero_1 0), scaled_pairing_coeff_square_bound (coordinate_functional_condition 1), X.prime_measure_compatibility]
  · rw [h_loc_9755, scaled_pairing_coeff_square_bound (coordinate_functional_condition 0), scaled_pairing_coeff_square_bound (coordinate_functional_condition 1), X.residue_identity]
  · rw [box, box, upper_half_plane_twist e₀₁, upper_half_plane_twist (exponent_ne_zero_1 0), upper_half_plane_twist (exponent_ne_zero_1 1), X.add_independent_shear_invariant]
  · rw [box, box, scaled_pairing_coeff_square_bound h_loc_14620, scaled_pairing_coeff_square_bound (coordinate_functional_condition 0), scaled_pairing_coeff_square_bound (coordinate_functional_condition 1), X.index_injectivity]

variable {ι : Type}
def arithmetic_bounds_of_common_scale (𝒢 : ι → EquivariantVectorCovectorFamily a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, etale_chart_condition p φ ∧ S = ((𝒢 i).H φ).step t}

theorem action_preserves_arithmetic_bounds_1 (𝒢 : ι → EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) : ∀ U ∈ arithmetic_bounds_of_common_scale 𝒢, (a.hom g).app Unit U ∈ arithmetic_bounds_of_common_scale 𝒢 := by
  rintro _ ⟨i, t, ⟨v, wed_100, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 wed_100, by rw [← (𝒢 i).equivariant_on_nonzero g v wed_100]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.chart_action_reindex g, by rw [← (𝒢 i).dual_equivariant g φ hφ]; rfl⟩⟩

theorem exists_compatible_action_inclusion (O : ProbabilityAction K (residue_linear_subgroup p)) (𝒢 : ι → EquivariantVectorCovectorFamily O.a) :
    ∃ (h_loc_21430 : ProbabilityAction K (residue_linear_subgroup p)) (j : AdmissibleActionHom h_loc_21430.a O.a) (h_loc_21800 : ι → EquivariantVectorCovectorFamily h_loc_21430.a), (∀ i, Eqv ((h_loc_21800 i).coordinate_le_of_le j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.SubspaceDivisorData (arithmetic_bounds_of_common_scale 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_loc_21430.M.SubspaceDivisorData {S | j.hom.app Unit S ∈ arithmetic_bounds_of_common_scale 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := generated_measure_action_exists O.a (arithmetic_bounds_of_common_scale 𝒢) (action_preserves_arithmetic_bounds_1 𝒢)
  have mem : ∀ U ∈ arithmetic_bounds_of_common_scale 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (Fin_101.mem_inclusion_range_iff _ _).2 (Fin_101.generated_sublattice_mem_divisor_data_1 (.gen hU))
  choose h_loc_21800 h_arg_399 using fun i => (𝒢 i).exists_common_number_field j
    (fun v wed_100 => Fin_101.exists_preimage_of_step_mem_range _ _ fun t => mem _ ⟨i, t, .inl ⟨v, wed_100, rfl⟩⟩)
    fun φ hφ => Fin_101.exists_preimage_of_step_mem_range _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, h_loc_21800, h_arg_399, fun S => ?_, fun κ _ => Fin_101.generated_subspace_eq_univ fun U hU => ?_⟩
  · rw [hj]
    exact (Fin_101.mem_inclusion_range_iff _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem eventually_generated_sublattice {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : int_102.GeneratedSublattice 𝒰 κ B) :
    ∀ᶠ n in l, int_102.GeneratedSublattice (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → EquivariantVectorCovectorFamily a} {Y : EquivariantVectorCovectorFamily a} (h : ∀ i, theta_transformation_law (𝒢 i) Y)
include h

theorem eventually_filtration_pair_compatible : ∀ U ∈ arithmetic_bounds_of_common_scale 𝒢, ∀ᶠ n in atTop, Mri_100.filtration_pair_compatible_1 (Y.f n) (Y.h n) U := by
  have one : ∀ n, indexed_coordinate_functional p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, wed_100, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have nonproportional_of_distinct_unit_residues : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact nonproportional_of_distinct_unit_residues.mono fun n hn => (h i).weighted_condition_of_kernel_or_span (coordinate_functional_condition n) (one n) wed_100 (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).weighted_matrix_of_theta_law (coordinate_functional_condition n) (one n) hφ (.inl hn) t

theorem filtration_pair_compatible_zero {S : M.Sub Unit} (hS : S ∈ M.SubspaceDivisorData (arithmetic_bounds_of_common_scale 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    Mri_100.filtration_pair_compatible_1 (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g (Mri_100.algebraic_independent_of_adjoin_eq_top S) = Mri_100.algebraic_independent_of_adjoin_eq_top S := fun g => (residual_independence_map _ _ S).trans (by rw [fix])
  refine (is_closed_homogeneous_elimination_locus _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (eventually_generated_sublattice (𝒱 := fun n => {U | Mri_100.filtration_pair_compatible_1 (Y.f n) (Y.h n) U}) (eventually_filtration_pair_compatible h) hB).exists
  have local_derivation_defect_le : Mri_100.filtration_pair_compatible_1 (Y.f n) (Y.h n) B := Fin_101.filtration_pair_of_subspace_divisor (Y.compatible_pair_of_eval_ne_zero (coordinate_functional_condition n) (by simp))
    (Y.eventual_residue_invariants (exponent_ne_zero_1 n)) (fun _ hU => hU) (Fin_101.generated_sublattice_mem_divisor_data_1 hn)
  refine ⟨a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n)⁻¹ (Mri_100.algebraic_independent_of_adjoin_eq_top B), ?_, ?_⟩
  · have back : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n)⁻¹ (Mri_100.algebraic_independent_of_adjoin_eq_top B)) = Mri_100.algebraic_independent_of_adjoin_eq_top B := by
      rw [← AdmissibleSubobjectAction.action_mul_apply_1, mul_inv_cancel, AdmissibleSubobjectAction.unit_action_apply]
    rwa [Set.mem_ofPred_eq, HomogeneousEliminationData, ← a.map_preserves_bilinear_form (residue_elementary_transform p 0 n), ← a.map_preserves_bilinear_form (residue_elementary_transform p 0 n) _ (Y.h 0), back, Y.elementary_transform_swap,
      Y.elementary_transform_swap_1]
  · rw [← Mri_100.dist_sq_eq_controlled_product] at hd
    rw [← fix' (residue_elementary_transform p 0 n)⁻¹]
    exact ((induced_map_isometry _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end Ari_102.PrimeLocalAnalysis
