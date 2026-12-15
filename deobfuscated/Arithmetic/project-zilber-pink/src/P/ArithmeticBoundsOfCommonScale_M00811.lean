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
  choose s hs using h
  refine ⟨{ app := fun ι _ =>
              { toFun := s ι, map_sup' := fun A B => hj ι ?_, map_inf' := fun A B => hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            map_polynomial_action := fun t A => hj _ ?_, matrix_identity_2 := fun t B => hj _ ?_ }, hs⟩
  iterate 4 simp only [hs, int_102.Hom.app_sup, int_102.Hom.app_inf, int_102.Hom.app_top, int_102.Hom.app_bot]
  · exact (hs _ _).trans (by rw [φ.map_polynomial_action, j.map_polynomial_action]; exact congrArg _ (hs _ A).symm)
  · exact (hs _ _).trans (by rw [φ.matrix_identity_2, j.matrix_identity_2]; exact congrArg _ (hs _ B).symm)

theorem generated_measure_action_exists (a : AdmissibleSubobjectAction G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : AdmissibleSubobjectAction G (M.gen 𝒰)) (j : AdmissibleActionHom a₀ a), j.hom = M.generated_measure_inclusion 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.generated_measure_inclusion 𝒰).app ι) :=
    fun ι _ => Fin_101.subspace_multiplier_bound _ (Fin_101.generated_subobject_ratio_multiplier M 𝒰)
  choose ψ e using fun g => exists_lift_of_mem_range_1 (M.generated_measure_inclusion 𝒰) inj ((a.hom g).comp (M.generated_measure_inclusion 𝒰))
    fun ι _ A => (Fin_101.mem_inclusion_range_iff M 𝒰).2
      (Fin_101.map_subspace_divisor_data (a.eta_100 g ι) (h g) ((Fin_101.mem_inclusion_range_iff M 𝒰).1 ⟨A, rfl⟩))
  simp only [int_102.Hom.hom_comp_app] at e
  refine ⟨{ hom := ψ, one := fun ι _ A => inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A => inj ι (by rw [e, a.mul, ← e g', ← e g])
            eta_100 := fun g ι _ S => by have := a.eta_100 g ι ((M.generated_measure_inclusion 𝒰).app ι S); rwa [← e] at this },
    ⟨M.generated_measure_inclusion 𝒰, fun ι _ S => Fin_101.generated_subobject_ratio_multiplier M 𝒰 S, fun g ι _ S => e g ι S⟩, rfl⟩

end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily

theorem EquivariantVectorCovectorFamily.exists_common_number_field (j : AdmissibleActionHom b a) (X : EquivariantVectorCovectorFamily a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.adjoint_sub_eq_smul_imaginary_unit)
    (hH : ∀ φ, etale_chart_condition p φ → X.H φ ∈ Set.range j.adjoint_sub_eq_smul_imaginary_unit) : ∃ Y : EquivariantVectorCovectorFamily b, Eqv (Y.coordinate_le_of_le j) X := by
  have inj : Function.Injective j.adjoint_sub_eq_smul_imaginary_unit := (induced_map_isometry j.hom (j.eta_100 Unit)).injective
  have box : ∀ x y, j.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = j.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ j.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum j.hom (j.eta_100 Unit)
  have h_loc_9755 : ∀ x y, matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) (j.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 j.hom (j.eta_100 Unit)
  have adj_100 : ∀ {x y}, Mri_100.compatible_ring_filtrations (j.adjoint_sub_eq_smul_imaginary_unit x) (j.adjoint_sub_eq_smul_imaginary_unit y) ↔ Mri_100.compatible_ring_filtrations x y := compatible_pair_map_iff j.hom (j.eta_100 Unit)
  have : Nonempty N.F := ⟨0⟩
  let F v := Function.invFun j.adjoint_sub_eq_smul_imaginary_unit (X.F v)
  let H φ := Function.invFun j.adjoint_sub_eq_smul_imaginary_unit (X.H φ)
  have fintype_matrix_fiber : ∀ v ≠ 0, j.adjoint_sub_eq_smul_imaginary_unit (F v) = X.F v := fun v wed_100 => Function.invFun_eq (hF v wed_100)
  have trace_projected_ad_mul_ad : ∀ φ, etale_chart_condition p φ → j.adjoint_sub_eq_smul_imaginary_unit (H φ) = X.H φ := fun φ hφ => Function.invFun_eq (hH φ hφ)
  have pair_eq_code_of_equality := fintype_matrix_fiber _ (exponent_ne_zero_1 0)
  have f1 := fintype_matrix_fiber _ (exponent_ne_zero_1 1)
  have h0 := trace_projected_ad_mul_ad _ (coordinate_functional_condition 0)
  have h1 := trace_projected_ad_mul_ad _ (coordinate_functional_condition 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
  have fin : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := ⟨fun h => by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn => by simp [show 0 ≠ n by omega, show 1 ≠ n by omega]⟩
  refine ⟨{ F := F, H := H, equivariant_on_nonzero := fun g d hd => inj ?_, dual_equivariant := fun g φ hφ => inj ?_
            map_smul_of_ne_zero := fun c d hc => congrArg (Function.invFun j.adjoint_sub_eq_smul_imaginary_unit) (X.map_smul_of_ne_zero c d hc)
            h_smul := fun c φ hc => congrArg (Function.invFun j.adjoint_sub_eq_smul_imaginary_unit) (X.h_smul c φ hc)
            mean := ?_, adj_100 := adj_100.1 (by rw [pair_eq_code_of_equality, h0]; exact X.adj_100)
            residue_eq := ?_, prime_measure_compatibility := ?_, residue_identity := ?_, add_independent_shear_invariant := inj ?_, index_injectivity := inj ?_ }, pair_eq_code_of_equality, h0⟩
  · rw [j.map_action_1, fintype_matrix_fiber d hd, X.equivariant_on_nonzero g d hd, fintype_matrix_fiber _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  · rw [j.map_action_1, trace_projected_ad_mul_ad φ hφ, X.dual_equivariant g φ hφ]
    exact (trace_projected_ad_mul_ad _ (hφ.chart_action_reindex g)).symm
  · have := X.mean
    rw [← pair_eq_code_of_equality] at this
    exact (cone_map_preserves_coordinate j.hom (j.eta_100 Unit) _).symm.trans this
  · rw [← h_loc_9755, pair_eq_code_of_equality, f1]; exact X.residue_eq
  · rw [← h_loc_9755, pair_eq_code_of_equality, h1]; exact X.prime_measure_compatibility
  · rw [← h_loc_9755, h0, h1]; exact X.residue_identity
  · rw [box, box, fintype_matrix_fiber _ ne, pair_eq_code_of_equality, f1]; exact X.add_independent_shear_invariant
  · rw [box, box, trace_projected_ad_mul_ad _ fin, h0, h1]; exact X.index_injectivity

variable {ι : Type}
def arithmetic_bounds_of_common_scale (𝒢 : ι → EquivariantVectorCovectorFamily a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, etale_chart_condition p φ ∧ S = ((𝒢 i).H φ).step t}

theorem action_preserves_arithmetic_bounds_1 (𝒢 : ι → EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) :
    ∀ U ∈ arithmetic_bounds_of_common_scale 𝒢, (a.hom g).app Unit U ∈ arithmetic_bounds_of_common_scale 𝒢 := by
  rintro _ ⟨i, t, ⟨v, wed_100, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 wed_100,
      congrArg (fun x : M.F => x.step t) ((𝒢 i).equivariant_on_nonzero g v wed_100)⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.chart_action_reindex g, congrArg (fun x : M.F => x.step t) ((𝒢 i).dual_equivariant g φ hφ)⟩⟩

theorem exists_compatible_action_inclusion (O : ProbabilityAction K (residue_linear_subgroup p)) (𝒢 : ι → EquivariantVectorCovectorFamily O.a) :
    ∃ (h_loc_21430 : ProbabilityAction K (residue_linear_subgroup p)) (j : AdmissibleActionHom h_loc_21430.a O.a) (h_loc_21800 : ι → EquivariantVectorCovectorFamily h_loc_21430.a),
      (∀ i, Eqv ((h_loc_21800 i).coordinate_le_of_le j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.SubspaceDivisorData (arithmetic_bounds_of_common_scale 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_loc_21430.M.SubspaceDivisorData {S | j.hom.app Unit S ∈ arithmetic_bounds_of_common_scale 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := generated_measure_action_exists O.a (arithmetic_bounds_of_common_scale 𝒢) (action_preserves_arithmetic_bounds_1 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.SubspaceDivisorData (arithmetic_bounds_of_common_scale 𝒢) Unit := by
    rw [hj]; exact Fin_101.range_generated_measure_inclusion
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ arithmetic_bounds_of_common_scale 𝒢) → x ∈ Set.range j.adjoint_sub_eq_smul_imaginary_unit := fun x hx =>
    Fin_101.exists_preimage_of_step_mem_range j.hom (j.eta_100 Unit) fun t => range ▸ Fin_101.generated_sublattice_mem_divisor_data_1 (.gen (hx t))
  choose h_loc_21800 h_arg_399 using fun i => EquivariantVectorCovectorFamily.exists_common_number_field j (𝒢 i)
    (fun v wed_100 => lift _ fun t => ⟨i, t, .inl ⟨v, wed_100, rfl⟩⟩)
    fun φ hφ => lift _ fun t => ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (arithmetic_bounds_of_common_scale 𝒢), a₀, (total_mass_eq_of_measure_map j.siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap).symm.trans O.one⟩, j, h_loc_21800, h_arg_399,
    fun S => range ▸ ⟨S, rfl⟩, fun κ _ => ?_⟩
  rw [hj]
  exact Fin_101.generated_divisor_data_eq_univ

theorem eventually_generated_sublattice {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : int_102.GeneratedSublattice 𝒰 κ B) :
    ∀ᶠ n in l, int_102.GeneratedSublattice (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun n hn => .gen hn
  | bot => exact Eventually.of_forall fun n => .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn => hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn => hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn => hn.map t
  | comap t _ a => exact a.mono fun n hn => hn.comap t

variable {𝒢 : ι → EquivariantVectorCovectorFamily a} {Y : EquivariantVectorCovectorFamily a} (h : ∀ i, theta_transformation_law (𝒢 i) Y)
include h

theorem eventually_filtration_pair_compatible : ∀ U ∈ arithmetic_bounds_of_common_scale 𝒢, ∀ᶠ n in atTop, Mri_100.filtration_pair_compatible_1 (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, wed_100, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
    refine (h i).weighted_condition_of_kernel_or_span (coordinate_functional_condition n) (by simp) wed_100 (.inl ?_) t
    by_contra hm
    exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  · filter_upwards [hφ.2] with n hn
    exact (h i).weighted_matrix_of_theta_law (coordinate_functional_condition n) (by simp) hφ (.inl hn) t

theorem filtration_pair_compatible_zero {S : M.Sub Unit} (hS : S ∈ M.SubspaceDivisorData (arithmetic_bounds_of_common_scale 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    Mri_100.filtration_pair_compatible_1 (Y.f 0) (Y.h 0) S := by
  refine (is_closed_homogeneous_elimination_locus (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (eventually_generated_sublattice (𝒱 := fun n => {U | Mri_100.filtration_pair_compatible_1 (Y.f n) (Y.h n) U})
    (eventually_filtration_pair_compatible h) hB).exists
  have finite_intersection_property := Fin_101.filtration_pair_of_subspace_divisor (Y.compatible_pair_of_eval_ne_zero (coordinate_functional_condition n) (by simp)) (Y.eventual_residue_invariants (exponent_ne_zero_1 n))
    (fun U hU => hU) (Fin_101.generated_sublattice_mem_divisor_data_1 hn)
  set g := residue_elementary_transform p 0 n
  have f : a.adjoint_sub_eq_smul_imaginary_unit g (Y.f n) = Y.f 0 := by rw [Y.equivariant_on_nonzero g _ (exponent_ne_zero_1 n)]; simp [g, residue_elementary_transform]
  have f' : a.adjoint_sub_eq_smul_imaginary_unit g (Y.h n) = Y.h 0 := by
    rw [Y.dual_equivariant g _ (coordinate_functional_condition n)]; exact congrArg Y.H (by simp [g, residue_elementary_transform])
  have d := Fin_101.eventually_bounded_ratio (a.hom g) (a.eta_100 g Unit) S B
  rw [fix g] at d
  refine ⟨Mri_100.algebraic_independent_of_adjoin_eq_top ((a.hom g).app Unit B), ?_, ?_⟩
  · show matrix_family_bilinear_form _ (Y.f 0) + matrix_family_bilinear_form _ (Y.h 0) = 0
    rw [← f, ← f', ← residual_independence_map (a.hom g) (a.eta_100 g Unit), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1]
    exact finite_intersection_property
  · rw [← d, ← Mri_100.dist_sq_eq_controlled_product] at hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

end Ari_102.PrimeLocalAnalysis
