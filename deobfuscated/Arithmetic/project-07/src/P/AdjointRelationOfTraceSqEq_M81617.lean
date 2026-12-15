module

public import P.ComparableOfExtremeOrEq_M54022
public import P.SiegelValueLeOfPolynomialMap_M17972

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
open MetricCone

theorem Mri_100.compatible_ring_filtrations.dist_sq_approx_le_pow {L : Type*} [CompleteValuedLattice L] {x x' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations x x') (A : ℝ≥0) :
    dist x' (x'.prime_weight_bound_of_uniform_estimate A) = dist x (x.prime_weight_bound_of_uniform_estimate A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [Mri_100.dist_truncate_sq, Mri_100.dist_truncate_sq, h.exists_computable_theta_level, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {x x' : ∀ i, Mri_100 (L i)}

theorem Mri_100.ultrafilter_family_condition.adj_100 (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (h : ∀ i, Mri_100.compatible_ring_filtrations (x i) (x' i)) : Mri_100.ultrafilter_family_condition 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist_sq_approx_le_pow A).trans_le hi

theorem Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_dist_zero (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    Mri_100.ultrafilter_family_condition 𝒰 x' := .limit_model_of_dist_div_tendsto_zero fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace CompleteValuedLattice.UltraproductQuotient
variable (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N)
theorem ultralimit_eq_of_dist_tendsto_zero (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.uniform_bound_of_projective_generators x = U.uniform_bound_of_projective_generators x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_dist_lift hx (hx.ultrafilter_condition_of_dist_zero h)) h)

theorem projective_generator_bound_comparison (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (h : ∀ i, Mri_100.compatible_ring_filtrations (x i) (x' i)) : Mri_100.compatible_ring_filtrations (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators x') := by
  rw [Mri_100.compatible_ring_filtrations, ← (U.ultralimit_pair_add hx (hx.adj_100 h)).2, U.filter_value_congr (y := fun _ => Mri_100.const 0) (.of_forall h),
    (U.filtration_map_preserves_constants 0).2, Mri_100.zero_eq_mk_zero]

theorem ultralimit_class_compatible (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (hx' : Mri_100.ultrafilter_family_condition 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, Mri_100.filtration_pair_compatible_1 (x i) (x' i) (S i)) : Mri_100.filtration_pair_compatible_1 (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators x') (U.cls S) := by
  rw [Mri_100.filtration_pair_compatible_1, ← (U.residual_independence_ultralimit S).2]
  exact tendsto_nhds_unique ((U.tendsto_bilinear_form_1 (U.residual_independence_ultralimit S).1 hx).add (U.tendsto_bilinear_form_1 (U.residual_independence_ultralimit S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CompleteValuedLattice.UltraproductQuotient
end Lattice

namespace Fin_101
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem filtration_pow_apply {M : Fin_101.{u} R} (x : M.F) (A : ℝ≥0) : (submodule_filtration ι x).prime_weight_bound_of_uniform_estimate A = submodule_filtration ι (x.prime_weight_bound_of_uniform_estimate A) := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [Mri_100.truncated_filtration_step, pow_step, apply_ite (int_102.Sub.pow ι), int_102.Sub.mul_pow_factorization, int_102.Sub.bot_pow_1]

theorem pow_iinf {M : Fin_101.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => int_102.Sub.span_insert_one_pow_mono (iInf_le U j)) ?_
  rw [int_102.Sub.weighted_pow_eq_aeval]
  refine Finset.le_inf fun i _ => ?_
  rw [comap_finite_infimum]
  exact iInf_mono fun j => by rw [int_102.Sub.weighted_pow_eq_aeval]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{u} R} {N : Fin_101.{u} R} {x : ∀ i, (P i).F}
theorem ultrafilter_family_submodule (hx : Mri_100.ultrafilter_family_condition 𝒰 x) : Mri_100.ultrafilter_family_condition 𝒰 fun i => submodule_filtration ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [filtration_pow_apply]
  refine (Mri_100.dist_transfer_le_sqrt_mul _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).prime_weight_bound_of_uniform_estimate A)]

theorem UltraproductQuotient.ultraproduct_filtration_eq (U : UltraproductQuotient 𝒰 P N) (hx : Mri_100.ultrafilter_family_condition 𝒰 x) :
    submodule_filtration ι (U.uniform_bound_of_projective_generators x) = (U.submodule_ultraproduct_quotient ι).uniform_bound_of_projective_generators fun i => submodule_filtration ι (x i) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [pow_step, CompleteValuedLattice.UltraproductQuotient.ultrafilter_step _ hx, CompleteValuedLattice.UltraproductQuotient.ultrafilter_step _ (ultrafilter_family_submodule hx)]
  simp only [pow_iinf, UltraproductQuotient.submodule_quotient_class_eq_ultraproduct, pow_step, U.ultraproduct_commutes_with_power]
end Pow

theorem MeasurePreservingSubmoduleMap.pairing_map_eq_1 {M N : Fin_101.{u} R} {d : MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (adj_100 : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit V) V')
    (the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit V) V' (d.adjoint_sub_eq_smul_imaginary_unit x)) (independent_sum_matrix_estimate : ∀ x, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ t • V) = d.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ t • d.adjoint_sub_eq_smul_imaginary_unit V := fun z => by
    rw [d.shadow_map_add_pair, d.action_smul]
    rw [d.action_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, independent_sum_matrix_estimate]
  rw [← (adj_100.smul t).dist_translate_scaled_sum (adj_100.weighted_matrix_condition_smul_1 (the_104 x) t) (adj_100.weighted_matrix_condition_smul_1 (the_104 y) t), ← box, ← box]
  simpa using d.action_map_lipschitz.dist_le_mul _ _

theorem tendsto_dist_translate_at_top {M : Fin_101.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [binary_sum_comm _ x, binary_sum_comm _ y]
  exact tendsto_atTop_ciInf (antitone_dist_parallel_rays V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : Fin_101.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.DescendingFiltration} (U : UltraproductQuotient 𝒰 (fun i => (C i).transfer_invariant_valuation_predicate) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (mab_100 : Tendsto (fun i => dist ((C i).filtration_map_preserves_condition V) ((C i).coordinate_observable (v i))) 𝒰 (𝓝 0))
include mab_100

theorem ultrafilter_coordinate_observable : Mri_100.ultrafilter_family_condition 𝒰 fun i => (C i).coordinate_observable (v i) :=
  (UltraproductQuotient.ultrafilter_family_apply (fun i => (C i).siegel_value_le_of_polynomial_map) V).ultrafilter_condition_of_dist_zero mab_100

theorem ultrafilter_condition_neg : Mri_100.ultrafilter_family_condition 𝒰 fun i => (C i).coordinate_observable fun j => -v i j :=
  (ultrafilter_coordinate_observable mab_100).adj_100 fun i => (C i).coordinate_observable_neg_compatible (v i)

theorem UltraproductQuotient.observable_uniform_bound_eq : (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V = U.uniform_bound_of_projective_generators fun i => (C i).coordinate_observable (v i) :=
  (U.induced_map_apply _ V).trans ((U.submodule_ultraproduct_quotient Unit).ultralimit_eq_of_dist_tendsto_zero (UltraproductQuotient.ultrafilter_family_apply _ V) mab_100)

theorem UltraproductQuotient.product_filtration_transfer (S : M.Sub ι) : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V))
    (submodule_filtration ι (U.uniform_bound_of_projective_generators fun i => (C i).coordinate_observable fun j => -v i j)) ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).transfer_invariant_valuation_predicate ι S) := by
  rw [U.observable_uniform_bound_eq mab_100, U.ultraproduct_filtration_eq (ultrafilter_coordinate_observable mab_100), U.ultraproduct_filtration_eq (ultrafilter_condition_neg mab_100)]
  exact (U.submodule_ultraproduct_quotient ι).ultralimit_class_compatible (ultrafilter_family_submodule (ultrafilter_coordinate_observable mab_100)) (ultrafilter_family_submodule (ultrafilter_condition_neg mab_100))
    fun i => (C i).opposite_coordinate_filtrations (v i) S

theorem UltraproductQuotient.product_opposite_coordinates (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    CompatibleMeasureSubspaces (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map) V (U.uniform_bound_of_projective_generators fun i => (C i).coordinate_observable fun j => -v i j) := by
  have small_range_measure_transfer := UltraproductQuotient.ultrafilter_family_apply (𝒰 := 𝒰) fun i => (C i).siegel_value_le_of_polynomial_map
  have adj_100 : Mri_100.compatible_ring_filtrations ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V) (U.uniform_bound_of_projective_generators fun i => (C i).coordinate_observable fun j => -v i j) := by
    rw [U.observable_uniform_bound_eq mab_100]
    exact (U.submodule_ultraproduct_quotient Unit).projective_generator_bound_comparison (ultrafilter_coordinate_observable mab_100) fun i => (C i).coordinate_observable_neg_compatible (v i)
  have the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V) (U.uniform_bound_of_projective_generators fun i => (C i).coordinate_observable fun j => -v i j)
      ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit x) := fun x a => by
    rw [U.observable_uniform_bound_eq mab_100]
    exact (U.submodule_ultraproduct_quotient Unit).ultralimit_class_compatible (ultrafilter_coordinate_observable mab_100) (ultrafilter_condition_neg mab_100)
      fun i => (C i).opposite_filtrations_unit (v i) (x.step a)
  have independent_sum_matrix_estimate : ∀ x, matrix_family_bilinear_form ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit x) ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form x V :=
    fun x => by
      rw [U.induced_map_apply, U.induced_map_apply]
      exact tendsto_nhds_unique ((U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 (small_range_measure_transfer x) (small_range_measure_transfer V))
        (tendsto_const_nhds.congr fun i => ((C i).filtration_map_preserves_pairing (hC i) x).symm)
  refine ⟨adj_100, the_104, independent_sum_matrix_estimate, fun x y => ?_⟩
  convert tendsto_dist_translate_at_top V x y using 2
  refine le_antisymm (le_ciInf (MeasurePreservingSubmoduleMap.pairing_map_eq_1 adj_100 the_104 independent_sum_matrix_estimate x y)) ?_
  rw [U.induced_map_apply, U.induced_map_apply]
  exact ge_of_tendsto' ((U.submodule_ultraproduct_quotient Unit).tendsto_dist_lift (small_range_measure_transfer x) (small_range_measure_transfer y)) fun i => (C i).translated_dist_le (hC i) x y
end Limit

theorem product_quotient_valuation_transfer (M : Fin_101.{u} R) (V : M.F) {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
    (hV : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g V = V) : ∃ (C : ℕ → M.DescendingFiltration) (𝒰 : Ultrafilter ℕ) (N : Fin_101.{u} R)
      (U : UltraproductQuotient 𝒰 (fun i => (C i).transfer_invariant_valuation_predicate) N) (V' : N.F) (b : AdmissibleSubobjectAction G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      CompatibleMeasureSubspaces (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map) V V' ∧ (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).is_equivariant_submodule_map a b ∧
      (∀ g, b.adjoint_sub_eq_smul_imaginary_unit g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Mri_100.filtration_pair_compatible_1 (submodule_filtration ι ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V)) (submodule_filtration ι V')
        ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).transfer_invariant_valuation_predicate ι S) := by
  choose C v hC lt using fun i : ℕ => exists_close_coordinate_observable V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have mab_100 : Tendsto (fun i => dist ((C i).filtration_map_preserves_condition V) ((C i).coordinate_observable (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := exists_complete_valued_lattice_ultraproduct_1 (hyperfilter ℕ) (fun i => (C i).transfer_invariant_valuation_predicate) M.paired_integrals_eq_diagonal fun i => (C i).siegel_value_le_of_polynomial_map.paired_integrals_eq_diagonal.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).app_top, (a.hom g).app_bot, congrArg (·.step t) (hV g)]
  choose b modular_action_equivariance lift using fun i => (C i).base_preserving_action_on_lattice a (fix i)
  obtain ⟨β, hβ⟩ := U.group_action_commutes_with_family_map b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.product_opposite_coordinates mab_100 hC, U.induced_action_equivariance _ modular_action_equivariance hβ, fun g => ?_,
    fun ι _ => U.product_filtration_transfer mab_100⟩
  rw [U.ultraproduct_action_eq_componentwise_map (fun i => (b i).action_measure_preserving g) (hβ g Unit) (ultrafilter_condition_neg mab_100)]
  exact congrArg U.uniform_bound_of_projective_generators (funext fun i => (C i).lift_action_compatible (fix i) (lift i) g _)
end Fin_101

end Ari_102
