module

public import P.PairingAddSelf_M15144
public import P.GermRigidityOfLocalConstancy_M57263

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily

open MetricCone Had_100

variable {K : Type} [Field K] {M N : Fin_101.{0} K}

private theorem theta_level_eq_map_sub {L : Type} [CompleteValuedLattice L] (z : Mri_100 L) :
    z.exists_computable_theta_level = (Mri_100.theta_add_two_smul z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (Mri_100.sum_distribution_eq_map_add z 0)
  rw [box_zero_eq_top, Mri_100.joint_measure_self_eq_diagonal, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section subfield_valuation_condition_1

variable {d : Fin_101.MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (h : Fin_101.CompatibleMeasureSubspaces d V V')
include h

theorem filtration_measure_eq_pair_measure (x : M.F) : (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V').exists_computable_theta_level = pair_measure_1 x V := by
  have e := pair_measure_translate V' (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit V)
    (h.adj_100.symm.pairing_add_of_complementary (h.the_104 x).symm (h.the_104 V).symm)
  rw [h.adj_100] at e
  rw [theta_level_eq_map_sub, ← pair_measure_1, e, pair_measure_1, pair_measure_1]
  exact congrArg _ (Mri_100.transfer_map_add _ _ _ (h.independent_sum_matrix_estimate x).le)

theorem dist_low_eq_of_constant_dist (x y : M.F) : dist (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') (d.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ V') = weighted_pairing V x y := by
  rw [h.adj_100.symm.dist_translate_scaled_sum (h.the_104 x).symm (h.the_104 y).symm, h.dist_eq_inf_common_translates]
  rfl

theorem low_add_of_eventual_decomposition (u : M.F) : d.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ V) ⊞₂ V' = d.adjoint_sub_eq_smul_imaginary_unit u := by
  rw [d.shadow_map_add_pair (h.independent_sum_matrix_estimate u), h.adj_100.double_translate_eq_self (h.the_104 u)]

theorem distance_squared_le_tail_integral (x : M.F) (A : ℝ) : dist (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') ((d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V').prime_weight_bound_of_uniform_estimate A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂pair_measure_1 x V := by
  rw [Mri_100.dist_truncate_sq, filtration_measure_eq_pair_measure h]
  exact integral_mono (integrable_sq_positive_tail (identity_mem_lp_pair_measure _ _) _)
    (integrable_sq_positive_tail (identity_mem_lp_pair_measure _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end subfield_valuation_condition_1

theorem ultraproduct_subobject_action {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{0} K}
    (U : Fin_101.UltraproductQuotient 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, Fin_101.AdmissibleSubobjectAction (H i) (P i)) :
    ∃ (B : Fin_101.AdmissibleSubobjectAction Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) =
        U.exists_multiple_of_eigenvalue_mem fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.base_preserving_action_on_lattice b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => int_102.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
    rw [hc, hc]
    refine U.cls_eq_of_eventually_eq ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.eta_100 (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
