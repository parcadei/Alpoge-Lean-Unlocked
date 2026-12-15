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

section subfield_valuation_condition_1
variable {d : Fin_101.MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (h : Fin_101.CompatibleMeasureSubspaces d V V')
include h

theorem filtration_measure_eq_pair_measure (x : M.F) : (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V').exists_computable_theta_level = pair_measure_1 x V := by
  have pair : Mri_100.theta_add_two_smul (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit V) = Mri_100.theta_add_two_smul x V := Mri_100.transfer_map_add _ _ _ (h.independent_sum_matrix_estimate x).le
  have back : d.adjoint_sub_eq_smul_imaginary_unit V ⊞₂ (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') = d.adjoint_sub_eq_smul_imaginary_unit x := by
    rw [binary_sum_comm]; exact h.adj_100.symm.double_translate_eq_self (h.the_104 x).symm
  have sum := Mri_100.sum_distribution_eq_map_add (d.adjoint_sub_eq_smul_imaginary_unit V) (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V')
  rw [back] at sum
  rw [pair_measure_1, ← pair, Mri_100.joint_measure_swap, sum, ← Mri_100.coupling_snd_marginal (d.adjoint_sub_eq_smul_imaginary_unit V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem dist_low_eq_of_constant_dist (x y : M.F) : dist (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') (d.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ V') = weighted_pairing V x y := by
  rw [h.adj_100.symm.dist_translate_scaled_sum (h.the_104 x).symm (h.the_104 y).symm, weighted_dist_eq_dist_map h]

theorem low_add_of_eventual_decomposition (u : M.F) : d.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ V) ⊞₂ V' = d.adjoint_sub_eq_smul_imaginary_unit u := by
  rw [d.shadow_map_add_pair (h.independent_sum_matrix_estimate u), h.adj_100.double_translate_eq_self (h.the_104 u)]

theorem distance_squared_le_tail_integral (x : M.F) (A : ℝ) :
    dist (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') ((d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V').prime_weight_bound_of_uniform_estimate A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂pair_measure_1 x V := by
  rw [Mri_100.dist_truncate_sq, filtration_measure_eq_pair_measure h]
  refine integral_mono (integrable_sq_positive_tail (identity_mem_lp_pair_measure x V) _) (integrable_sq_positive_tail (identity_mem_lp_pair_measure x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end subfield_valuation_condition_1

theorem ultraproduct_subobject_action {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{0} K} (U : Fin_101.UltraproductQuotient 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, Fin_101.AdmissibleSubobjectAction (H i) (P i)) : ∃ (B : Fin_101.AdmissibleSubobjectAction Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.base_preserving_action_on_lattice b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left S
    rw [hB, hB]
    exact U.cls_eq_of_eventually_eq (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.eta_100 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
