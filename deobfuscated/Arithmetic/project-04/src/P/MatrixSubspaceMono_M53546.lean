module

public import P.Core_M91773
public import P.DifferentiableAtJacobianDet_M89238
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102.MeasuredSubspaces
open int_102 int_102.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem gradient_estimate_le_matrix_bound (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).homogeneous_gradient_estimate (fun j => v j i) ≤ is_unit_of_specialized_block_matrix v U :=
  Finset.le_sup (f := fun i => (U i).homogeneous_gradient_estimate fun j => v j i) (Finset.mem_univ i)

theorem matrix_subspace_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : is_unit_of_specialized_block_matrix v U ≤ is_unit_of_specialized_block_matrix v V :=
  Finset.sup_mono_fun fun i _ => gradient_estimate_mono _ (h i)

theorem gradient_le_pow (v : ρ → R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate v ≤ U.pow ρ :=
  (Sub.map_monomial_1 _ (pow_unit_1 U).ge).trans (map_pow_le_pow_1 _ U)

theorem block_submodule_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    is_unit_of_specialized_block_matrix v U ≤ V.pow ρ := Finset.sup_le fun i _ => (gradient_estimate_mono _ (h i)).trans (gradient_le_pow _ V)

theorem block_from_cols_one [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : is_unit_of_specialized_block_matrix (Matrix.fromCols v 1) U = is_unit_of_specialized_block_matrix v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (gradient_estimate_le_matrix_bound v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (gradient_le_pow _ _).trans le_sup_right
  · exact gradient_estimate_le_matrix_bound (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => gradient_estimate_le_matrix_bound (Matrix.fromCols v 1) U (.inr j)
      (mem_scalar_family_iff.2 ⟨x j, h j ▸ aeval_mem_submodule_pow.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem submodule_gradient_estimate {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toint_102.Sub Unit) {V : κ → M.toint_102.Sub Unit} {B : M.toint_102.Sub ρ}
    (h : ∀ i, (V i).homogeneous_gradient_estimate (fun j => v j i) ≤ B) : M.rel (is_unit_of_specialized_block_matrix v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold is_unit_of_specialized_block_matrix
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.ree_100 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.relative_measure_submodular _ _ B)).trans
      (add_le_add ((M.rel_antitone_right_1 _ (h i)).trans (M.rel_map_le _ _ _)) ih)

theorem multiplier_of_pointwise_le {R : Type} [CommRing R] {M : Fin_101.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v U) - Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v V) ≤ ∑ i, (Fin_101.eta_100 (U i) - Fin_101.eta_100 (V i)) := by
  simp only [← Fin_101.relative_rank_eq_sub (h _), ← Fin_101.relative_rank_eq_sub (matrix_subspace_mono v h)]
  rw [← ENNReal.toReal_sum fun i _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _)
    (submodule_gradient_estimate M.toRelativeSubmoduleMeasure v U (gradient_estimate_le_matrix_bound v V))

section Closed
variable {T : Closed_1} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem relative_measure_ne_top (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed_1.transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ρ))).2 (T.rel_monotone_left ho _)

theorem scale_transform_mono (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.exists_monic_annihilator_of_commute S φ ≤ T.exists_monic_annihilator_of_commute S' φ :=
  ENNReal.toReal_mono (relative_measure_ne_top ho φ) (T.rel_monotone_left le _)

theorem lattice_rank_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.exi_111 (T.exists_nsmul_mem_lattice_span S) ≤ T.exi_111 (T.exists_nsmul_mem_lattice_span S') := by
  refine le_of_tendsto_of_tendsto (Closed_1.principal_part_basis_limit hS (le.trans ho)).2.2 (Closed_1.principal_part_basis_limit hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (scale_transform_mono ho le φ) hφ

theorem rank_lattice_power_eq_card : T.exi_111 (T.exists_nsmul_mem_lattice_span (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed_1.saturation_le_prime Closed_1.origin_mem_unit_cone_1 Closed_1.principal_part_basis_pow.1 le_rfl) (Closed_1.principal_part_basis_limit Closed_1.origin_mem_unit_cone_1 le_rfl).2.1,
    Closed_1.principal_part_basis_pow.2]

theorem monotone_on_annihilator_ratio (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.exists_monic_annihilator_of_commute S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.exists_monic_annihilator_of_commute S 0 = 0 := by
    rw [Closed_1.exists_monic_annihilator_of_commute, Closed_1.zero_stage_eq_self Closed_1.origin_mem_unit_cone_1, T.ree_100 ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (Closed_1.convex_on_rank_profile hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem minor_difference_le_sum (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.PrincipalPartBasis (U i)) (hV : ∀ i, T.PrincipalPartBasis (V i))
    (h : ∀ i, V i ≤ U i) :
    T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v U)) - T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v V)) ≤ ∑ i, (T.exi_111 (U i) - T.exi_111 (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.PrincipalPartBasis (U i)) → is_unit_of_specialized_block_matrix v U ≤ T.o.pow ρ :=
    fun hU => block_submodule_le_pow v fun i => (hU i).2.1.trans (pow_unit_1 _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.PrincipalPartBasis (U i)) →
      Tendsto (fun φ => T.exists_monic_annihilator_of_commute (is_unit_of_specialized_block_matrix v U) φ / φ) atTop (𝓝 (T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v U)))) :=
    fun hU => (Closed_1.principal_part_basis_limit (Closed_1.block_subobject_mem v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.exi_111 (U i) - T.exi_111 (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (relative_measure_ne_top (hU i).2.1 1) (T.rel_monotone_left (h i) _)))
  have exists_group_factorization : T.rel (is_unit_of_specialized_block_matrix v U) (T.exists_group_factorization φ (is_unit_of_specialized_block_matrix v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.exi_111 (U i) - T.exi_111 (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (submodule_gradient_estimate T.toRelativeSubmoduleMeasure v U (V := fun i => T.exists_group_factorization φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := pow_unit_1 T.o ▸ Closed_1.origin_mem_unit_cone_1
      simp only [Closed_1.exists_group_factorization, Closed_1.transform_pow φ hC, pow_unit_1]
      exact (int_102.Sub.subspace_correspondence_map_sup _ _ _).trans_le (sup_le_sup (gradient_estimate_le_matrix_bound v V i) (gradient_le_pow _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).principal_basis_estimate (hV i) hφ.le
  have exi_200 := T.rel_triangle_1 (is_unit_of_specialized_block_matrix v U) (T.exists_group_factorization φ (is_unit_of_specialized_block_matrix v V)) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ))
  rw [Closed_1.exists_group_factorization, T.rel_sup_right_1] at exi_200
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, relative_measure_ne_top (o hV) φ⟩)
    (exi_200.trans (add_le_add exists_group_factorization le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (relative_measure_ne_top (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end Ari_102.MeasuredSubspaces
