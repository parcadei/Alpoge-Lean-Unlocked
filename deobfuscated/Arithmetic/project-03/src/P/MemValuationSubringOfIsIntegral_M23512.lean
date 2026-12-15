module

public import P.RelToRealEqSub_M97063
public import P.DifferentiableAtJacobianDet_M89238
import P.LieRepresentationOfAdjointGeneration_M35296
import P.MatrixSubspaceMono_M53546

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102.MatrixIntegral
open Closed_1 int_102.Sub

variable {T : Closed_1} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem mem_valuation_subring_of_is_integral_2 : T.o ∈ T.C Unit := int_102.Sub.pow_unit_1 T.o ▸ origin_mem_unit_cone_1

omit [Fintype ρ] in
theorem row_condition_of_integer_matrix_condition [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : integer_matrix_condition_4 v) : matrix_row_condition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem gradient_estimate_of_mem_span (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (U.homogeneous_gradient_estimate v) = (T.exists_uniform_valuation_bound_of_is_algebraic t U).homogeneous_gradient_estimate v := map_end_pow_apply t _ hU

theorem lattice_span_value_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.exists_nsmul_mem_lattice_span S ≤ T.exists_nsmul_mem_lattice_span S' :=
  saturation_le_prime hS (principal_part_basis_limit hS' ho).1 (le.trans (principal_part_basis_limit hS' ho).2.1)

theorem lattice_span_eq_of_principal_basis (h : T.PrincipalPartBasis S) : T.exists_nsmul_mem_lattice_span S = S := le_antisymm (saturation_le_prime h.1 h le_rfl) (principal_part_basis_limit h.1 h.2.1).2.1

theorem quotient_le_lattice_minor (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.exists_monic_annihilator_of_commute S φ / φ ≤ T.exi_111 (T.exists_nsmul_mem_lattice_span S) := by
  obtain ⟨pure, le, -⟩ := principal_part_basis_limit hS ho
  rw [div_le_iff₀' hφ, ← (nonneg_separator_eq_mul pure.1 pure.2.1).1 pure φ hφ.le]
  exact valuation_descent.scale_transform_mono pure.2.1 le hφ.le

theorem rank_le_card_of_minor (ho : S ≤ T.o.pow ρ) : T.exi_111 S ≤ Fintype.card ρ :=
  (valuation_descent.scale_transform_mono le_rfl ho zero_le_one).trans_eq principal_part_basis_pow.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.PrincipalPartBasis (U i))
include hU

theorem specialized_block_le_power : is_unit_of_specialized_block_matrix v U ≤ T.o.pow ρ := MeasuredSubspaces.block_submodule_le_pow v fun i => (hU i).2.1.trans (int_102.Sub.pow_unit_1 _).le

theorem sum_weight_le_sum : T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v U)) ≤ ∑ i, T.exi_111 (U i) := by
  have h := MeasuredSubspaces.minor_difference_le_sum v hU (fun _ => bot_basis_and_rank.1) fun _ => bot_le
  have e : is_unit_of_specialized_block_matrix v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((MeasuredSubspaces.block_submodule_le_pow v fun _ => le_rfl).trans int_102.Sub.bot_pow_1.le)
  simpa only [e, lattice_span_eq_of_principal_basis bot_basis_and_rank.1, bot_basis_and_rank.2, sub_zero] using h

theorem sum_selected_le_div [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.exi_111 (U (c j)) ≤ T.exists_monic_annihilator_of_commute (is_unit_of_specialized_block_matrix v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.exi_111 (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using rank_le_card_of_minor (hU i).2.1))
  have exists_group_factorization : T.rel (T.o.pow ρ) (T.exists_group_factorization φ (is_unit_of_specialized_block_matrix v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.exi_111 (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← identity_block_eq_power]
    refine (MeasuredSubspaces.submodule_gradient_estimate T.toRelativeSubmoduleMeasure 1 _ (V := fun j => T.exists_group_factorization φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [Closed_1.exists_group_factorization, transform_pow φ mem_valuation_subring_of_is_integral_2, int_102.Sub.pow_unit_1]
      refine (int_102.Sub.subspace_correspondence_map_sup _ _ _).trans_le (sup_le_sup ?_ (MeasuredSubspaces.gradient_le_pow _ _))
      simpa only [hc, Matrix.one_apply, homogeneous_gradient_estimate] using MeasuredSubspaces.gradient_estimate_le_matrix_bound v U (c j)
    · have h := principal_part_basis_pow.1.principal_basis_estimate (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, principal_part_basis_pow.2, int_102.Sub.pow_unit_1, Fintype.card_unit, Nat.cast_one] at h
  have split := valuation_descent.relative_add_of_le (specialized_block_le_power (v := v) hU) φ
  rw [valuation_descent.relative_measure_pow hφ.le, ← valuation_descent.relation_eq_lintegral (specialized_block_le_power hU) hφ.le] at split
  have real := split.le.trans (add_le_add exists_group_factorization le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (valuation_descent.filtration_comparison_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (valuation_descent.filtration_comparison_nonneg _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem homogenization_le_of_bounds {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.subobject_family_condition (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.exists_uniform_valuation_bound_of_is_algebraic (-b) ((A b).homogeneous_gradient_estimate w) ≤ S) : U.homogeneous_gradient_estimate w ≤ S := by
  refine map_le_iff_le_comap_2.2 ((h.2.2 _ (T.subspace_correspondence_inf_matrix _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (map_le_iff_le_comap_2.1 ((gradient_estimate_of_mem_span (-b) w (hA b)).ge.trans (le b)))

end Ari_102.MatrixIntegral
