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

theorem mem_valuation_subring_of_is_integral_2 : T.o ∈ T.C Unit := Closed_1.pow_unit_1 T.o ▸ Closed_1.origin_mem_unit_cone_1

omit [Fintype ρ] in
theorem row_condition_of_integer_matrix_condition [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : integer_matrix_condition_4 v) : matrix_row_condition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem gradient_estimate_of_mem_span (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (U.homogeneous_gradient_estimate v) = (T.exists_uniform_valuation_bound_of_is_algebraic t U).homogeneous_gradient_estimate v :=
  Closed_1.map_end_pow_apply t (Matrix.of fun i _ => v i) hU

theorem lattice_span_value_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.exists_nsmul_mem_lattice_span S ≤ T.exists_nsmul_mem_lattice_span S' :=
  Closed_1.saturation_le_prime hS (Closed_1.principal_part_basis_limit hS' ho).1 (le.trans (Closed_1.principal_part_basis_limit hS' ho).2.1)

theorem lattice_span_eq_of_principal_basis (h : T.PrincipalPartBasis S) : T.exists_nsmul_mem_lattice_span S = S :=
  le_antisymm (Closed_1.saturation_le_prime h.1 h le_rfl) (Closed_1.principal_part_basis_limit h.1 h.2.1).2.1

theorem quotient_le_lattice_minor (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.exists_monic_annihilator_of_commute S φ / φ ≤ T.exi_111 (T.exists_nsmul_mem_lattice_span S) :=
  ge_of_tendsto (Closed_1.principal_part_basis_limit hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    MeasuredSubspaces.monotone_on_annihilator_ratio hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem rank_le_card_of_minor (ho : S ≤ T.o.pow ρ) : T.exi_111 S ≤ Fintype.card ρ := by
  have h := valuation_descent.rel_le_mul_card ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.PrincipalPartBasis (U i))
include hU

theorem specialized_block_le_power : is_unit_of_specialized_block_matrix v U ≤ T.o.pow ρ :=
  MeasuredSubspaces.block_submodule_le_pow v fun i => Closed_1.pow_unit_1 T.o ▸ (hU i).2.1

theorem sum_weight_le_sum : T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v U)) ≤ ∑ i, T.exi_111 (U i) := by
  have h := MeasuredSubspaces.minor_difference_le_sum v hU (fun _ => (Closed_1.bot_basis_and_rank (T := T)).1) fun _ => bot_le
  have hb : is_unit_of_specialized_block_matrix v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [int_102.Sub.is_unit_of_specialized_block_matrix, int_102.Sub.homogeneous_gradient_estimate]
  rw [hb, lattice_span_eq_of_principal_basis Closed_1.bot_basis_and_rank.1] at h
  simpa [(Closed_1.bot_basis_and_rank (T := T) (ι := ρ)).2, (Closed_1.bot_basis_and_rank (T := T) (ι := Unit)).2] using h

theorem sum_selected_le_div [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.exi_111 (U (c j)) ≤ T.exists_monic_annihilator_of_commute (is_unit_of_specialized_block_matrix v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (int_102.Sub.wei_100 fun j => U (c j)).exi_108 (complexity_select_option ℤ e) ≤ is_unit_of_specialized_block_matrix v U := by
    intro x hx
    rw [int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => MeasuredSubspaces.gradient_estimate_le_matrix_bound v U (c j) (int_102.Sub.mem_scalar_family_iff.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have hlo_148 : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ) = (int_102.Sub.wei_100 fun _ : ρ => T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow Unit)).exi_108 (complexity_select_option ℤ e) := by
    rw [Closed_1.transform_pow φ mem_valuation_subring_of_is_integral_2, Closed_1.pow_unit_1]
    exact int_102.Sub.ext fun x => by rw [int_102.Sub.aeval_mem_submodule_pow, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff]; rfl
  have h₁ : complexity_select_option ℤ e * complexity_select_option ℤ e.symm = 1 := by rw [selection_matrix_mul_1, Equiv.symm_comp_self, selection_complexity_id]
  have h₂ : complexity_select_option ℤ e.symm * complexity_select_option ℤ e = 1 := by rw [selection_matrix_mul_1, Equiv.self_comp_symm, selection_complexity_id]
  have key : T.exists_monic_annihilator_of_commute ((int_102.Sub.wei_100 fun j => U (c j)).exi_108 (complexity_select_option ℤ e)) φ = ∑ j, T.exists_monic_annihilator_of_commute (U (c j)) φ := by
    unfold Closed_1.exists_monic_annihilator_of_commute
    rw [hlo_148, ← int_102.Sub.map_eq_comap_of_inverse_2 h₂ h₁, ← int_102.Sub.map_eq_comap_of_inverse_2 h₂ h₁, RelativeSubmoduleMeasure.mapped_relation_eq_base _ h₁, RelativeSubmoduleMeasure.rel_product_eq_sum,
      ENNReal.toReal_sum fun j _ => valuation_descent.rel_pow_ne_top (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.exists_monic_annihilator_of_commute (U (c j)) φ = φ * T.exi_111 (U (c j)) := fun j =>
    (Closed_1.nonneg_separator_eq_mul (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.exi_111 (U (c j)) = T.exists_monic_annihilator_of_commute ((int_102.Sub.wei_100 fun j => U (c j)).exi_108 (complexity_select_option ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (MeasuredSubspaces.scale_transform_mono (specialized_block_le_power hU) hD φ) hφ.le

omit hU in
theorem homogenization_le_of_bounds {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.subobject_family_condition (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.exists_uniform_valuation_bound_of_is_algebraic (-b) ((A b).homogeneous_gradient_estimate w) ≤ S) : U.homogeneous_gradient_estimate w ≤ S := by
  obtain ⟨h_ne_zero_1173, height_linear_forms_le, h_loc_11777⟩ := h
  have hB := T.subspace_correspondence_inf_matrix (Matrix.of fun i (_ : Unit) => w i) U h_ne_zero_1173 S hS
  refine int_102.Sub.map_le_iff_le_comap_2.2 ((h_loc_11777 _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (height_linear_forms_le _ ⟨b, rfl⟩) (int_102.Sub.map_le_iff_le_comap_2.1 ?_)
  rw [← Closed_1.map_end_pow_apply (-b) _ (hA b)]
  exact le b

end Ari_102.MatrixIntegral
