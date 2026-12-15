module
public import P.NumberFieldScalarExtension_M03944
public import P.DomainMul_M02695

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

section number_field_valuation_bound_3
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem frame_base_change_rat_apply (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    derivation_frame_base_change b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [derivation_frame_base_change, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem arithmetic_action_base_change_apply [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    arithmeticAction_1 W (derivation_frame_base_change b (t.map (algebraMap ℚ L))) y (k, d) = arithmeticAction_1 W t (fun i => y (i, d)) k := by
  rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [frame_base_change_rat_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end number_field_valuation_bound_3

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : int_102.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_coordinate_product (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (int_102.Sub.wei_100 fun _ : D => U).map (derivation_frame_base_change b (t.map (algebraMap ℚ L))) = int_102.Sub.wei_100 fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (int_102.Sub.wei_100 fun _ : D => U).1.map (arithmeticAction_1 M.W _) ↔ x ∈ (int_102.Sub.wei_100 fun _ : D => U.map t).1
  rw [Submodule.mem_map, int_102.Sub.mem_weighted_product_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [int_102.Sub.mem_weighted_product_iff] at hy
    have h : (fun k => arithmeticAction_1 M.W (derivation_frame_base_change b (t.map (algebraMap ℚ L))) y (k, d)) = arithmeticAction_1 M.W t (fun i => y (i, d)) :=
      funext fun k => arithmetic_action_base_change_apply b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, int_102.Sub.mem_weighted_product_iff.2 fun d => hz d, ?_⟩
    funext p
    rw [arithmetic_action_base_change_apply]
    exact congrFun (hzx p.2) p.1

theorem matrix_bound_coordinate_product (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (int_102.Sub.wei_100 fun _ : D => B).exi_108 (derivation_frame_base_change b (t.map (algebraMap ℚ L))) = int_102.Sub.wei_100 fun _ : D => B.exi_108 t := by
  apply Subtype.ext
  ext x
  change arithmeticAction_1 M.W _ x ∈ (int_102.Sub.wei_100 fun _ : D => B).1 ↔ x ∈ (int_102.Sub.wei_100 fun _ : D => B.exi_108 t).1
  rw [int_102.Sub.mem_weighted_product_iff, int_102.Sub.mem_weighted_product_iff]
  refine forall_congr' fun d => ?_
  have h : (fun k => arithmeticAction_1 M.W (derivation_frame_base_change b (t.map (algebraMap ℚ L))) x (k, d)) = arithmeticAction_1 M.W t (fun i => x (i, d)) :=
    funext fun k => arithmetic_action_base_change_apply b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem coordinate_action_eq_basis_sum {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    arithmeticAction_1 W (derivation_frame_base_change b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, arithmeticAction_1 W (derivation_frame_base_change b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, binary_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [binary_map_apply_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [derivation_frame_base_change, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem ext_bot : chart_linear_comp_eq_transition.ext κ ⊥ = ⊥ := by
  apply chart_linear_comp_eq_transition.e_inj κ
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, int_102.Sub.weighted_product_bot, map_bot]

theorem exists_extension_infinite_place (U V : A.M.Sub κ) : chart_linear_comp_eq_transition.ext κ (U ⊓ V) = chart_linear_comp_eq_transition.ext κ U ⊓ chart_linear_comp_eq_transition.ext κ V := by
  apply chart_linear_comp_eq_transition.e_inj κ
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, map_inf, chart_linear_comp_eq_transition.ext_of_sum_coordinates, chart_linear_comp_eq_transition.ext_of_sum_coordinates]
  exact int_102.Sub.weighted_product_inf (fun _ => U) (fun _ => V)

theorem ext_sup_1 (U V : A.M.Sub κ) : chart_linear_comp_eq_transition.ext κ (U ⊔ V) = chart_linear_comp_eq_transition.ext κ U ⊔ chart_linear_comp_eq_transition.ext κ V := by
  apply chart_linear_comp_eq_transition.e_inj κ
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, map_sup, chart_linear_comp_eq_transition.ext_of_sum_coordinates, chart_linear_comp_eq_transition.ext_of_sum_coordinates]
  exact int_102.Sub.weighted_product_sup (fun _ => U) (fun _ => V)

theorem extend_subspace_map (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    chart_linear_comp_eq_transition.ext κ' (U.map t) = (chart_linear_comp_eq_transition.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply chart_linear_comp_eq_transition.e_inj κ'
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, chart_linear_comp_eq_transition.e_map, chart_linear_comp_eq_transition.ext_of_sum_coordinates, map_coordinate_product]

theorem matrix_bound_scalar_extension (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    chart_linear_comp_eq_transition.ext κ (B.exi_108 t) = (chart_linear_comp_eq_transition.ext κ' B).exi_108 (t.map (algebraMap ℚ L)) := by
  apply chart_linear_comp_eq_transition.e_inj κ
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, chart_linear_comp_eq_transition.matrix_subspace_compatibility, chart_linear_comp_eq_transition.ext_of_sum_coordinates, matrix_bound_coordinate_product]

theorem eventually_bounded_ratio_multiplier_1 (U : A.M.Sub κ) : Fin_101.eta_100 (chart_linear_comp_eq_transition.ext κ U) = Fin_101.eta_100 U := by
  have h := chart_linear_comp_eq_transition.rank_map_eq_card_mul (chart_linear_comp_eq_transition.ext κ U)
  rw [chart_linear_comp_eq_transition.ext_of_sum_coordinates, Fin_101.product_dimension_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem ext_preserves_product_indicator (U V : A.M.Sub κ) : Con_101.is_term_conditional_prod (chart_linear_comp_eq_transition.ext κ U) (chart_linear_comp_eq_transition.ext κ V) = Con_101.is_term_conditional_prod U V := by
  simp only [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier, ← chart_linear_comp_eq_transition.ext_sup_1, ← chart_linear_comp_eq_transition.exists_extension_infinite_place, chart_linear_comp_eq_transition.eventually_bounded_ratio_multiplier_1]

theorem generated_sublattice_restrict_scalars (S : chart_linear_comp_eq_transition.W.M.Sub κ) (hS : chart_linear_comp_eq_transition.W.GeneratedSublattice S) : A.GeneratedSublattice (chart_linear_comp_eq_transition.e κ S) := by
  unfold NormalizedMeasureAction.GeneratedSublattice at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [chart_linear_comp_eq_transition.step_eq_ext x a hx, chart_linear_comp_eq_transition.ext_of_sum_coordinates]
    refine int_102.GeneratedSublattice.wei_100 fun _ => int_102.GeneratedSublattice.gen ?_
    simp only [NormalizedMeasureAction.arithmetic_bounds_of_common_scale, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ h_arg_9163 h_arg_14040 => rw [map_inf]; exact int_102.GeneratedSublattice.inf h_arg_9163 h_arg_14040
  | sup _ _ h_arg_9163 h_arg_14040 => rw [map_sup]; exact int_102.GeneratedSublattice.sup h_arg_9163 h_arg_14040
  | map t _ ih => rw [chart_linear_comp_eq_transition.e_map]; exact int_102.GeneratedSublattice.map _ ih
  | comap t _ ih => rw [chart_linear_comp_eq_transition.matrix_subspace_compatibility]; exact int_102.GeneratedSublattice.comap _ ih

theorem generated_sublattice_ext (U : A.M.Sub κ) (hU : A.GeneratedSublattice U) : chart_linear_comp_eq_transition.W.GeneratedSublattice (chart_linear_comp_eq_transition.ext κ U) := by
  unfold NormalizedMeasureAction.GeneratedSublattice at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← chart_linear_comp_eq_transition.step_eq_ext x a hx]
    refine int_102.GeneratedSublattice.gen ?_
    simp only [NormalizedMeasureAction.arithmetic_bounds_of_common_scale, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [chart_linear_comp_eq_transition.ext_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ h_arg_9163 h_arg_14040 => rw [chart_linear_comp_eq_transition.exists_extension_infinite_place]; exact int_102.GeneratedSublattice.inf h_arg_9163 h_arg_14040
  | sup _ _ h_arg_9163 h_arg_14040 => rw [chart_linear_comp_eq_transition.ext_sup_1]; exact int_102.GeneratedSublattice.sup h_arg_9163 h_arg_14040
  | map t _ ih => rw [chart_linear_comp_eq_transition.extend_subspace_map]; exact int_102.GeneratedSublattice.map _ ih
  | comap t _ ih => rw [chart_linear_comp_eq_transition.matrix_bound_scalar_extension]; exact int_102.GeneratedSublattice.comap _ ih

theorem ext_map_witt_lift (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    chart_linear_comp_eq_transition.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (chart_linear_comp_eq_transition.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [chart_linear_comp_eq_transition.extend_subspace_map, h]

theorem coordinate_extension_eq_basis_map [DecidableEq κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    S = (chart_linear_comp_eq_transition.ext (κ × D) (chart_linear_comp_eq_transition.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply chart_linear_comp_eq_transition.e_inj κ
  rw [chart_linear_comp_eq_transition.e_map, chart_linear_comp_eq_transition.ext_of_sum_coordinates]
  have hX := chart_linear_comp_eq_transition.map_scalar_le_2 S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := arithmeticAction_1 A.M.W (derivation_frame_base_change b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [int_102.Sub.mem_weighted_product_iff]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [coordinate_action_eq_basis_sum, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show arithmeticAction_1 A.M.W (derivation_frame_base_change b (b c₀ • (1 : Matrix κ κ L)))
          (arithmeticAction_1 A.M.W (derivation_frame_base_change b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← matrix_mul_action_eq_comp_apply, ← domain_mul, h1, equivariant_domain_map_of_growth, one_matrix_action]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [int_102.Sub.mem_weighted_product_iff] at hy
    rw [coordinate_action_eq_basis_sum]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem exists_linear_map_of_period_uniformization (S : chart_linear_comp_eq_transition.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', chart_linear_comp_eq_transition.W.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (chart_linear_comp_eq_transition.e κ S) ε hε
  refine ⟨(chart_linear_comp_eq_transition.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    int_102.GeneratedSublattice.map _ (chart_linear_comp_eq_transition.generated_sublattice_ext X hX), ?_⟩
  calc Con_101.is_term_conditional_prod S _
      = Con_101.is_term_conditional_prod ((chart_linear_comp_eq_transition.ext (κ × D) (chart_linear_comp_eq_transition.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((chart_linear_comp_eq_transition.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← chart_linear_comp_eq_transition.coordinate_extension_eq_basis_map S]
    _ ≤ Con_101.is_term_conditional_prod (chart_linear_comp_eq_transition.ext (κ × D) (chart_linear_comp_eq_transition.e κ S)) (chart_linear_comp_eq_transition.ext (κ × D) X) := Fin_101.controlled_product_with_indicator_map_le_1 _ _ _
    _ = Con_101.is_term_conditional_prod (chart_linear_comp_eq_transition.e κ S) X := chart_linear_comp_eq_transition.ext_preserves_product_indicator _ _
    _ < ε := hd

end NumberFieldScalarExtension

end com_125.Field
