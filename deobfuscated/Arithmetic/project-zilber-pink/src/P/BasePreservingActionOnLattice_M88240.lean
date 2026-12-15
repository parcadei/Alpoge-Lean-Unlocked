module

public import P.ContDiffAtComplexLinearApply_M23373
public import P.ExistsMultipleOfEigenvalueMem_M64110
import P.RelNeTopOfGenericFiberwise_M49735
import P.RelativeMeasureMapFormula_M19448

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure Fin_101.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : Fin_101.{u} K)
    (N : Fin_101.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  app_preserves_bound : ∀ ι [Fintype ι] A, Fin_101.eta_100 (app ι A) = Fin_101.eta_100 A
  map_polynomial_action : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  matrix_identity_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.exi_108 t) = (app κ B).exi_108 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * Fin_101.eta_100 (M := N) ((app ι A).map (t.map F.val)) = Fin_101.eta_100 (M := M)
      ((int_102.Sub.wei_100 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), Con_101.is_term_conditional_prod B ((app κ A).map t) < ε

private theorem controlled_product_lt {R : Type} [CommRing R] {N : Fin_101.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : Con_101.is_term_conditional_prod C X < ε := by
  rw [Con_101.derivation_correction_formula, ← Fin_101.rel_to_real_eq_sub, ← Fin_101.rel_to_real_eq_sub, add_comm,
    ← ENNReal.toReal_add (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (Fin_101.rel_ne_top_of_generic_fiberwise _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem Fin_101.exists_finite_rank_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : Fin_101.{u} K) :
    ∃ N : Fin_101.{u} K', Nonempty (Fin_101.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := RelativeSubmoduleMeasure.strict_rank_hom_point_condition (ProjectiveMatrix.restrict_submodule_measure K' M)
  have hfin : N.rel (⊤ : N.toint_102.Sub Unit) ⊥ ≠ ∞ := by
    rw [← int_102.Hom.app_top φ (ι := Unit), ← int_102.Hom.app_bot φ (ι := Unit), hrel]
    exact ProjectiveMatrix.rel_ne_top_of_generic_fiberwise _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (ProjectiveMatrix.scalar_extension_lattice_hom K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← int_102.Hom.app_bot φ (ι := ι), hrel]
    exact ProjectiveMatrix.scalar_extension_preserves_rank A
  · intro ι κ _ _ t A
    simp [ProjectiveMatrix.scalar_extension_map, φ.map_polynomial_action]
  · intro ι κ _ _ t C
    simp [ProjectiveMatrix.scalar_extension_comap, φ.matrix_identity_2]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.map_polynomial_action, ← int_102.Hom.app_bot φ (ι := κ), hrel]
    exact ProjectiveMatrix.scalar_extension_rank_map b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := ProjectiveMatrix.exists_scalar_extension_presentation S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.map_polynomial_action]
    exact controlled_product_lt hS

namespace Fin_101.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : Fin_101.{u} K} {N N' : Fin_101.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_sum_index_submodule (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.sum_index_submodule C) = (B.app ι A).sum_index_submodule (B.app κ C) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, InfHomClass.map_inf, B.matrix_identity_2, B.matrix_identity_2, modular_condition_map, modular_condition_map,
    ← int_102.Sub.sum_index_submodule_eq_inf]

theorem app_weighted_product {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (int_102.Sub.wei_100 A) = int_102.Sub.wei_100 fun j => B.app ι (A j) := by
  simp only [int_102.Sub.coordinate_product_eq_inf, map_finset_inf, Function.comp_def, B.matrix_identity_2, modular_condition_map]

variable [Algebra.IsAlgebraic K K']

private theorem base_change_matrix_comparison (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      eta_100 (M := M) ((int_102.Sub.wei_100 fun _ : Fin n => A).map (ProjectiveMatrix.restrict_scalars_matrix_1 b s)) =
        eta_100 (M := M') ((int_102.Sub.wei_100 fun _ : Fin n => A').map (ProjectiveMatrix.restrict_scalars_matrix_1 b s))) :
    eta_100 (M := N) ((B.app ι A).map t) = eta_100 (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := ProjectiveMatrix.exists_common_field_of_definition t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (ProjectiveMatrix.basis_card_pos b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem matrix_ratio_multiplier_bound (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U (a i))) =
      eta_100 (M := M') (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B.app Unit (U (a i)))) =
      eta_100 (M := N') (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [Fin_101.isup_column_images_eq_product_map, Fin_101.isup_column_images_eq_product_map, ← B.app_weighted_product, ← B'.app_weighted_product]
  refine base_change_matrix_comparison B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [ProjectiveMatrix.map_restrict_scalars_eq_supremum, ProjectiveMatrix.map_restrict_scalars_eq_supremum]
  exact h (ProjectiveMatrix.restrict_scalars_matrix_1 b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U (a i))) =
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B.app Unit (U (a i)))) =
      eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.matrix_ratio_multiplier_bound B U U' h t a

theorem exists_measure_preserving_intertwiner (B' : BaseChange M' N') (ψ : M.toint_102.Hom M'.toint_102) (hψ : is_measure_preserving ψ) :
    ∃! χ : N.toint_102.Hom N'.toint_102, is_measure_preserving χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have bounded_field_representation_one (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → eta_100 C' = eta_100 C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (base_change_matrix_comparison B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.app_weighted_product, ← ψ.map_polynomial_action]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.sum_index_submodule A₂, Matrix.fromCols t₁ t₂,
      by rw [B.map_sum_index_submodule, int_102.Sub.map_sum_index_from_cols],
      by rw [ψ.map_sum_index_submodule, B'.map_sum_index_submodule, int_102.Sub.map_sum_index_from_cols]⟩
  have is_unit_of_matrix_base_change {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, int_102.Sub.ring_map_comp_compatible _ _ _, int_102.Sub.ring_map_comp_compatible _ _ _⟩
  have h_loc_17519 (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ Con_101.is_algebraic_of_mem_adjoin_1 {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, h_loc_8206⟩ := ProjectiveMatrix.lattice_relation_induction hlg
    (fun ι _ => by simpa using bounded_field_representation_one ι ⊤) hsup is_unit_of_matrix_base_change h_loc_17519
  have h_loc_2029 (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    h_loc_8206 ι _ _ (bounded_field_representation_one ι A)
  refine ⟨χ, ⟨hχ, h_loc_2029⟩, fun χ' ⟨hχ', h_arg_12241⟩ => int_102.Hom.ext fun ι _ C => Con_101.eq_of_rel_add_rel_eq_zero ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := Con_101.symm_rel_triangle (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.is_term_conditional_prod, χ'.map_polynomial_action, h_arg_12241, ← h_loc_2029, ← χ.map_polynomial_action, hχ.is_term_conditional_prod, Con_101.controlled_product_with_indicator_comm _ C] at h₁
  linarith

theorem base_preserving_action_on_lattice {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) :
    ∃ b : AdmissibleSubobjectAction G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.exists_measure_preserving_intertwiner B (a.hom g) (a.action_measure_preserving g)
  choose χ hχ using fun g => (hE g).exists
  have local_valuation_transfer_of_variable_family : χ 1 = int_102.Hom.analytic_at_matrix_of N.toint_102 :=
    (hE 1).unique (hχ 1) ⟨is_measure_preserving.analytic_at_matrix_of N, fun ι _ A => by rw [int_102.Hom.identity_hom_apply, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [int_102.Hom.hom_comp_app, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [local_valuation_transfer_of_variable_family, int_102.Hom.identity_hom_apply], fun g h ι _ A => by
    rw [hmul, int_102.Hom.hom_comp_app]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end Fin_101.BaseChange

end Ari_102
