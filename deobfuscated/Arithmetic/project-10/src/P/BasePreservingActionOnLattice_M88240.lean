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

structure Fin_101.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : Fin_101.{u} K) (N : Fin_101.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  app_preserves_bound : ∀ ι [Fintype ι] A, Fin_101.eta_100 (app ι A) = Fin_101.eta_100 A
  map_polynomial_action : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  matrix_identity_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.exi_108 t) = (app κ B).exi_108 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * Fin_101.eta_100 (M := N) ((app ι A).map (t.map F.val)) = Fin_101.eta_100 (M := M)
      ((int_102.Sub.wei_100 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    Con_101.is_term_conditional_prod B ((app κ A).map t) < ε
theorem Fin_101.exists_finite_rank_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : Fin_101.{u} K) : ∃ N : Fin_101.{u} K', Nonempty (Fin_101.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (ProjectiveMatrix.restrict_submodule_measure K' M).strict_rank_hom_point_condition
  have fin : N.rel (⊤ : N.toint_102.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, ← φ.app_bot, rel]
    exact ProjectiveMatrix.rel_ne_top_of_generic_fiberwise _ _
  obtain ⟨N, rfl⟩ : ∃ N' : Fin_101.{u} K', N'.toCompleteStrictRank = N := ⟨⟨N, fin⟩, rfl⟩
  have preserves_multiplier : ∀ ι [Fintype ι] S, eta_100 (M := N) (φ.app ι S) = ((ProjectiveMatrix.restrict_submodule_measure K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.app_bot]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (ProjectiveMatrix.scalar_extension_lattice_hom K' M ι)
      app_preserves_bound ι _ A := (preserves_multiplier ι _).trans (ProjectiveMatrix.scalar_extension_preserves_rank A)
      map_polynomial_action t A := (congrArg _ (ProjectiveMatrix.scalar_extension_map t A)).trans (φ.map_polynomial_action _ _)
      matrix_identity_2 t A := (congrArg _ (ProjectiveMatrix.scalar_extension_comap t A)).trans (φ.matrix_identity_2 _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.map_polynomial_action, preserves_multiplier]
    exact ProjectiveMatrix.scalar_extension_rank_map b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := ProjectiveMatrix.exists_scalar_extension_presentation S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.map_polynomial_action, Con_101.derivation_correction_formula, ← rel_to_real_eq_sub, ← rel_to_real_eq_sub,
      ← ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace Fin_101.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : Fin_101.{u} K} {N N' : Fin_101.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem map_sum_index_submodule (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.sum_index_submodule C) = (B.app ι A).sum_index_submodule (B.app κ C) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, int_102.Sub.sum_index_submodule_eq_inf, InfHomClass.map_inf, B.matrix_identity_2, B.matrix_identity_2, modular_condition_map, modular_condition_map]
theorem app_weighted_product {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (int_102.Sub.wei_100 A) = int_102.Sub.wei_100 fun j => B.app ι (A j) := by
  simp only [int_102.Sub.coordinate_product_eq_inf, map_finset_inf, Function.comp_def, B.matrix_identity_2, modular_condition_map]
variable [Algebra.IsAlgebraic K K']
private theorem base_change_matrix_comparison (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      eta_100 (M := M) ((int_102.Sub.wei_100 fun _ : Fin n => A).map (ProjectiveMatrix.restrict_scalars_matrix_1 b s)) =
        eta_100 (M := M') ((int_102.Sub.wei_100 fun _ : Fin n => A').map (ProjectiveMatrix.restrict_scalars_matrix_1 b s))) :
    eta_100 (M := N) ((B.app ι A).map t) = eta_100 (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ProjectiveMatrix.exists_common_field_of_definition t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (ProjectiveMatrix.basis_card_pos b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem matrix_ratio_multiplier_bound (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U (a i))) =
      eta_100 (M := M') (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B.app Unit (U (a i)))) =
      eta_100 (M := N') (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [isup_column_images_eq_product_map, isup_column_images_eq_product_map, ← B.app_weighted_product, ← B'.app_weighted_product]
  refine B.base_change_matrix_comparison B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, ProjectiveMatrix.map_restrict_scalars_eq_supremum, ProjectiveMatrix.map_restrict_scalars_eq_supremum]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U (a i))) =
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B.app Unit (U (a i)))) =
      eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => t r i) (B.app Unit (U' (a i)))) := B.matrix_ratio_multiplier_bound B U U' h t a
theorem exists_measure_preserving_intertwiner (B' : BaseChange M' N') (ψ : M.toint_102.Hom M'.toint_102) (hψ : is_measure_preserving ψ) :
    ∃! χ : N.toint_102.Hom N'.toint_102, is_measure_preserving χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ Con_101.is_algebraic_of_mem_adjoin_1 {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have relation_eq_of_same_power_classes : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → eta_100 T' = eta_100 T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.base_change_matrix_comparison B _ _ t fun F n b s => ?_
    rw [← ψ.app_weighted_product, ← ψ.map_polynomial_action, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.sum_index_submodule A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.map_sum_index_submodule, int_102.Sub.map_sum_index_from_cols]
    · rw [ψ.map_sum_index_submodule, B'.map_sum_index_submodule, int_102.Sub.map_sum_index_from_cols]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, int_102.Sub.ring_map_comp_compatible .., int_102.Sub.ring_map_comp_compatible ..⟩
  obtain ⟨χ, hχ, ext⟩ := ProjectiveMatrix.lattice_relation_induction relation_eq_of_same_power_classes top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (int_102.Sub.map_one_1 _).symm, (int_102.Sub.map_one_1 _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine int_102.Hom.ext fun ι _ => Con_101.lattice_lipschitz_estimate (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.is_term_conditional_prod S T).le) (fun S T => (hχ.is_term_conditional_prod S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.map_polynomial_action, e]
theorem base_preserving_action_on_lattice {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) :
    ∃ b : AdmissibleSubobjectAction G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.exists_measure_preserving_intertwiner B (a.hom g) (a.action_measure_preserving g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (int_102.Hom.analytic_at_matrix_of _) ⟨is_measure_preserving.analytic_at_matrix_of N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [int_102.Hom.hom_comp_app, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end Fin_101.BaseChange

end Ari_102
