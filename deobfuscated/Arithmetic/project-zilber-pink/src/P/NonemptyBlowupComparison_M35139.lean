module
public import P.NonemptyBlowupComparison_M75538
public import P.NumberFieldScalarExtension_M03944
public import P.GaloisFamilyEstimate_M09177

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem basis_card_cast_ne_zero (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem uniform_test_bounds_constant_product (b : Module.Basis D ℚ L) {A : DenseRationalPlaceSystem} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : UniformTestBounds b A (int_102.Sub.wei_100 fun _ : D => U) := by
  intro a
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
  rw [int_102.Sub.mem_weighted_product_iff] at hx ⊢
  intro c
  have key : (fun k => arithmeticAction_1 A.M.W (derivation_frame_base_change b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, derivation_frame_base_change, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace NormalizedPlaceMeasure

variable {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (H : NormalizedPlaceMeasure L b A)

theorem embedding_le_iff {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def transfer_submodule (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.exists_preimage_of_test_bounds _ (uniform_test_bounds_constant_product b U)).choose

theorem transfer_eq_constant_product {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.transfer_submodule κ U) = int_102.Sub.wei_100 fun _ : D => U :=
  letI := Classical.decEq κ
  (H.exists_preimage_of_test_bounds _ (uniform_test_bounds_constant_product b U)).choose_spec

theorem transfer_submodule_inf {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.transfer_submodule κ (U ⊓ V) = H.transfer_submodule κ U ⊓ H.transfer_submodule κ V :=
  H.e_inj κ (by
    rw [map_inf, H.transfer_eq_constant_product, H.transfer_eq_constant_product, H.transfer_eq_constant_product]
    exact int_102.Sub.weighted_product_inf (fun _ => U) (fun _ => V))

theorem transfer_submodule_preserves_multiplier {κ : Type} [Fintype κ] (U : A.M.Sub κ) : Fin_101.eta_100 (H.transfer_submodule κ U) = Fin_101.eta_100 U := by
  have h := H.rank_map_eq_card_mul (H.transfer_submodule κ U)
  rw [H.transfer_eq_constant_product, Fin_101.product_dimension_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (basis_card_cast_ne_zero b) h).symm

def transfer_subspace_order_hom (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.transfer_submodule κ, fun U V h => H.embedding_le_iff.mp (by
    rw [H.transfer_eq_constant_product, H.transfer_eq_constant_product]
    exact int_102.Sub.weighted_product_mono fun _ => h)⟩

theorem uniform_test_bounds_action (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    UniformTestBounds b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).map_polynomial_action]
  exact (A.act.hom g).mono (H.map_scalar_le_2 X a)

def act_on_submodule (g : configuration_permutation_subgroup prime_measure_index) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.exists_preimage_of_test_bounds _ (H.uniform_test_bounds_action g X)).choose

theorem embedding_action_eq (g : configuration_permutation_subgroup prime_measure_index) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.act_on_submodule g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.exists_preimage_of_test_bounds _ (H.uniform_test_bounds_action g X)).choose_spec

def permutation_endomorphism (g : configuration_permutation_subgroup prime_measure_index) : H.M.toint_102.Hom H.M.toint_102 where
  app κ _ :=
    { toFun := H.act_on_submodule g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, embedding_action_eq])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, embedding_action_eq])
      map_top' := H.e_inj κ (by simp only [map_top, embedding_action_eq])
      map_bot' := H.e_inj κ (by simp only [map_bot, embedding_action_eq]) }
  map_polynomial_action t X := H.e_inj _ (by
    show H.e _ (H.act_on_submodule g _ (X.map t)) = H.e _ ((H.act_on_submodule g _ X).map t)
    rw [embedding_action_eq, H.e_map, H.e_map, embedding_action_eq, (A.act.hom g).map_polynomial_action])
  matrix_identity_2 t X := H.e_inj _ (by
    show H.e _ (H.act_on_submodule g _ (X.exi_108 t)) = H.e _ ((H.act_on_submodule g _ X).exi_108 t)
    rw [embedding_action_eq, H.matrix_subspace_compatibility, H.matrix_subspace_compatibility, embedding_action_eq, (A.act.hom g).matrix_identity_2])

def configuration_action : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) H.M where
  hom := H.permutation_endomorphism
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.act_on_submodule 1 ι X) = H.e ι X
    rw [embedding_action_eq, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.act_on_submodule (g * h) ι X) = H.e ι (H.act_on_submodule g ι (H.act_on_submodule h ι X))
    rw [embedding_action_eq, embedding_action_eq, embedding_action_eq, A.act.mul])
  eta_100 g ι _ X := by
    show Fin_101.eta_100 (H.act_on_submodule g ι X) = Fin_101.eta_100 X
    have h := H.rank_map_eq_card_mul (H.act_on_submodule g ι X)
    rw [embedding_action_eq, A.ratio_multiplier_eq, H.rank_map_eq_card_mul] at h
    exact (mul_left_cancel₀ (basis_card_cast_ne_zero b) h).symm

theorem embedding_i_sup {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem base_change_column_estimate {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (int_102.Sub.homogeneous_gradient_estimate w (H.transfer_submodule Unit U)) =
      ⨆ c : D, int_102.Sub.homogeneous_gradient_estimate (fun k : ρ × D => derivation_frame_base_change b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.transfer_submodule Unit U).map _) = _
  rw [H.e_map, H.transfer_eq_constant_product]
  exact (Fin_101.isup_column_images_eq_product_map (fun k c => derivation_frame_base_change b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem base_change_gradient_estimate {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) (H.transfer_submodule Unit (U i))) =
      ⨆ p : κ × D, int_102.Sub.homogeneous_gradient_estimate (fun k => derivation_frame_base_change b v k p) (U p.1) := by
  rw [H.embedding_i_sup, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.base_change_column_estimate]
  rfl

theorem multiplier_product_eq_sup {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * Fin_101.eta_100 (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) (H.transfer_submodule Unit (U i))) =
      Fin_101.eta_100 (⨆ p : κ × D, int_102.Sub.homogeneous_gradient_estimate (fun k => derivation_frame_base_change b v k p) (U p.1)) := by
  rw [← H.rank_map_eq_card_mul, H.base_change_gradient_estimate]

theorem finite_rank_measure_condition : A.toNormalizedMeasureAction.EquivariantRankPreservingMap H.M (H.transfer_subspace_order_hom Unit) H.configuration_action where
  eta_100 U := H.transfer_submodule_preserves_multiplier U
  top := H.e_inj Unit (by
    show H.e Unit (H.transfer_submodule Unit ⊤) = H.e Unit ⊤
    rw [H.transfer_eq_constant_product, map_top, int_102.Sub.weighted_product_top])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.act_on_submodule g Unit (H.transfer_submodule Unit U)) = H.e Unit (H.transfer_submodule Unit ((A.act.hom g).app Unit U))
    rw [embedding_action_eq, H.transfer_eq_constant_product, H.transfer_eq_constant_product, int_102.Hom.app_weighted_product])
  pair x x' _ _ a a' := by
    show val (H.transfer_submodule Unit _ ⊓ H.transfer_submodule Unit _) = val (_ ⊓ _)
    rw [← H.transfer_submodule_inf, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, H.transfer_submodule_preserves_multiplier]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (basis_card_cast_ne_zero b)
    exact (H.multiplier_product_eq_sup v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (derivation_frame_base_change b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.multiplier_product_eq_sup v fun i => (A.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i)).symm)

end NormalizedPlaceMeasure

theorem NumberFieldScalarExtension.nonempty_blowup_comparison (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : DenseRationalPlaceSystem) : Nonempty (NumberFieldScalarExtension L b A) := by
  obtain ⟨H⟩ := NormalizedPlaceMeasure.nonempty_blowup_comparison L b A
  exact ⟨{
    W := H.finite_rank_measure_condition.lifted_constraint_subspace
    e := H.e
    e_inj := H.e_inj
    rank_map_eq_card_mul := H.rank_map_eq_card_mul
    e_map := H.e_map
    matrix_subspace_compatibility := H.matrix_subspace_compatibility
    map_scalar_le_2 := H.map_scalar_le_2
    exists_preimage_of_test_bounds := H.exists_preimage_of_test_bounds
    eqv_mul_vec := fun g κ _ X => H.embedding_action_eq g κ X
    ext := H.transfer_subspace_order_hom
    ext_of_sum_coordinates := fun U => H.transfer_eq_constant_product U
    step_eq_ext := fun x a _ => Mri_100.map_filtration_step _ H.finite_rank_measure_condition.eta_100 H.finite_rank_measure_condition.top _ _ }⟩

end com_125.Field
