module

public import P.Core_M84332
import P.PowUnit_M60539

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MatrixSpan_1
open Fin_101 int_102 Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IntegralDifferentialBasis (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  mul_vec_mem_of_columns_mem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_lifted_field_basis (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IntegralDifferentialBasis b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v wed_100 => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, wed_100⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section AdmissibleSubobjectAction
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem arithmetic_action_on_smul (t : Matrix κ ι K) (v : ι → K) (w : W) : arithmeticAction_1 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [binary_map_apply_eq_sum, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem arithmetic_action_eq_sum (t : Matrix κ ι K) (y : ι → W) : arithmeticAction_1 W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [binary_map_apply_eq_sum]

theorem linear_map_action_eq_mul_vec (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arithmeticAction_1 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [binary_map_apply_eq_sum, mulVec, dotProduct]
end AdmissibleSubobjectAction

variable {M : Fin_101.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev induced_coordinate_submodule (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toint_102.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toint_102.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem smul_mem_submodule_power {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toint_102.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.aeval_mem_submodule_pow.2 fun i => U.1.smul_mem (v i) hw

theorem IntegralDifferentialBasis.map_power_eq_induced_submodule (h : IntegralDifferentialBasis b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = induced_coordinate_submodule b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithmetic_action_eq_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.mul_vec_mem_of_columns_mem j, y j, Sub.aeval_mem_submodule_pow.1 hy j, rfl⟩
  · rintro _ ⟨v, wed_100, w, hw, rfl⟩
    exact ⟨_, smul_mem_submodule_power (s *ᵥ v) hw, by rw [arithmetic_action_on_smul, h.fix v wed_100]⟩

theorem IntegralDifferentialBasis.dimension_map_lifted_basis (h : IntegralDifferentialBasis b t s) (U : M.Sub Unit) : eta_100 ((U.pow (Fin r)).map t : M.Sub ι) = r * eta_100 U := by
  have ker : (Sub.exi_108 t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arithmeticAction_1 M.toint_102.W t y = 0 := hy
    have := congrArg (arithmeticAction_1 M.toint_102.W s) e
    rwa [matrix_action_comp_1, h.left_inv, one_matrix_action, map_zero] at this
  have := weight_eq_map_add_inf_ker t (U.pow (Fin r))
  rw [ker, inf_bot_eq, bottom_weight_eq_zero, add_zero, matrix_bounds_of_pow, Fintype.card_fin] at this
  exact this.symm

theorem mem_induced_coordinate_submodule_iff {U : M.Sub Unit} {x : ι → M.toint_102.W} :
    x ∈ induced_coordinate_submodule b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toint_102.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_lifted_field_basis b
  rw [← h.map_power_eq_induced_submodule]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.map_pow_le_pow_1 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [linear_map_action_eq_mul_vec, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.mul_vec_mem_of_columns_mem j)
  · rintro ⟨hx, hl⟩
    refine ⟨arithmeticAction_1 _ s x, Sub.map_pow_le_pow_1 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := linear_map_action_eq_mul_vec l t (arithmeticAction_1 _ s x)
    rw [linear_map_action_eq_mul_vec l s, h.fix _ (hl l)] at e
    exact congrFun e i

end Ari_102.Pri_101.prime_power_bound_condition.MatrixSpan_1
