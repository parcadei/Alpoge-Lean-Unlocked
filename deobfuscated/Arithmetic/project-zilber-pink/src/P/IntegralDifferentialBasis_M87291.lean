module

public import P.Core_M84332
import P.PowUnit_M60539

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MatrixSpan_1
open Fin_101 int_102 Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IntegralDifferentialBasis (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  mul_vec_mem_of_columns_mem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_lifted_field_basis (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), IntegralDifferentialBasis b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v wed_100 => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, wed_100⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section AdmissibleSubobjectAction
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem arithmetic_action_on_smul (t : Matrix κ ι K) (v : ι → K) (w : W) :
    arithmeticAction_1 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [binary_map_apply_eq_sum, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem linear_map_action_eq_mul_vec (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arithmeticAction_1 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [binary_map_apply_eq_sum, mulVec, dotProduct]
end AdmissibleSubobjectAction

variable {M : Fin_101.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev induced_coordinate_submodule (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toint_102.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.toint_102.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem IntegralDifferentialBasis.map_power_eq_induced_submodule (h : IntegralDifferentialBasis b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = induced_coordinate_submodule b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show arithmeticAction_1 _ t y = ∑ j, fun i => t i j • y j by funext; simp [binary_map_apply_eq_sum]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.mul_vec_mem_of_columns_mem j, y j, Sub.aeval_mem_submodule_pow.1 hy j, rfl⟩
  · rintro _ ⟨v, wed_100, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.aeval_mem_submodule_pow.2 fun j => U.1.smul_mem _ hw,
      by rw [arithmetic_action_on_smul, h.fix v wed_100]⟩

theorem IntegralDifferentialBasis.dimension_map_lifted_basis (h : IntegralDifferentialBasis b t s) (U : M.Sub Unit) :
    eta_100 ((U.pow (Fin r)).map t : M.Sub ι) = r * eta_100 U := by
  have hk : int_102.Sub.exi_108 t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.bot_val, Submodule.mem_bot, ← one_matrix_action (R := K) x, ← h.left_inv, matrix_mul_action_eq_comp_apply,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := weight_eq_map_add_inf_ker t (U.pow (Fin r))
  rw [hk, inf_bot_eq, bottom_weight_eq_zero, add_zero, matrix_bounds_of_pow, Fintype.card_fin] at e
  exact e.symm

theorem mem_induced_coordinate_submodule_iff {U : M.Sub Unit} {x : ι → M.toint_102.W} :
    x ∈ induced_coordinate_submodule b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toint_102.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_lifted_field_basis b
  rw [← h.map_power_eq_induced_submodule U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.map_pow_le_pow_1 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [linear_map_action_eq_mul_vec, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.mul_vec_mem_of_columns_mem j)
  · rintro ⟨hx, hl⟩
    refine ⟨arithmeticAction_1 _ s x, Sub.map_pow_le_pow_1 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (linear_map_action_eq_mul_vec l t (arithmeticAction_1 _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, linear_map_action_eq_mul_vec, h.fix _ (hl l)]

end Ari_102.Pri_101.prime_power_bound_condition.MatrixSpan_1
