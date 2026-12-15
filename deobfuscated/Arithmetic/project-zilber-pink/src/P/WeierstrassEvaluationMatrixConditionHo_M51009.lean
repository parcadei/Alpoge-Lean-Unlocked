import Mathlib
import P.NumberFieldLocalConditionHolds_M68368
import P.EvaluationFieldCondition_M90011

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.NumberFieldFinset_1

open NumberField

noncomputable section

theorem log_norm_embedding_le_log_height {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    Real.log ‖φ x‖ ≤ Height.logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  set w := InfinitePlace.mk φ
  have hw : w x = ‖φ x‖ := InfinitePlace.apply φ x
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x) ≤
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 : Real.log (w x) ≤ Real.posLog (w x) := by
    rw [Real.posLog]; exact le_max_right _ _
  have h5 : Real.log (w x) = Real.log ‖φ x‖ := by rw [hw]
  linarith

end

end EllipticFunctionArithmetic.G.NumberFieldFinset_1

namespace EllipticFunctionArithmetic.G

open EllipticFunctionArithmetic.G.NumberFieldFinset_1

theorem weierstrass_coordinate_log_bound : EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.evaluation_field_condition := by
  intro F hF x
  have : NumberField F := {}
  rw [← residue_matrix_condition_6.G.dedekind_height_condition_holds_2 F x]
  exact log_norm_embedding_le_log_height F.val.toRingHom x

theorem weierstrass_evaluation_matrix_condition_holds : EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.evaluation_matrix_condition := by
  intro x hx
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 4) with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have hlt : Real.log t = (1 / 4) * Real.log x := Real.log_rpow hx0 _
  have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have abv_100 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_mul (by norm_num) hx0.ne']
  nlinarith

end EllipticFunctionArithmetic.G
