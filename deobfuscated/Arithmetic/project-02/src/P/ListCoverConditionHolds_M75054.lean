import P.FiniteListCondition_M08194

namespace w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem list_cover_condition_holds : list_cover_condition := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.eq_zero_of_mem_kernel v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) ∧ y.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) := hx
    have hw' : matrix_list_prod_bound x + matrix_list_prod_bound y ≤ w := hw
    have h_loc_2816 : (BoundedLatticePairs.inf x y).box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) ∧ y.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (BoundedLatticePairs.inf x y) h_loc_2816 hw'
    have hs := L.configuration_mem_of_cases v x y
    have h_loc_3846 := L.pairing_eval_nonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((matrix_list_prod_bound x + matrix_list_prod_bound y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) ∧ y.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) := hx
    have hw' : matrix_list_prod_bound x + matrix_list_prod_bound y ≤ w := hw
    have h_loc_2816 : (BoundedLatticePairs.sup x y).box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) ∧ y.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (BoundedLatticePairs.sup x y) h_loc_2816 hw'
    have hs := L.configuration_mem_of_cases v x y
    have h_loc_3846 := L.pairing_eval_nonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((matrix_list_prod_bound x + matrix_list_prod_bound y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem finite_list_cover_condition_holds : finite_list_cover_condition := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have h_loc_2816 : ∀ y : BoundedLatticePairs (EtaleSolution T), y.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) → y.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (BoundedLatticePairs.sup x x') (⟨h_loc_2816 x hx, h_loc_2816 x' hx'⟩ : x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) ∧ x'.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (BoundedLatticePairs.inf x x') (⟨h_loc_2816 x hx, h_loc_2816 x' hx'⟩ : x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) ∧ x'.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m)) hw
  have hs := L.configuration_mem_of_cases v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((matrix_list_prod_bound x : ℝ) + (matrix_list_prod_bound x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
