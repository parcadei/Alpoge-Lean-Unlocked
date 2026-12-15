module

public import P.SmallRangeSequence_M77340
public import P.ExtendedBlockSupportBound_M24249
import P.LogCardFinFun_M75964

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem finite_valuation_estimate_3 (F : Flat) {T : Inv_100 B Z W V X} {y : V → double_block_equiv} (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y)
    {D : FiniteFamilyData B} {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤ projective_residue_value F T y fun b => convexHull ℝ (D.block_position_set t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : FiniteIndexData_1 D (Fin N → Z) (Fin N → W), t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic N) ≠ 0 ∧
      (∀ i, κ * N * D.component_weight i ≤ t.etale_solution_of_coarsening i) ∧
      ∑ b, t.prime_measure_scale_estimate b + N * (e₀ - ε') ≤ F.val (is_term_eval_section (t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic N)) (D.extend_block_coordinates y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, eva_108, hs, wed_100⟩ := FiniteProduct_1.uniform_valuation_estimate_1 F (FiniteProduct_1.span_power_bound_ne_zero h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (projective_residue_value_le F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := FiniteProduct_1.exists_tensor_factorization t (S := (T.exists_uniform_valuation_bound_of_is_algebraic q).exists_uniform_valuation_bound_of_is_algebraic n) (T := T.exists_uniform_valuation_bound_of_is_algebraic (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (FiniteProduct_1.span_power_reindex T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.local_factor_congruence eva_108, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (wed_100.trans (F.toMonotoneTensorFunctional.exists_residue_specialization hres _))
    simp only [h1]
    push_cast
    ring

end Ari_102.FiniteConfigurations
