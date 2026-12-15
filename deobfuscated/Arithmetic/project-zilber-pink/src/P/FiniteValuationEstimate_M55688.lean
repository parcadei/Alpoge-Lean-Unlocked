module

public import P.SmallRangeSequence_M77340
public import P.ExtendedBlockSupportBound_M24249
import P.LogCardFinFun_M75964
import P.SiegelPowNeZero_M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem finite_valuation_estimate_3 (F : Flat) {T : Inv_100 B Z W V X} {y : V → double_block_equiv} (h0 : T ≠ 0)
    (hy : 0 < Flat.half_support_integral y) {D : FiniteFamilyData B} {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀) (hγ : 0 < γ₀)
    (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤
        projective_residue_value F T y fun b => convexHull ℝ (D.block_position_set t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : FiniteIndexData_1 D (Fin N → Z) (Fin N → W), t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic N) ≠ 0 ∧
      (∀ i, κ * N * D.component_weight i ≤ t.etale_solution_of_coarsening i) ∧
      ∑ b, t.prime_measure_scale_estimate b + N * (e₀ - ε') ≤
        F.val (is_term_eval_section (t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic N)) (D.extend_block_coordinates y)) := by
  obtain ⟨n, hn, t, hact, exists_bounded_automorphy_factor_1, com_102⟩ := FiniteProduct_1.uniform_valuation_estimate_1 F (T := T.exists_uniform_valuation_bound_of_is_algebraic q)
    (FiniteCounting_1.siegel_pow_ne_zero h0 q) hy hD hγ hR (κ := q * κ) (e₀ := q * e₀)
    (mul_nonneg q.cast_nonneg hκ) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [FiniteProduct_1.tensor_functional_bound_1]
      linarith [mul_le_mul_of_nonneg_left
        ((h (fun j => t j) fun j => (t j).2).trans (projective_residue_value_le F hA)) q.cast_nonneg])
    (mul_pos (Nat.cast_pos.2 hq) hε')
  obtain ⟨t', h_loc_21394, h_le_5782, hres⟩ := FiniteProduct_1.exists_tensor_factorization t
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => FiniteProduct_1.span_power_reindex T n q z w x
  refine ⟨n * q, Nat.mul_pos hn hq, dvd_mul_left q n, t', BasedComparisonFamily.local_factor_congruence hres hact,
    fun i => by rw [h_le_5782]; push_cast; linarith [exists_bounded_automorphy_factor_1 i], ?_⟩
  simp only [h_loc_21394]
  push_cast
  linarith [F.toMonotoneTensorFunctional.exists_residue_specialization hres (D.extend_block_coordinates y)]

end Ari_102.FiniteConfigurations
