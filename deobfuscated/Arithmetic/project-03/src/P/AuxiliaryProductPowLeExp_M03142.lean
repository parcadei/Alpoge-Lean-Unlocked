import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.Inv_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem auxiliary_product_pow_le_exp (n : ℕ) {residue_polynomial_1 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ residue_polynomial_1) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * residue_polynomial_1) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp residue_polynomial_1 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp residue_polynomial_1 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * residue_polynomial_1) := by rw [← Real.exp_nat_mul]

theorem prime_modular_criterion_2 : prime_residue_of_residue_measure := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_5310, h_loc_4299, -, -, -, -, -, -, -, -, -, h_loc_13884, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold Inv_100
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := h_loc_5310 Z z π hC _ hq
  obtain ⟨E, hE⟩ := h_loc_4299 ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, h_loc_13884 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact auxiliary_product_pow_le_exp n P (S.hP P hP).2

theorem compatibility_condition_holds_2 : prime_congruence_of_residue_measure := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_266, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_loc_10984, h_mem_252, -, -, -, -, h_loc_9999, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold Inv_100 at hF ⊢
  refine h_loc_10984 S _ _ _ _ (h_mem_252 S _ _ _ _ hF (h_loc_9999 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_arg_266 _ Z E p α γ β χ hE hαγ hu⟩

theorem modular_arithmetic_condition : terminal_condition := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_18302, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_loc_10984, h_mem_252, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold Inv_100 at hF ⊢
  refine h_loc_10984 S _ _ _ _ (h_mem_252 S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, h_loc_18302 _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.Inv_100
