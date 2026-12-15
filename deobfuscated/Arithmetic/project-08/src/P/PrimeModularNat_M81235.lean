import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem ValuedLatticeRealization.relative_degree_nonpositive_of_le (L : ValuedLatticeRealization T s m dp w ε) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules)
    {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.reindex_sigma_of_admissible r f S S' ≤ 0 := by
  have h0 : Con_101.rel S S' = 0 := by simp [Con_101.rel, inf_eq_left.mpr h]
  simpa [h0] using L.reindexed_sum_le_depth_mul_rel r hr f hf S S'

theorem prime_modular_nat : finite_list_extension_condition := by
  intro h_loc_4259 _ h_arg_10383 h_loc_5159 h_arg_471 h_arg_14346 h_arg_8532 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.index_mem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have h_le_321 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : BoundedLatticePairs (EtaleSolution T) := G.RationalUltrascale.M T.dep s (V := WittCoordinateLift T)
  set O : BoundedLatticePairs (EtaleSolution T) := G.RationalUltrascale.Pol_101 T.dep s (V := WittCoordinateLift T)
  set Y : BoundedLatticePairs (EtaleSolution T) := .atom (G.RationalUltrascale.mab_100 T.dep s ((r.z, true) : WittCoordinateLift T) {f.ϖ} r.θ)
  set Y' : BoundedLatticePairs (EtaleSolution T) := .atom (G.RationalUltrascale.mab_100 T.dep s (0 : WittCoordinateLift T) {f.ϖ} (f.g + r.θ))
  have h_le_1240 : ((M ⊓ Y) ⊔ O).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T (some r.z) a) :=
    h_arg_10383 T s m hH r.z {f.ϖ} r.θ ((h_arg_8532 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have h_loc_7295 : ((M ⊓ Y') ⊔ O).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T none a) :=
    h_loc_5159 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((h_arg_14346 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : matrix_list_prod_bound (M ⊓ Y) + matrix_list_prod_bound O ≤ w := by
    have h : matrix_list_prod_bound (M ⊓ Y) + matrix_list_prod_bound O ≤ 7 * m ^ 2 * 1 := h_arg_471 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have scheme_over_field : matrix_list_prod_bound M + matrix_list_prod_bound Y' ≤ w := by
    have h : matrix_list_prod_bound M + matrix_list_prod_bound Y' + matrix_list_prod_bound O ≤ 7 * m ^ 2 * 1 :=
      h_arg_471 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have card_order_ideal_le := h_loc_4259 T s m dp w ε L hε (some r.z) (M ⊓ Y) O h_le_1240.1 h_le_1240.2 sZ
  have card_order_ideal_pair_le := h_loc_4259 T s m dp w ε L hε none M Y' h_loc_7295.1.1 h_loc_7295.1.2 scheme_over_field
  have con : L.reindex_sigma_of_admissible r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.sup_le_add r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.inf_le_add r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have pairing_submodule_inclusion := L.reindexed_sum_triangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have conjugate_lower_left_eq_zero := L.reindexed_sum_triangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.relative_degree_nonpositive_of_le hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.relative_degree_nonpositive_of_le hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.relative_degree_nonpositive_of_le hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.relative_degree_nonpositive_of_le hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_sup] at card_order_ideal_le card_order_ideal_pair_le split meet
  have h_le_7083 : ε ≤ w * ε := by nlinarith
  show L.reindex_sigma_of_admissible r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end w_arith.E.PrimeListAlgorithms
