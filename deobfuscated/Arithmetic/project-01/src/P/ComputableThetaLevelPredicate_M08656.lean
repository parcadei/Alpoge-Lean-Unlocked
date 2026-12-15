import P.ExistsLatticeMatrixBasis_M90278
import P.ComputablePolynomialPredicate_M37635
import P.MemSpanIffOrthogonal_M38616
import P.ComputablePredLiftIsMultiple_M96297

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 ind_102.val_166 IntermediateField polynomial_degree_condition

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → Alg_100}
  {C : α → List ℕ} {W V F : α → List (List Alg_100)} {ν O : α → List Alg_100}

attribute [local irreducible] Computable in
private theorem computable_theta_level_predicate : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      relation_witness_matrix_condition z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (relation_index_1 l) []).getD (relation_index_1 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := exists_computable_theta_bounds
  obtain ⟨e, he⟩ := int_106.exists_computable_algebraic_presentation ComputableAlgebraicArithmetic.add ComputableAlgebraicArithmetic.mul
  let y (x : (ℕ × ℕ × ℕ) × List (List Alg_100)) : List Alg_100 := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (polynomial_complexity_bound (x.1.2.1 * x.1.2.2) x.1.1 (stage_size_1 x.1.2.2 x.1.1 j) (stage_degree x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y polynomial_complexity_bound stage_size_1 stage_degree
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    eventually_mono (computable_pred_eq (by fun_prop) (.const 1)) (computable_pred_forall_mem_list (computable_pred_imp (computable_pred_eq (by fun_prop) (.const 1)) (computable_pred_eq .snd (.const 0))) (by fun_prop))
  have null := comp_pow_eq_pow_comp (automorphic_forms_1.block_normal_form_witness he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          integral_weight_bound x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine computable_pred_forall_mem_list ?_ (by fun_prop)
    refine computable_pred_forall_mem_list ?_ (by fun_prop)
    exact computable_polynomial_predicate
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 => x.1.1.2.2 := by fun_prop
  refine (eventually_mono (computable_pred_eq c₂ (.const 0)).not (eventually_mono (pow_dvd_of_integral_evaluations (.const 8) c₁) (eventually_mono (pow_dvd_of_integral_evaluations c₁ c₂) (eventually_mono root (eventually_mono null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun h_loc_9582 => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ h_loc_9582 hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := primitive_root_iff_exists_embedding.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := primitive_root_iff_exists_embedding.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem computable_theta_table_predicate (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (theta_table_of_lists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).InvariantPairApproximation (β a) (q a) (d a) := by
  have x := computable_pred_forall_mem (computable_pred_imp (computable_pred_lift_is_multiple (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (eval_pair_mem_of_variables_mem .snd (hC.comp .fst))) (computable_power_square_range hg hk)
  refine (eventually_mono (pow_dvd_of_integral_evaluations (mul (mul hq hq) (counting_profile_condition_factorial hd)) hk) (eventually_mono x (comp_pow_eq_pow_comp computable_theta_level_predicate
    (exi_114 (exi_114 (exi_114 hg (exi_114 (mul (const 16) hk) (computable_extension_degree_bound_1 hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← polarized_period_transport]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [extension_degree_bound, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [extension_degree_bound, polynomial_level_bound, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end NumberFieldEmbeddings_1
