import P.PrimitiveRootIffExistsEmbedding_M07807
import P.ExistsComputableAlgebraicPresentation_M81293
import P.ExistsMeasurableBoundedEnclosure_M11340

namespace NumberFieldEmbeddings_1

open Eff_100 Polynomial ind_102.val_166

attribute [local irreducible] Computable

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic]

theorem computable_polynomial_predicate : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100) × ℕ) × ℕ =>
    integral_weight_bound x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold integral_weight_bound polynomial_complexity_bound stage_size_1 stage_degree
  exact computable_pred_eq (by fun_prop) (by fun_prop)

theorem exists_admissible_divisible_levels : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List Alg_100) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ algebraic_coefficient_condition (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (relation_index_1 l) []).getD (relation_index_1 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := integral_polynomial_bound_implication
  obtain ⟨e, he⟩ := int_106.exists_computable_algebraic_presentation ComputableAlgebraicArithmetic.add ComputableAlgebraicArithmetic.mul
  obtain ⟨R, hR, mem⟩ := ind_102.PolynomialExtensions.exists_computable_algebraic_enumeration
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
  have some {P : ((ℕ × ℕ × ℕ) × List (List Alg_100)) × Alg_100 → Prop} (k : ComputablePred P) := computable_pred_exists_mem_list (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List Alg_100) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List Alg_100) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List Alg_100) => x.1.2.2 := by fun_prop
  refine (eventually_mono (computable_pred_eq c₂ (.const 0)).not (eventually_mono (pow_dvd_of_integral_evaluations (.const 8) c₁) (eventually_mono (pow_dvd_of_integral_evaluations c₁ c₂)
    (some (eventually_mono root (eventually_mono null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun h_loc_9582 =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ h_loc_9582 hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end NumberFieldEmbeddings_1
