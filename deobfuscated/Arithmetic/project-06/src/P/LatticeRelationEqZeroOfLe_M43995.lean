import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem lattice_relation_eq_zero_of_le {𝔏 : Type} [Lattice 𝔏] [Con_101 𝔏] {a b : 𝔏} (hab : a ≤ b) : Con_101.rel a b = 0 := by
  simp [Con_101.rel, inf_eq_left.mpr hab]

theorem finite_list_condition_of_enumeration : finite_list_condition_of_partition_and_support := by
  unfold finite_list_condition_of_partition_and_support lattice_rule_evaluation_bound
  intro h_loc_4259 h_loc_10714 h_loc_852 _ h_arg_471 hRS hW h_arg_13459 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aeval_mem_span_of_quotient_span := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_arg_10815⟩ := hRS T hH.wf r hr
  obtain ⟨h_loc_8850, h_arg_4129⟩ := h_arg_10815 f hf
  have h_le_5327 : matrix_list_prod_bound f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have h_loc_9764 := h_loc_852 T s m hH f.P h_loc_8850
  have h_loc_17483 := h_loc_852 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨h_arg_4129, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have log_height_le_of_size_bound : matrix_list_prod_bound (up T s false f.P) + matrix_list_prod_bound (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := h_arg_471 T s m hH false f.P
    have h2 := h_arg_471 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : matrix_list_prod_bound (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ)) : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * matrix_list_prod_bound f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h_le_5327.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * matrix_list_prod_bound f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.reindexed_sum_triangle r hr f hf S (P ⊓ O) K
  have e2 := L.reindexed_sum_le_depth_mul_rel r hr f hf (P ⊓ O) K
  have h_le_263 : P ⊓ O ≤ K := (h_arg_13459 T s L.val r).2 f hf
  rw [lattice_relation_eq_zero_of_le h_le_263, mul_zero] at e2
  have spe_100 := L.inf_le_add r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have finite_prime_condition_of_max_valuation_diff := L.reindexed_sum_triangle r hr f hf S aeval_mem_span_of_quotient_span O
  have integral_polynomial_hypothesis_of_aux_conditions := L.reindexed_sum_le_depth_mul_rel r hr f hf S P
  have eval_zero_combination_eq_sq := L.reindexed_sum_le_depth_mul_rel r hr f hf S aeval_mem_span_of_quotient_span
  have h_loc_14860 := h_loc_10714 T s m dp w ε L hH hε hw r hr f hf
  have differential_control_of_integrality := h_loc_4259 T s m dp w ε L hε none _ _ h_loc_9764 h_loc_17483 log_height_le_of_size_bound
  change L.reindex_sigma_of_admissible r f S (P ⊓ O) ≤ L.reindex_sigma_of_admissible r f S P + L.reindex_sigma_of_admissible r f S O + L.io P O at spe_100
  change L.io P O ≤ 3 * w * ε at differential_control_of_integrality
  change L.reindex_sigma_of_admissible r f S K ≤ c * (Con_101.rel S P + Con_101.rel S aeval_mem_span_of_quotient_span) + 10 * w * ε
  rw [mul_add]
  linarith

end w_arith.E.PrimeListAlgorithms
