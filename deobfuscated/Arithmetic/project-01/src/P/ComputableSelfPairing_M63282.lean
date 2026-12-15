import P.AnalyticDomainDataComputability_M21782

namespace w_arith.D

section
variable {α : Type} [Primcodable α]

theorem computable_self_pairing {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => self_pairing_eq_one_of_not_isomorphic (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (computable_const_nat 1)
  have hT : Computable fun x => cross_ratios_in_subfield (a x) (N x) := by
    unfold cross_ratios_in_subfield
    exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) ha) (cartier_operator_pow_sub_pow hN (computable_const_nat 2))
  have form_nonneg_of_mem : Computable fun x => degree_sum_le_cubic_bound (a x) (N x) := by
    unfold degree_sum_le_cubic_bound
    exact add_residue_representatives (coeff_mul_sub_extremes_mem hT (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) (computable_const_nat 2))) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) ha) hN1)
  have hP : Computable fun x => polynomial_degree_bound_1 (a x) (N x) := by
    unfold polynomial_degree_bound_1
    exact add_residue_representatives (add_residue_representatives form_nonneg_of_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow ha (computable_const_nat 2))) (cartier_operator_pow_sub_pow hN (computable_const_nat 4)))) (computable_const_nat 5)
  unfold self_pairing_eq_one_of_not_isomorphic
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives hd (computable_const_nat 1))) hP

theorem computable_block_bound {B blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable blockSize_1)
    (h_ne_zero_817 : Computable (fun q : ℕ × ℕ × ℕ => continuous_dbar_norm_sq_sum q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => AnalyticDomainData B blockSize_1 continuous_dbar_norm_sq_sum (a x) (N x) (d x) := by
  have hs : Computable fun x => blockSize_1 (self_pairing_eq_one_of_not_isomorphic (a x) (N x) (d x)) := hO.comp (computable_self_pairing ha hN hd)
  have hb : Computable fun x => B (blockSize_1 (self_pairing_eq_one_of_not_isomorphic (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => continuous_dbar_norm_sq_sum (a x) (N x) (d x) := h_ne_zero_817.comp (ha.pair (hN.pair hd))
  unfold AnalyticDomainData
  exact coeff_mul_sub_extremes_mem hc (add_residue_representatives (add_residue_representatives hb (coeff_mul_sub_extremes_mem (add_residue_representatives hb (computable_const_nat 1)) hs)) (computable_const_nat 1))

end

theorem computability_criterion_5 : analytic_domain_data_computability := fun _ _ _ hB hO h_ne_zero_817 =>
  computable_block_bound hB hO h_ne_zero_817 Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end w_arith.D
