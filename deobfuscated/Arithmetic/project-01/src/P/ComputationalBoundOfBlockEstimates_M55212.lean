import P.AnalyticDomainDataComputability_M21782

namespace w_arith.D

theorem computational_bound_of_block_estimates {B blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hE : analytic_domain_data_computability) (coordinate_transform : Computable B)
    (h_mem_1919 : Computable blockSize_1) (cc : Computable fun q : ℕ × ℕ × ℕ => continuous_dbar_norm_sq_sum q.1 q.2.1 q.2.2) (hB : polynomial_bound_condition B)
    (hO : block_size_condition blockSize_1) (hF : uniform_triple_bound_condition continuous_dbar_norm_sq_sum) (hA : witt_polynomial_nonvanishing_condition) (hP : analytic_domain_condition_1) : effective_mordell_sharp :=
  ⟨AnalyticDomainData B blockSize_1 continuous_dbar_norm_sq_sum, hE B blockSize_1 continuous_dbar_norm_sq_sum coordinate_transform h_mem_1919 cc, independent_sum_pair_of_curve_bounds hB hO hF hA hP⟩

end w_arith.D
