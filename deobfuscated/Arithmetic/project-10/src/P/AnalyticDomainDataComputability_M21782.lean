import P.AnalyticDomainData_M95459

namespace w_arith.D

def analytic_domain_data_computability : Prop :=
  ∀ (B blockSize_1 : ℕ → ℕ) (continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ), Computable B → Computable blockSize_1 →
    Computable (fun q : ℕ × ℕ × ℕ => continuous_dbar_norm_sq_sum q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => AnalyticDomainData B blockSize_1 continuous_dbar_norm_sq_sum q.1 q.2.1 q.2.2)

end w_arith.D
