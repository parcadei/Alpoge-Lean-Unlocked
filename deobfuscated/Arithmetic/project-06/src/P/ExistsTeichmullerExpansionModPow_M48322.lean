import P.SubmodulePreorder_M78562

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def exists_teichmuller_expansion_mod_pow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : witt_vector_ring p), ∃ t : ℕ → padic_matrix_set_transform p,
  (p : witt_vector_ring p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c)

end w_arith.AllDegreesForm_1.ExactFibreBounds
