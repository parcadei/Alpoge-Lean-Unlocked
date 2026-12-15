module

public import P.SubmodulePreorder_M44948
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def exists_teichmuller_expansion_mod_pow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : witt_vector_ring p), ∃ t : ℕ → padic_matrix_set_transform p,
  (p : witt_vector_ring p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
