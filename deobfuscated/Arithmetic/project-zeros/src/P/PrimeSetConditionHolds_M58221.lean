module

public import P.ExistsTeichmullerExpansionModPow_M89365
public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem prime_set_condition_holds : exists_teichmuller_expansion_mod_pow := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
