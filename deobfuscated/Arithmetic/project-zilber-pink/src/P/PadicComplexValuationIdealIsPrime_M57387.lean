module
public import P.NonemptyBlowupComparison_M90683
public import P.SubspaceIndependentOfDecidableEq_M94945

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem padic_complex_valuation_ideal_is_prime (p : PadicComplexValuation L) : p.1.pol_102.IsPrime := RingHom.ker_isPrime p.1.ι

def prime_ideal_approximation {P : Nat.Primes} (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_prime_20 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.PrimeIdealApproximation P 𝔓 :=
  (PrimeIdealApproximation.nonempty_blowup_comparison h hP 𝔓 h_prime_20).some

def padic_prime_witness (p : PadicComplexValuation L) : h.PrimeIdealApproximation p.1.P p.1.pol_102 :=
  haveI := padic_complex_valuation_ideal_is_prime p
  h.prime_ideal_approximation p.2 p.1.pol_102 (prime_mem_ker p.1.ι)

def valuation_prime_model (p : PadicComplexValuation L) : PrimeIdealModel L (𝓞 L) h.W.M p.1.P p.1.pol_102 :=
  h.pri_103 p (h.padic_prime_witness p).prime_ideal_data (h.padic_prime_witness p).ε (h.padic_prime_witness p).hε (h.padic_prime_witness p).congruent_one_pow (h.padic_prime_witness p).hε0 (h.padic_prime_witness p).hu
    (h.padic_prime_witness p).hu' (h.padic_prime_witness p).hcard

def valuation_graded_system (p : PadicComplexValuation L) : GradedCoefficientSystem (h.valuation_prime_model p) p.1.ι (h.A.res p.1.P).M :=
  h.prime_local_projector p (h.padic_prime_witness p).prime_ideal_data (h.padic_prime_witness p).ε (h.padic_prime_witness p).hε (h.padic_prime_witness p).congruent_one_pow (h.padic_prime_witness p).hε0 (h.padic_prime_witness p).hu
    (h.padic_prime_witness p).hu' (h.padic_prime_witness p).hcard

end Ext

end com_125.Field
