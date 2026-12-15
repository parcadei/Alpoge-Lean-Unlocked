import P.PrimeSubmoduleBound_M80970
import P.FgAdjoinAndIsTranscendenceBasis_M81492

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm
open Ari_102.Pri_101 (sig)
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

namespace PolynomialSpecialization_12

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def exists_valuation_adapted_coordinates : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
  ![exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r),
    exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.loc_100 ^ r * aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r)]

end PolynomialSpecialization_12
open PolynomialSpecialization_12

end w_arith.A
