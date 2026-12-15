module

public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102

def dense_rational_place_system_condition_1 (A : DenseRationalPlaceSystem) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.exi_111 ((A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S) ⊓ (A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S')) =
      Fin_101.eta_100 (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end com_125
