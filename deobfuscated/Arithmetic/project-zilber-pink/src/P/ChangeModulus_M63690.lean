module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

def change_modulus_1 {q : ℕ} (Ω v : ℕ) (X : characteristic_locus → ZMod q) : characteristic_locus → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end com_125
