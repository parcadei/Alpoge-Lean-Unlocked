import P.CardWittHomsLeFinrank_M53931
import P.CardNonunitHomsLeNormVal_M23642
import P.ExistsWittHomsDiscrBound_M80429

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

theorem prime_condition_over_number_fields : number_field_prime_condition_20 := fun prime lift _ _ _ =>
  ⟨fun P s => card_witt_homs_le_finrank P s, fun P => exists_witt_homs_discr_bound lift P,
    fun P a s ha hs => card_nonunit_homs_le_norm_val prime P a s ha hs⟩

end w_arith.AllDegreesForm_1
