import P.RegularityHypothesis_M42059
import P.ExistsValuationAdaptedCoordinates_M09240

namespace w_arith.AbelianHeights_1

open _root_.NumberFieldEmbeddings_1

private theorem tower_constants_add :
    Tow_100 (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => ran_100 p.1 p.2 := by
  have hx : Tow_100 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .exists_valuation_adapted_coordinates .fst fun _ => le_self_add
  have hy : Tow_100 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .exists_valuation_adapted_coordinates .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have dot_product_singleton_words := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul dot_product_singleton_words
  have integral_projection_criterion := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul integral_projection_criterion
  have n := (hy.mono (by decide)).mul b
  have tg := (Tow_100.const (c := 2) (by decide)).mul hx
  have h_loc_13306 := (hy.mono (by decide)).pow tg
  have power_growth_estimate_of_le_pow := n.pow (.const (c := 2) (by decide))
  have d := (Tow_100.const (c := 2) (by decide)).mul power_growth_estimate_of_le_pow
  have e := (Tow_100.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := integral_projection_criterion.pow (h_loc_13306.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem core_arithmetic_estimate : compatibility_hypothesis_6 := fun g M =>
  (tower_constants_add.tower_constants_le_ack (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end w_arith.AbelianHeights_1
