import P.SharpMordellBoundHolds_M33438
import P.SharpMordellConjectureHolds_M14962
import P.LeJumpOfTwoIterateBounds_M41330
import P.HeightAckermannBoundsIffSharpMordell_M08516

namespace w_arith.SmoothCurve_1

theorem sharp_mordell_bound_ack_add_five : sharp_mordell_bound_condition fun s => ack 19 (s + 5) :=
  field_estimate_of_line_and_cover_bounds (G' := fun s => ack 19 (s + 5)) sharp_mordell_bound_holds weighted_level_hypotheses.field_compatibility (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((height_ackermann_bounds_iff_sharp_mordell s).1 n le F E P u f α S deg a b c).trans
      (combine_iterate_bounds S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((height_ackermann_bounds_iff_sharp_mordell s).2 g pos).2 n le).1

theorem ackermann_field_bound_1 : iterate_bound_condition fun s => ack 19 (s + 5) := field_bound_of_sharp_mordell sharp_mordell_conjecture_holds_2 sharp_mordell_bound_ack_add_five

end w_arith.SmoothCurve_1
