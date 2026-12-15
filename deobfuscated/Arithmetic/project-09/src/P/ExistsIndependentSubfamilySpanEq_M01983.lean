import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
open Height

namespace log_height_le_sum_coordinates

def exists_independent_subfamily_span_eq {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem indicator_product_eq_coordinate {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (exists_independent_subfamily_span_eq u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [exists_independent_subfamily_span_eq]
  · intro t _ ht
    simp [exists_independent_subfamily_span_eq, ht]
  · simp

end log_height_le_sum_coordinates

open log_height_le_sum_coordinates in
theorem log_height_le_sum_coordinates_1 : log_height_le_sum_coordinates := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ exists_independent_subfamily_span_eq := by
    funext u
    exact (indicator_product_eq_coordinate z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ exists_independent_subfamily_span_eq) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
