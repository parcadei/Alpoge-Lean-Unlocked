import P.ExistsIntegralRepresentative_M10496
import P.NumberFieldPolynomialBoundHolds_M93010

namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.V.is_adapted_family
open Fintype (card)

theorem arithmetic_polynomial_relation_holds : polynomial_condition_of_effective_lift := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg h_mem_990
  obtain ⟨⟨hmono, ten_101⟩, exists_strip_exp_power⟩ := hGG'
  have homogeneous_component_eq_self_1 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (ten_101 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => (Nat.le_add_right b 2).trans (homogeneous_component_eq_self_1 b)
  have h_le_7478 : g + 2 ≤ G g := homogeneous_component_eq_self_1 g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := ten_101 (G g)
    nlinarith
  have h_loc_18399 : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := ten_101 _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := exists_strip_exp_power g
  have con_105 : d ≤ g := by omega
  have h_loc_10879 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast h_le_7478
  refine ⟨(5 * G g) ^ 5, h_loc_18399, exists_integral_representative number_field_polynomial_bound_holds_6 hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast con_105
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono con_105
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end w_arith.V.EffectiveForm_1.FiniteIndexData
