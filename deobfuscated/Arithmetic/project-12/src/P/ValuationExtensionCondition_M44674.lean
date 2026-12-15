import P.ValuationOperatorBounds_M03121

noncomputable section
namespace w_arith.LevelSeven_1.Field
open NumberField IsDedekindDomain ValueGroupArithmetic

def valuation_extension_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | system_label_condition s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def finite_exceptional_height_one_valuations : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ system_label_condition s ∧ (field_tower_principle_1 fun j => algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite

def number_field_finiteness_condition_1 : Prop := ∀ A, polynomial_bound_spec_2 A → finite_exceptional_height_one_valuations
def ring_of_integers_condition : Prop := ∀ e C G G' A, four_term_bounds e C G G' A → finite_exceptional_height_one_valuations → valuation_extension_condition_2

end w_arith.LevelSeven_1.Field
