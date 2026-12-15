import P.ExistsComputableThetaLevel_M07047
import P.ExistsUniformAdjointResidualBound_M84161

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition

def modular_measure_bound_1 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ),
  CharZeroCoordinateData Z z π → ∀ e : τ ↪ σ, CharZeroCoordinateData (Z ∘ e) (z ∘ e) π

def residue_distribution_hypothesis : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ),
  CharZeroCoordinateData Z z π → ∀ α, Sized_1 (Z α) (z α) π

def modular_measure_compatibility : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ),
  CharZeroCoordinateData Z z π → ∀ g : configuration_permutation_subgroup, CharZeroCoordinateData (permute_configuration g Z) z π

def residue_measure_normalization : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (z : σ → ℝ) (π π' : ℝ),
  CharZeroCoordinateData Z z π → (∀ α, Loc (Z' α)) → uniform_polynomial_criterion Z Z' π' → CharZeroCoordinateData Z' z (π + π')

def uniform_polynomial_criterion_comp : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (π : ℝ), uniform_polynomial_criterion Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, uniform_polynomial_criterion (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def residue_measure_condition_12 : Prop := ∀ (X : augmented_index_sum) (x π : ℝ), Sized_1 X x π → thi_100 (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def residue_measure_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ), CharZeroCoordinateData Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    CharZeroCoordinateData (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def residue_measure_condition_8 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset prime_measure_index) (w : τ → ℝ),
  ∃ (V : τ → augmented_index_sum) (I' : Finset prime_measure_index), Disjoint I I' ∧ DisjointConjugateSupports V w I'

def residue_distribution_condition : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → augmented_index_sum) (w N : τ → ℝ) (I I' : Finset prime_measure_index),
  DisjointConjugateSupports V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set prime_measure_index)) → (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) →
  CharZeroCoordinateData Z z π → (∀ β, 0 ≤ N β) → thi_100 (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  CharZeroCoordinateData (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def residue_measure_condition_6 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → augmented_index_sum) (V V' : τ → augmented_index_sum) (w : τ → ℝ)
  (I I' K K' : Finset prime_measure_index),
  DisjointConjugateSupports V w I' → DisjointConjugateSupports V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) →
  (∀ α, DependsOn (Z' α) (K : Set prime_measure_index)) → exists_computable_theta_level Z = exists_computable_theta_level Z' → exists_computable_theta_level (Sum.elim Z V) = exists_computable_theta_level (Sum.elim Z' V')

def residue_mass_condition_2 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (I : Finset prime_measure_index) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) → (∀ α, DependsOn (Z' α) (I : Set prime_measure_index)) → valuation_bound_weighted_family (exists_computable_theta_level Z) (exists_computable_theta_level Z') ≤ π →
  ∃ g : configuration_permutation_subgroup, Renaming g.1 I ∧ uniform_polynomial_criterion (permute_configuration g Z) Z' π

def residue_filtration_condition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → valuation_bound_weighted_family (exists_computable_theta_level Z) (exists_computable_theta_level Z') ≤ π → ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) Z' π

def residue_action_condition_3 : Prop := ∀ (X : augmented_index_sum) (x π : ℝ), Sized_1 X x π → 0 ≤ x →
  ∃ g : configuration_permutation_subgroup, thi_100 (fun ω => prime_power_lift_condition_reindex g (PrimeLocalAnalysis.sized_of_auxiliary_bounds x 0) ω ≠ X ω) ≤ π

def residue_measure_bound : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ), CharZeroCoordinateData Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → BasedComparisonFamily Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def residue_measure_concentration_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (π : ℝ),
  (∀ α, Loc (Z α)) → BasedComparisonFamily Z (fun _ => q) π → ∃ E, modular_observable_condition q Z E π

def residue_bound_condition : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (I K : Finset prime_measure_index) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) → BasedComparisonFamily Z (fun _ => q) π →
  ∃ (E : σ → characteristic_locus → ZMod q) (I' : Finset prime_measure_index), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set prime_measure_index) ∪ I')) ∧ modular_observable_condition q Z E π

def modular_observable_transfer_add_error : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q)
  (p π : ℝ), modular_observable_condition q Z E p → uniform_polynomial_criterion Z Z' π → modular_observable_condition q Z' E (p + π)

def measure_filtration_condition : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q) (p : ℝ),
  modular_observable_condition q Z E p → (∀ α, Loc (Z α)) → ∀ g : configuration_permutation_subgroup, modular_observable_condition q (permute_configuration g Z) (fun α => prime_power_lift_condition_reindex g (E α)) p

def modular_measure_condition_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q) (p : ℝ) (Y : τ → augmented_index_sum) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  modular_observable_condition q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  modular_observable_condition q Y (fun β ω => Φ (fun α => E α ω) β) p

def modular_observable_update_pair : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), modular_observable_condition q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  modular_observable_condition q (update_index_pair Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def residue_family_condition_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (E' : σ → characteristic_locus → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → modular_observable_condition q (update_index_pair Z α γ β χ) E' p →
  ∃ E, modular_observable_condition q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def residue_integral_condition : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (E E' : σ → characteristic_locus → ZMod q)
  (p p' : ℝ), modular_observable_condition q Z E p → modular_observable_condition q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  PrimeLocalAnalysis.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def modular_distribution_condition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (π : ℝ), uniform_polynomial_criterion Z Z' π → uniform_polynomial_criterion Z' Z π

def residue_comparison_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → augmented_index_sum) (π π' : ℝ), uniform_polynomial_criterion Z Z' π → uniform_polynomial_criterion Z' Z'' π' → uniform_polynomial_criterion Z Z'' (π + π')

def modular_measure_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q) (p p' : ℝ),
  modular_observable_condition q Z E p → p ≤ p' → modular_observable_condition q Z E p'

def residue_estimate_condition : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q) (p : ℝ), modular_observable_condition q Z E p → ∀ e : τ ↪ σ, modular_observable_condition q (Z ∘ e) (E ∘ e) p

def residue_average_condition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (π : ℝ) (g : configuration_permutation_subgroup),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → uniform_polynomial_criterion Z Z' π → uniform_polynomial_criterion (permute_configuration g Z) (permute_configuration g Z') π

def cyclic_measure_bound : Prop := ∀ {σ : Type} (g g' : configuration_permutation_subgroup) (Z : σ → augmented_index_sum), permute_configuration (g * g') Z = permute_configuration g (permute_configuration g' Z)

def char_zero_coordinate_data_mono : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π π' : ℝ), CharZeroCoordinateData Z z π → π ≤ π' → CharZeroCoordinateData Z z π'

def coordinate_data_update_pair : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ), CharZeroCoordinateData Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, CharZeroCoordinateData (update_index_pair Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def residue_measure_approximation_1 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → augmented_index_sum) (z : σ → ℝ) (π π' : ℝ),
  CharZeroCoordinateData Z z π → CharZeroCoordinateData Z' z π' → ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) Z' (π + π')

def residue_measure_condition_3 : Prop :=
  modular_measure_bound_1 ∧ residue_distribution_hypothesis ∧ modular_measure_compatibility ∧ residue_measure_normalization ∧ uniform_polynomial_criterion_comp ∧ residue_measure_condition_12 ∧ residue_measure_condition_1 ∧ residue_measure_condition_8 ∧ residue_distribution_condition ∧ residue_average_condition ∧ cyclic_measure_bound ∧
  residue_mass_condition_2 ∧ residue_filtration_condition ∧ residue_action_condition_3 ∧ residue_measure_bound ∧ residue_measure_concentration_1 ∧ residue_bound_condition ∧ modular_observable_transfer_add_error ∧ measure_filtration_condition ∧ modular_measure_condition_2 ∧ modular_observable_update_pair ∧
  residue_family_condition_3 ∧ residue_integral_condition ∧ modular_distribution_condition ∧ residue_comparison_condition_1 ∧ modular_measure_condition_1 ∧ residue_estimate_condition ∧ char_zero_coordinate_data_mono ∧ coordinate_data_update_pair ∧ residue_measure_approximation_1

end w_arith.E
