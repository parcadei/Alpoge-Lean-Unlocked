module
public import P.PeriodUniformization_M74610

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field.Quantitative_1.GaloisMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field com_125.Field.Quantitative_1

def coordinate_lift_mul_vec (N : ℕ) {σ : Type} (Alg_100 : σ → ℕ) : Option σ → ℕ := fun α => α.elim N Alg_100

instance coordinate_lift_ne_zero (N : ℕ) [NeZero N] {σ : Type} (Alg_100 : σ → ℕ) [∀ γ, NeZero (Alg_100 γ)] (α : Option σ) :
    NeZero (coordinate_lift_mul_vec N Alg_100 α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (Alg_100 γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)

def complex_vector_action (v : ℤ) : characteristic_locus → mem_of_coordinate_extension w.D N :=
  w.galois_translate 1 integer_index_set.X fun o => (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o

def coefficient_family_condition_1 (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), characteristic_locus → mem_of_coordinate_extension w.D (coordinate_lift_mul_vec N Alg_100 α) := fun α =>
  Option.rec (motive := fun α => characteristic_locus → mem_of_coordinate_extension w.D (coordinate_lift_mul_vec N Alg_100 α)) (complex_vector_action integer_index_set v) (fun γ => integer_index_set.U γ) α

def shift_galois_coordinates {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr integer_index_set.j), i.2) o) fun _ => E i o

end com_125.Field.Quantitative_1.GaloisMeasures_2
