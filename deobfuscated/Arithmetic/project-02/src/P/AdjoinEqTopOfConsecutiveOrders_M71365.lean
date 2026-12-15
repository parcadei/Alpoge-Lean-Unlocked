module
public import P.Specialise_M96793

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField MvPolynomial

namespace effective_coset_condition_1
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousMatrixFamily ρ} (h : effective_coset_condition_1 g θ ρ ω)
include h

theorem adjoin_eq_top_of_consecutive_orders : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem specialization_of_nonzero_coeff :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem succ_rank_le_genus : r + 1 ≤ g := h.2.2.2.1

theorem exists_filtration_index : ω.g ≤ g := h.2.2.2.2.2.1

theorem equation_complexity_bound : ∀ i, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧ specialise_1 θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem exists_bounded_coeff_lift : ∀ a b l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end effective_coset_condition_1

theorem tuple_height_weight_nonneg {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ tuple_height_weight z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end Corollaries_1.GeneratedCotangent_1
