module
public import P.Specialise_M96793

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1

theorem dyadic_derivation_smul_iff {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.dyadic_derivation_condition (c • z) ↔ ω.dyadic_derivation_condition z := by
  have eva_108 : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_loc_12721 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold HomogeneousMatrixFamily.dyadic_derivation_condition
  simp_rw [eva_108, h_loc_12721]

end Corollaries_1.GeneratedCotangent_1
