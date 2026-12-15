module
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem HomogeneousCoefficientSystem.dyadic_derivation_smul_iff (ω : HomogeneousCoefficientSystem ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.dyadic_derivation_condition (c • z) ↔ ω.dyadic_derivation_condition z := by
  have eva_108 : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_loc_12721 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold HomogeneousCoefficientSystem.dyadic_derivation_condition
  simp_rw [eva_108, h_loc_12721]

theorem HomogeneousCoefficientSystem.coordinate_height_smul (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.filtered_finite_place_log_norm_sum (c • z) = ω.filtered_finite_place_log_norm_sum z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have wed_100 : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left wed_100
  unfold HomogeneousCoefficientSystem.filtered_finite_place_log_norm_sum
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end Corollaries_1.LogCotangent_1
