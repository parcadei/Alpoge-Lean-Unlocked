module
public import P.MapInvOfMem_M70993
public import P.DerivationMvPolynomialAeval_M61376
import P.AevalSmulOfHomogeneous_M19194

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace PointedFieldExtension
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)

private theorem derivation_tangent {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    w_arith.AmpleCotangent_1.Tangent_1 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.coordinate_ne_zero_3, fun i => ⟨hρ i, ?_⟩⟩
  rw [← derivation_mv_polynomial_aeval, hρ i, map_zero]

private theorem radial_tangent_of_homogeneous {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (exists_weighted_homogeneous_monic_relation : ∀ i, (ρ i).IsHomogeneous (deg i)) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) :
    w_arith.AmpleCotangent_1.Tangent_1 ρ Z.ξ Z.ξ := by
  refine ⟨Z.coordinate_ne_zero_3, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (exists_weighted_homogeneous_monic_relation i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

theorem homogeneous_relation_derivation_identity {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : HomogeneousMatrixFamily ρ) (int_109 : ∀ i, aeval Z.ξ (ρ i) = 0)
    (a : Fin ω.g) (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.gram_form_eq_quadratic_of_sum ω a δ = ∑ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.derivation_tangent int_109 δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.exists_index_of_distinct_coordinates Z.K Z.ξ Z.ξ (Z.radial_tangent_of_homogeneous hρ int_109)).mpr ⟨1, by simp⟩ a b
  have hc : ∀ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) =
      aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M := by
    intro l
    rw [eq_div_iff (pow_ne_zero _ hb), mul_comm,
      ← (ω.homogeneous a b l).aeval_smul_of_homogeneous]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  have key : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  simp_rw [hc]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end PointedFieldExtension

end Corollaries_1.GeneratedCotangent_1
