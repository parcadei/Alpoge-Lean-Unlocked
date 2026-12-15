import P.ReductionAndAtlasHypotheses_M18148

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1
namespace PolynomialChangeOfVariables_2
variable {σ : ValuativeRankOneBounds} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : CompatibleCoordinateModel σ A)

theorem transfer_derivation_bounds (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.eval_eq_zero_of_aeval_eq_zero_of_indep j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem field_range_le_of_ratios_generate (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.eval_eq_zero_of_aeval_eq_zero_of_indep j).field_range_le_of_ratios_generate φ β x i = P.field_range_le_of_ratios_generate (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem gram_form_eq_quadratic_of_sum (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.eval_eq_zero_of_aeval_eq_zero_of_indep j).gram_form_eq_quadratic_of_sum φ β x w = P.gram_form_eq_quadratic_of_sum (φ.comp j) β x w := by
  simp only [CompatibleCoordinateModel.gram_form_eq_quadratic_of_sum, CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : ReductionAndAtlasHypotheses) {N : ℕ} {J : Type} [Fintype J] (G : J → is_polynomial_map N A) (x : Fin N → K) :
    (power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep j G)) φ x ↔ power_series_evaluation_condition (gen G) (φ.comp j) x) ∧
      (power_series_evaluation_condition (gen G) (φ.comp j) x → tangent_1 (gen (eval_eq_zero_of_aeval_eq_zero_of_indep j G)) φ x = tangent_1 (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end PolynomialChangeOfVariables_2
open PolynomialChangeOfVariables_2

theorem matrix_condition_of_reduction : ReductionAndAtlasHypotheses → intermediate_valuation_compatibility_1 := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → is_polynomial_map σ.N' A), eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A' →+* ℂ) (eval_eq_zero_of_aeval_eq_zero_of_indep j H) = eval_eq_zero_of_aeval_eq_zero_of_indep (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.eval_eq_zero_of_aeval_eq_zero_of_indep j).eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A' →+* ℂ) = P.eval_eq_zero_of_aeval_eq_zero_of_indep (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, map_map]
  have spe_100 : ∀ a, (fun i => derive_coefficients (δ' a) (eval_eq_zero_of_aeval_eq_zero_of_indep j G' i)) = eval_eq_zero_of_aeval_eq_zero_of_indep j fun i => derive_coefficients (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, eval_eq_zero_of_aeval_eq_zero_of_indep, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have finite_prime_condition_of_max_valuation_diff : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), coordinate_condition_iterate ϑ δ' (eval_eq_zero_of_aeval_eq_zero_of_indep j G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep j) φ v = coordinate_condition_iterate ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [coordinate_condition_iterate, differentiable_on_fderiv_apply, e1, e2, spe_100]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, finite_prime_condition_of_max_valuation_diff,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [transfer_derivation_bounds, field_range_le_of_ratios_generate, gram_form_eq_quadratic_of_sum, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.homogeneous_system_of_integral_extension K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [gram_form_eq_quadratic_of_sum]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [finite_prime_condition_of_max_valuation_diff, finite_prime_condition_of_max_valuation_diff, e1, e2]
    exact this

end ProjectiveVarieties_1
