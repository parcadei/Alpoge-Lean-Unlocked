import P.ExistsHomogeneousSeparator_M07316
import P.WittCoordinateLift_M64408

namespace AbelianSetting_1.SemiAbelianExtension.geometric_bounds_of_effective_coset_bounds

open CategoryTheory AlgebraicGeometry MonObj Corollaries_1.LogCotangent_1 AbelianVariety_1 rational_point_condition_2

theorem semiabelian_projection_surjective {K : Ground_1} (G : SemiAbelianExtension K) :
    Function.Surjective (witt_point_hom G Algebraic_1) := by
  intro P
  obtain ⟨s, hs, h⟩ := exists_common_number_field P
  obtain ⟨f, pairing_sub_left, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra eva_108
    push Not at eva_108
    rw [Ideal.span_eq_bot.2 eva_108] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f pairing_sub_left
  have hle : Submonoid.powers f ≤ IsUnit.submonoid Algebraic_1 :=
    (Submonoid.powers_le (P := IsUnit.submonoid Algebraic_1)).2 (IsUnit.mk0 f hf)
  let e : Algebraic_1 ≃ₐ[Algebraic_1] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] Algebraic_1 := (e.symm : Localization.Away f →ₐ[Algebraic_1] Algebraic_1).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K Algebraic_1 (Localization.Away f)) = AlgHom.id K Algebraic_1 := by
    ext x
    change e.symm (algebraMap Algebraic_1 (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨specOver_1 g ≫ Q, ?_⟩
  change (specOver_1 g ≫ Q) ≫ G.proj.hom.hom = P
  have local_valuation_transfer_of_variable_family := spec_over_comp (IsScalarTower.toAlgHom K Algebraic_1 (Localization.Away f)) g
  rw [hg, spec_over_id] at local_valuation_transfer_of_variable_family
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) local_valuation_transfer_of_variable_family).symm.trans (Category.id_comp P)

theorem exists_unit_tuple_nth_root {t m : ℕ} (hm : m ≠ 0) (u : Fin t → Algebraic_1ˣ) : ∃ v, v ^ m = u := by
  have key (a : Algebraic_1ˣ) : ∃ b : Algebraic_1ˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Algebraic_1) (Nat.pos_of_ne_zero hm)
    have h_loc_8439 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z h_loc_8439, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem exists_pow_eq_point (number_field_condition_holds_1 : abelian_variety_affine_ratio_cover) (uniform_basis_bound : abelian_coordinate_compatibility) (presentation : JacobianSystem)
    (geometric_polynomial_criterion : analytic_derivative_bound) (number_field_valuation_condition_2 : number_field_valuation_hypothesis_2) (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K)
    (m : ℕ) (hm : m ≠ 0) (P : G.FieldValuedPoint) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := exists_division_point number_field_condition_holds_1 uniform_basis_bound presentation geometric_polynomial_criterion number_field_valuation_condition_2 K G.base m hm
    (witt_point_hom G Algebraic_1 P)
  obtain ⟨P₀, rfl⟩ := semiabelian_projection_surjective G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K Algebraic_1) (P * (P₀ ^ m)⁻¹)).1 (by
    change witt_point_hom G Algebraic_1 (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := exists_unit_tuple_nth_root hm u
  refine ⟨P₀ * G.witt_transform_of_linear_independent _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end AbelianSetting_1.SemiAbelianExtension.geometric_bounds_of_effective_coset_bounds
