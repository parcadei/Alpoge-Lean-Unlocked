import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.ResidueSet_2
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem core_existence_property : residue_class_of_residue_measure := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_266, h_arg_3876, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, hAnd, -, -, -, -, h_loc_21147, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T eva_108 hβ hT h_loc_9611
  have h_loc_9999 := h_loc_21147 S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine h_loc_13884 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_loc_9999) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' hle_121
    obtain ⟨E, hE, rfl⟩ := h_arg_3876 ((P : ℕ) ^ n) Z E' p α γ β χ eva_108 hu hle_121
    show dist (A.map_105 P y) (S.ζ P _ a) ≤ e
    rw [(S.moment_bounds_of_normalization P hP).finite_polynomial_system_estimate E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) eva_108 hu hE.1 h_loc_9611]
    exact h1 E hE
  · intro h
    refine h_loc_13884 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_loc_9999) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.map_105 P y) (S.ζ P _ a) ≤ e := h1 _ (h_arg_266 ((P : ℕ) ^ n) Z E p α γ β χ hE eva_108 hu)
    rwa [(S.moment_bounds_of_normalization P hP).finite_polynomial_system_estimate E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) eva_108 hu hE.1 h_loc_9611] at h2

theorem core_comparison_property : modular_relation_of_residue_measure := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_18302, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, hAnd, -, -, -, -, h_loc_21147, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have h_loc_9999 := h_loc_21147 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine h_loc_13884 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_loc_9999) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' hle_121
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
      ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := h_loc_18302 ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ hle_121 hsurj hcomp
  have h_loc_5482 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [h_loc_5482] at h2
  show dist (A.map_105 P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.ResidueSet_2
