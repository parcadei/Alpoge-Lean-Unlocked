module
public import P.TorsionTransformValuation_M46543
public import P.EventuallyLeValuationEvalTruncatedBiva_M58566
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.ModularDiscriminantIntegralExpansion_M02613
public import P.ResidueMatrixExpansionCondition_M92487
public import P.LevelStructureLocalProperty_M45006
public import P.LevelStructureValuationEstimate_M46087
public import P.LargePrimeTorsionComparison_M26661

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma det_map_int_cast_real {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma inv_sign_smul {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have h_loc_6186 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_loc_6186, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_of_modular_valuation
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_subset_63 : polynomial_valuation_principle) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : WeierstrassLevelStructure F L W₁ p ι ζ)
    (P₂ : WeierstrassLevelStructure F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (h₁ : 0 < -finite_place_order v (jInv_1 W₁) ∧ -finite_place_order v (jInv_1 W₁) < p)
    (h₂ : 0 < -finite_place_order v (jInv_1 W₂) ∧ -finite_place_order v (jInv_1 W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ))
    (κ : prime_complex_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      torsion_transform_valuation P₁.e ν κ x₁ g₁ Λ' → torsion_transform_valuation P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          eval_truncated_bivariate ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := modular_discriminant_integral_expansion
  obtain ⟨h_arg_8067, hB₁⟩ := level_structure_local_property h_le_3977 h_loc_3778 hΔ₁ hp P₁ h_le_5589 h₁.1 ν hν
    κ ((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₁) : ℤ) / p)
  obtain ⟨h_arg_3220, hB₂⟩ := level_structure_local_property h_le_3977 h_loc_3778 h_loc_5479 hp P₂ h_le_5589 h₂.1 ν hν
    κ ((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₂) : ℤ) / p)
  obtain ⟨h_arg_9497, hJt⟩ := large_prime_torsion_comparison h_mem_374 h_le_3977 blo_104 h_le_3344 hΔ₁ h_loc_5479 hp P₁ P₂ hR ψ hψ ρ hρ hwv
    h_le_5589 h₁ h₂ ν hν κ hκ hc (max Λ (max h_arg_8067 h_arg_3220))
  obtain ⟨Λ₁, hJ₁⟩ := level_structure_valuation_estimate h_le_3977 analytic_compatibility_1 h_loc_8291 blo_104 hΔ₁ hp P₁ hwv h_le_5589 h₁ ν hν κ hc h_arg_9497
  obtain ⟨Λ₂, h_le_2898⟩ := level_structure_valuation_estimate h_le_3977 analytic_compatibility_1 h_loc_8291 blo_104 h_loc_5479 hp P₂ hwv h_le_5589 h₂ ν hν κ hc h_arg_9497
  refine ⟨max (max Λ₁ Λ₂) (max h_arg_8067 h_arg_3220), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (h_le_2898 x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, det_map_int_cast_real,
      det_map_int_cast_real, Ring.inverse_one, hψ, one_mul, mul_one]
  have h_loc_21243 : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, inv_sign_smul (M := G₁) hε₁ (det_map_int_cast_real g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D h_loc_8654 => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max h_arg_8067 h_arg_3220))) ?_⟩
  have hΛ := hD D h_loc_8654
  rcases h_loc_21243 with h_loc_21243 | h_loc_21243
  · rwa [h_loc_21243] at hΛ
  · rw [h_loc_21243] at hΛ
    simpa only [hR.residue_matrix_expansion_condition hψ'] using hΛ

end Corollaries_1
