import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723
import P.TrdegOfIndependentCoordinatePolynomial_M73764

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}
section NaturalScalarFamilyCondition
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def paired_frame_operator (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {s : Matrix κ κ ℤ}
end NaturalScalarFamilyCondition

theorem period_matrix_of_imaginary_pairings {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ} (hc : 0 < c)
    (admissible_weight_valuation_bound_1 : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (eval_product_coeff_relation : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (lie_generators_eq_smul : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ Adj_101 (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have exists_alg_equiv_of_fixed_values : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have matrix_reduction_of_auxiliary_bounds : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have matrix_directional_derivative : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := lie_generators_eq_smul i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real admissible_weight_valuation_bound_1, ← exists_alg_equiv_of_fixed_values, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [exists_alg_equiv_of_fixed_values, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have abv_100 := congrArg (fun A => Aᵀ *ᵥ z) matrix_directional_derivative
    simp only [transpose_sub, sub_mulVec] at abv_100
    rw [← h5, h4, ← matrix_reduction_of_auxiliary_bounds, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at abv_100
    exact (smul_eq_zero.1 abv_100.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, wed_100⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v wed_100)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at matrix_directional_derivative
  rw [e2] at eval_product_coeff_relation
  have transfer_invariant_valuation_predicate := real admissible_weight_valuation_bound_1
  generalize Nᴴ * H * N = G at *
  have integral_and_residue_independent : Gᵀ = G := by rw [← transfer_invariant_valuation_predicate, ← matrix_reduction_of_auxiliary_bounds, hG.1.eq, transfer_invariant_valuation_predicate]
  rw [mm, transfer_invariant_valuation_predicate] at matrix_directional_derivative
  have shifted_commutator_sandwich_eq_zero : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← matrix_directional_derivative]; abel
  have mul_106 : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose shifted_commutator_sandwich_eq_zero
    rwa [transpose_mul, transpose_sub, transpose_mul, integral_and_residue_independent, transpose_smul, transpose_one] at this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := real eval_product_coeff_relation
  have scaled_product_le_scaled_sq : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, transfer_invariant_valuation_predicate, scaled_product_le_scaled_sq, shifted_commutator_sandwich_eq_zero, ← Matrix.mul_assoc Ωᴴ, mul_106, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have auxiliary_polynomial_substitution_1 : Ωᵀ = Ω := smul_right_injective _ c0 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine ⟨auxiliary_polynomial_substitution_1, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have mixed_anticommutator_eq_scaled_delta : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, mixed_anticommutator_eq_scaled_delta, Matrix.mul_smul, mul_smul _ (c : ℂ)] at matrix_directional_derivative
    exact smul_right_injective _ (by simp) matrix_directional_derivative
  have h_le_4472 : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have distinguished_value_2 : Y.PosDef := h_le_4472 ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun auxiliary_polynomial_substitution_1 i) j)
  · have := distinguished_value_2.dotProduct_mulVec_pos (x := complex_of_rooted_direction_system x) fun h0 => hx (funext fun i => by
      simpa [complex_of_rooted_direction_system] using congrFun h0 i)
    have e : star (complex_of_rooted_direction_system x) ⬝ᵥ Y *ᵥ complex_of_rooted_direction_system x = ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, complex_of_rooted_direction_system, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem eq_of_scale_estimate_eq (h : Adj_101 Ω) {a b : V (Fin g)} (e : eve_101 Ω a = eve_101 Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  exact P.injective (by rwa [hP])

end DualLieFrames.T
