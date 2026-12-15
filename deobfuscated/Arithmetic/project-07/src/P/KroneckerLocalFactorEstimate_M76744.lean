module
public import P.IntegralCoefficientEstimate_M59205

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma modular_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma reduce_mul_mul_vec {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def nonzero_vector_permutation (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, modular_mul_vec_ne_zero g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, modular_mul_vec_ne_zero g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← reduce_mul_mul_vec, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← reduce_mul_mul_vec, mul_inv_cancel]; simp)

theorem scaled_torsion_coordinate_integral (hT : KroneckerReductionHypotheses) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (modular_discriminant τ₀)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    IsIntegral ℤ ((valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.prime_residue_condition_75 k p b.1 b.2
  have h_le_562 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(nonzero_vector_permutation p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((nonzero_vector_permutation p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((nonzero_vector_permutation p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.prime_residue_condition_116 k p γ ((nonzero_vector_permutation p γ).symm i).1 τ, hi]
  exact integral_coefficient_estimate hT.finite_ideal_condition_4 F p (fun b => (hE b).choose) h_le_562
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, wed_100⟩

theorem kronecker_local_factor_estimate (hT : KroneckerReductionHypotheses) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0) (x : M) (hx : ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact scaled_torsion_coordinate_integral hT k p (discriminant_integral_of_self_factors hT hl hA h_loc_20386) wed_100
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end Corollaries_1
