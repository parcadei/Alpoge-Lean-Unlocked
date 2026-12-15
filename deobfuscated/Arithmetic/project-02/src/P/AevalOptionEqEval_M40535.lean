module

public import P.NonzeroCoeffVanishingCriterion_M13269

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

namespace nonzero_coeff_vanishing_criterion

lemma aeval_option_eq_eval {σ K : Type} [CommRing K] (y : K) (x : σ → K)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y x) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval x).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

lemma coeff_nat_abs_le_height {σ : Type} (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ coefficient_height P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm]
    simp

lemma germ_polynomial_relation {F : Type} [Field F] (𝒢 : Germ F) {σ : Type} (x : σ → 𝒢.K)
    (hx : ∀ i, x i ∈ 𝒢.z.A) (g : 𝒢.K) (hg : g ∈ 𝒢.z.A) (hg0 : g ≠ 0) (com_102 : 𝒢.z.val g = 0)
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : Q.eval₂ (aeval x).toRingHom g = 0) :
    aeval (𝒢.z.val ∘ x) (Q.coeff Q.natTrailingDegree) = 0 := by
  set θ : MvPolynomial σ ℤ →+* 𝒢.z.A := (aeval fun i => (⟨x i, hx i⟩ : 𝒢.z.A)).toRingHom
  have hθ : 𝒢.z.A.subtype.comp θ = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ]
  have h_loc_13818 : 𝒢.z.φ.comp θ = (aeval (𝒢.z.val ∘ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ, FieldValuedPoint.val, hx i]
  set eventually_eq_chart_transition : 𝒢.z.A := ⟨g, hg⟩
  have hgA : eventually_eq_chart_transition ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hφg : 𝒢.z.φ eventually_eq_chart_transition = 0 := by simpa [FieldValuedPoint.val, hg, eventually_eq_chart_transition] using com_102
  obtain ⟨R, hR⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h1 : Q.eval₂ θ eventually_eq_chart_transition = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ Q θ 𝒢.z.A.subtype eventually_eq_chart_transition
    simp only [Subring.coe_subtype] at this
    rw [this, hθ]
    simpa [eventually_eq_chart_transition] using hQ
  have h2 : R.eval₂ θ eventually_eq_chart_transition = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hgA)
  have h3 : Q.coeff Q.natTrailingDegree = R.coeff 0 := by
    have := Polynomial.coeff_X_pow_mul R Q.natTrailingDegree 0
    rw [← hR, zero_add] at this
    exact this
  have h4 := Polynomial.hom_eval₂ R θ 𝒢.z.φ eventually_eq_chart_transition
  rw [h2, hφg, Polynomial.eval₂_at_zero, map_zero, h_loc_13818] at h4
  rw [h3]
  exact h4.symm

end nonzero_coeff_vanishing_criterion

open nonzero_coeff_vanishing_criterion in
theorem exists_bounded_vanishing_polynomial_1 : nonzero_coeff_vanishing_criterion := by
  intro F _ 𝒢 X L g hg hg0 com_102 ⟨P, hP0, ⟨exists_weighted_homogeneous_monic_relation, hnorm⟩, h_le_6047⟩
  set Q := optionEquivLeft ℤ (Fin 𝒢.s) P
  refine ⟨Q.coeff Q.natTrailingDegree, ?_, ?_, ?_, ?_⟩
  · have hQ : Q ≠ 0 := by simpa [Q] using hP0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  · exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans exists_weighted_homogeneous_monic_relation
  · intro e
    rw [optionEquivLeft_coeff_coeff]
    exact (coeff_nat_abs_le_height _ _).trans hnorm
  · refine germ_polynomial_relation 𝒢 𝒢.T 𝒢.mem g hg hg0 com_102 Q ?_
    rw [← aeval_option_eq_eval]
    exact h_le_6047

end w_arith.V.number_field_polynomial_2
