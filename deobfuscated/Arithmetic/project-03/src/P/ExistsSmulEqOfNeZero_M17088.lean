import P.ScaledBallMeanLeIntegral_M52004
import P.RiemannThetaAddition_M29784
import P.SkewPairingOfTendsto_M62452
import P.ExistsUniformTraceBound_M06476
import P.PrimeQuotientSubstitutionRelations_M39144

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix MonomialExpansion
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : auxiliary_index_type n → k}
  {L : AddSubgroup (auxiliary_index_type n)} {R : Finset (auxiliary_index_type n)}

theorem even_theta_character_zero (h : EvenThetaCharacter r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem theta_character_nat_mul (h : EvenThetaCharacter r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using even_theta_character_zero h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem even_theta_character_even (h : EvenThetaCharacter r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := theta_character_nat_mul h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← even_theta_character_zero h]
    congr 1
    push_cast
    ring

theorem even_theta_character_map (h : EvenThetaCharacter r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    EvenThetaCharacter r (fun t => g (E t)) fun a => g (θ a) :=
  EvenThetaCharacter.matrix_bound_of_split_map (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem dot_product_nsmul_both (m : ℕ) (x : auxiliary_index_type n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_smul_eq_of_ne_zero {m : ℕ} (hm : m ≠ 0) (a : auxiliary_index_type n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem exists_adjoint_correction (h : EvenThetaCharacter r E θ) {U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ NondegenerateAdjointRepresentation n → U a - a ∈ NondegenerateAdjointRepresentation n) {a : auxiliary_index_type n} (ha : m • a ∈ NondegenerateAdjointRepresentation n) :
    ∃ y ∈ NondegenerateAdjointRepresentation n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + auxiliary_polynomial_substitution_1 a y) = 1 := by
  obtain ⟨b, rfl⟩ := exists_smul_eq_of_ne_zero (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := IntegralPolynomials_4.adjoint_pairings_integral ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← even_theta_character_even h (2 * m ^ 2 * t + s), dot_product_nsmul_both, e2]
  congr 1
  simp only [auxiliary_substitution_eq_2, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem padic_norm_nat_eq_one {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (Int_102.norm_nat_cast_lt_one_iff_dvd.1 l))

end PlaneCurveParametrizationData
