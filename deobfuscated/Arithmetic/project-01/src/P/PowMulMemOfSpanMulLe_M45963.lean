import P.DifferentialLieComparison_M13254
import P.IntegralElemMemValuationSubring_M43109
import P.ExistsBaseCoordinatesOfGaloisStableLin_M59132
import P.ContDiffAtComplexLinearApply_M39456
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 16

namespace AlgebraicCoordinates_1.MarkedFrame
open MvPolynomial IntermediateField Matrix ValuedFieldExtensions_6
noncomputable section

abbrev DualDerivationBasis (A : Type) [CommRing A] := Derivation ℤ A A
variable {k ι τ Ω A : Type} [Field k] [Field Ω] [CommRing A]

theorem exists_extrema_of_bounded_zpow [CharZero Ω] (ρ : A →+* Ω) (δ : A →+ Ω) (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a)
    (h : ∀ a, ρ a = 0 → δ a = 0) : ∃ E : DualDerivationBasis Ω, ∀ a, E (ρ a) = δ a := by
  obtain ⟨E, hE⟩ := C.exists_ring_hom_extension_of_integral_2 (RingHom.kerLift ρ) (RingHom.kerLift_injective ρ)
    (QuotientAddGroup.lift (RingHom.ker ρ).toAddSubgroup δ h) (by rintro ⟨a⟩ ⟨b⟩; exact hδ a b)
  exact ⟨.mk' E.f.toIntLinearMap E.mul, fun a => hE (Ideal.Quotient.mk _ a)⟩
theorem derivation_zero_of_algebraic_1 [CharZero Ω] {F : Type} [Field F] [Algebra F Ω] (E : DualDerivationBasis Ω) (h : ∀ c, E (algebraMap F Ω c) = 0) {a : Ω}
    (ha : IsAlgebraic F a) : E a = 0 := by
  haveI := RingHom.charZero (algebraMap F Ω)
  let E' : Derivation F Ω Ω := .mk' ⟨⟨E, map_add E⟩, fun c x => by simp [Algebra.smul_def, h]⟩ E.leibniz
  have := E'.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F a))
theorem map_coefficients_of_algebra_compatibility [CharZero Ω] [Algebra k Ω] (E : DualDerivationBasis Ω) (h : ∀ c, E (algebraMap k Ω c) = 0) {s : Set Ω} (hs : ∀ a ∈ s, E a = 0)
    {a : Ω} (ha : IsAlgebraic (adjoin k s) a) : E a = 0 := derivation_zero_of_algebraic_1 E (fun ⟨c, hc⟩ => by
  show E c = 0
  induction hc using adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap x => exact h x
  | add x y _ _ a b => simp [a, b]
  | inv x _ a => simp [Derivation.leibniz_inv, a]
  | mul x y _ _ a b => simp [a, b]) ha
def LocalAutomorphismCompatibility (k₀ : Subfield k) (D : DualDerivationBasis k) : Prop := ∀ c ∈ k₀, D c = 0
theorem filtered_span_condition.pow_mul_mem_of_span_mul_le [CharZero k] {k₀ : Subfield k} (h : filtered_span_condition k₀) {c : k} (hc : ∀ D, LocalAutomorphismCompatibility k₀ D → D c = 0) : c ∈ k₀ :=
  h c (by_contra fun n => by
    obtain ⟨D, hD⟩ := exists_extrema_of_bounded_zpow (Polynomial.aeval (R := k₀) c).toRingHom ((Polynomial.aeval c).toLinearMap.comp
      Polynomial.derivative).toAddMonoidHom (fun a b => by simp; ring) fun a e => by simp [transcendental_iff.1 n a e]
    have := hD Polynomial.X
    simp [hc D fun a ha => show D (algebraMap k₀ k ⟨a, ha⟩) = 0 by simpa using hD (Polynomial.C ⟨a, ha⟩)] at this)
theorem exists_coefficientwise_derivation (D : DualDerivationBasis k) (τ : Type) : ∃ E : DualDerivationBasis (MvPolynomial τ k), ∀ P α, (E P).coeff α = D (P.coeff α) := by
  classical
  have c : ∀ (P : MvPolynomial τ k) α, (∑ β ∈ P.support, monomial β (D (P.coeff β))).coeff α = D (P.coeff α) := fun P α => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  let f : MvPolynomial τ k →+ MvPolynomial τ k := AddMonoidHom.mk' (fun P => ∑ β ∈ P.support, monomial β (D (P.coeff β)))
    fun a b => MvPolynomial.ext _ _ fun α => by rw [c, MvPolynomial.coeff_add, MvPolynomial.coeff_add, c, c, map_add]
  have c' : ∀ P α, (f P).coeff α = D (P.coeff α) := c
  refine ⟨.mk' f.toIntLinearMap fun a b => MvPolynomial.ext _ _ fun α => ?_, c⟩
  show (f (a * b)).coeff α = (a * f b + b * f a).coeff α
  simp only [mul_comm b, MvPolynomial.coeff_add, coeff_mul, c', map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib,
    mul_comm (D _)]
def smooth_transition_chain_rule (D : DualDerivationBasis k) : DualDerivationBasis (MvPolynomial τ k) := (exists_coefficientwise_derivation D τ).choose
variable (D : DualDerivationBasis k)
theorem coeff_derivation_map (P : MvPolynomial τ k) (α) : (smooth_transition_chain_rule D P).coeff α = D (P.coeff α) := (exists_coefficientwise_derivation D τ).choose_spec P α
theorem coefficient_derivation_apply_const (c : k) : smooth_transition_chain_rule D (C c : MvPolynomial τ k) = C (D c) := by
  classical
  ext α; simp only [coeff_derivation_map, coeff_C]; split_ifs <;> simp
theorem coefficient_derivation_apply_var (i : τ) : smooth_transition_chain_rule D (X i : MvPolynomial τ k) = 0 := by
  classical
  ext α; simp only [coeff_derivation_map, coeff_X]; split_ifs <;> simp
theorem support_derivation_subset (P : MvPolynomial τ k) : (smooth_transition_chain_rule D P).support ⊆ P.support := fun α h =>
  mem_support_iff.2 fun e => mem_support_iff.1 h (by rw [coeff_derivation_map, e, map_zero])
theorem chain_rule_preserves_homogeneity {P : MvPolynomial τ k} {n : ℕ} (h : P.IsHomogeneous n) : (smooth_transition_chain_rule D P).IsHomogeneous n := fun _ e =>
  h (mem_support_iff.1 (support_derivation_subset D P (mem_support_iff.2 e)))
variable {D} [Algebra k A] {E : DualDerivationBasis A}
theorem derivation_aeval_of_constants (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) {y : τ → A} (hy : ∀ i, E (y i) = 0)
    (P : MvPolynomial τ k) : E (aeval y P) = aeval y (smooth_transition_chain_rule D P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [coefficient_derivation_apply_const, h]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, hy, coefficient_derivation_apply_var]
theorem value_direct_sum_ge_log_card [Fintype ι] (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) (y : ι → A) (P : MvPolynomial ι k) :
    E (aeval y P) = aeval y (smooth_transition_chain_rule D P) + ∑ l, aeval y (pderiv l P) * E (y l) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [coefficient_derivation_apply_const, h]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, coefficient_derivation_apply_var, smul_eq_mul, map_add, pderiv_X, Pi.single_apply, add_mul,
      Finset.sum_add_distrib, mul_ite, apply_ite (aeval y), ite_mul, mul_zero, map_zero, zero_mul, mul_one, map_one,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    ring
theorem TorusCoordinateRealization.ext [CharZero Ω] [Algebra k Ω] {k₀ : Subfield k} {w : τ → Ω} (h : TorusCoordinateRealization k₀ w) (hD : LocalAutomorphismCompatibility k₀ D) :
    ∃ E : DualDerivationBasis Ω, (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ∀ i, E (w i) = 0 := by
  obtain ⟨E, hE⟩ := exists_extrema_of_bounded_zpow (aeval (R := k) w).toRingHom ((aeval (R := k) w).toRingHom.toAddMonoidHom.comp
    (smooth_transition_chain_rule D).toLinearMap.toAddMonoidHom) (fun a b => by simp) fun P e => by_contra fun n => by
      obtain ⟨a, a1, a2, a3⟩ := h P _ e n
      exact a3 ((derivation_aeval_of_constants (E := D) (fun _ => rfl) (fun i => hD _ (a1 i)) P).symm.trans ((congrArg D a2).trans (map_zero D)))
  exact ⟨E, fun c => by simpa [coefficient_derivation_apply_const] using hE (C c), fun i => by simpa [coefficient_derivation_apply_var] using hE (X i)⟩
omit [Algebra k A] in
theorem derivation_vanishes_mod_kernel {I : Set A} (hI : ∀ a ∈ I, E a ∈ I) (π : A →+* Ω) [CharZero Ω] (h0 : ∀ a ∈ I, π a = 0) {l : A} (hl : π l = 0)
    (m : ℕ) : ∀ s, l ^ m * s ∈ I → π s ≠ 0 → π (E l) = 0 := by
  induction m with
  | zero => exact fun s h n => (n (h0 s (by simpa using h))).elim
  | succ m ih =>
    refine fun s h n => by_contra fun n' => n' (ih ((m + 1 : ℕ) * E l * s + l * E s) ?_ ?_)
    · convert hI _ h using 1
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    · simp only [map_add, map_mul, hl, zero_mul, add_zero, map_natCast]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero) n') n

end
end AlgebraicCoordinates_1.MarkedFrame
