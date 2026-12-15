import P.PlaceSelectionHeightInequality_M39165
import P.DegreeCoeffBoundVariable_M28239
import P.ValuationComparisonOfLinearForms_M68225
import P.MapEvalNestedMvPolynomial_M31305
import P.InfinitePlaceApplyLeHouse_M10255

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5
open MvPolynomial NumberField Module w_arith.V
open w_arith.V.is_adapted_family (specialize)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.V.EffectiveForm_1.FiniteIndexData.AuxiliaryPolynomialBounds_1 (degree_coeff_bound_variable bounded_sub_succ_1 bounded_prod_var_pow)
open w_arith.V.EffectiveForm_1.Pol_100.mv_polynomial_relation_condition_2 (bounded_add_2 mv_polynomial_mul_bounded_add effective_form_bound_mono)
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 (bounded_rename_of_le)
open w_arith.V.is_adapted_family.ArithmeticSpecialization_2 (specialize_rename specialize_rename_inr)

variable {γ α β σ μ : Type}

def auxiliary_relation_polynomials (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_relation_polynomial {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (auxiliary_relation_polynomials den num e E mon q) =
      auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : parameter_index_type α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have log_height_add_le_of_finrank_le : ∀ P Q : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have ten_101 : ∀ (P : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have bounded_field_representation_one : specialize c (1 : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials, auxiliary_relation_polynomial, hsub, hmul, hX, specialize_rename]
  · simp only [auxiliary_relation_polynomials, auxiliary_relation_polynomial, hsub, log_height_add_le_of_finrank_le, hmul, ten_101, bounded_field_representation_one, hX, specialize_rename]
  · simp only [auxiliary_relation_polynomials, auxiliary_relation_polynomial, hsub, log_height_add_le_of_finrank_le, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ parameter_index_type α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

theorem bounded_of_variable_or_constant {τ : Type} : Bounded_1 0 (1 : MvPolynomial τ ℤ) := by
  have h := bounded_prod_var_pow (τ := τ) 0
  simpa using h

theorem bounded_pow_1 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded_1 g P) (m : ℕ) :
    Bounded_1 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (bounded_of_variable_or_constant (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mv_polynomial_mul_bounded_add ih hP

theorem bounded_rational_substitution_1 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded_1 g den) (hnum : ∀ l, Bounded_1 g (num l))
    (hE : E ≤ g) (h_monic_17 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded_1 (g * g + g + 4) (auxiliary_relation_polynomials den num e E mon q) := by
  have h_le_943 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials]
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add (bounded_rename_of_le _ hden) (degree_coeff_bound_variable _))
      (effective_form_bound_mono (by omega) (bounded_rename_of_le _ (hnum l))))
  · simp only [auxiliary_relation_polynomials]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ parameter_index_type α β μ))
      (bounded_pow_1 (bounded_rename_of_le (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := bounded_add_2 (effective_form_bound_mono (Nat.zero_le (1 + g * E)) bounded_of_variable_or_constant) h1
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (effective_form_bound_mono (by omega : 1 ≤ 1 + g * E + 1) (degree_coeff_bound_variable _)) h2)
  · simp only [auxiliary_relation_polynomials]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ parameter_index_type α β μ))
      (bounded_rename_of_le (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_prod_var_pow (mon i)))
    have h2 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ parameter_index_type α β μ))
      (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ parameter_index_type α β μ))
    have h3 := bounded_add_2 (effective_form_bound_mono (by have := h_monic_17 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (effective_form_bound_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact effective_form_bound_mono (by nlinarith) (bounded_sub_succ_1 (effective_form_bound_mono (by omega : 1 ≤ g + 1 + 1) (degree_coeff_bound_variable _)) h3)

theorem adapted_family_specialize_comp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem log_residue_norm_nat_cast {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    log_residue_norm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold log_residue_norm w_arith.derivation_finset_prod
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem witt_coeff_zero_ne_of_unit {p : ℕ} [Fact p.Prime] {x : witt_vector_ring p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5
