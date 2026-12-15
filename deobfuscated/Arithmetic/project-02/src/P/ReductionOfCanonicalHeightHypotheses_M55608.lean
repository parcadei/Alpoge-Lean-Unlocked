import P.MatrixSplittingConditions_M70414

noncomputable section
namespace w_arith.SmoothCurve_1
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def mordell_parameter_space : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def EtaleMarkedSchemeFamily.pair_weight_condition (Φ : EtaleMarkedSchemeFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.MatrixSplittingConditions E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ rational_functions_take_values (σ.x.1 ≫ i) s a ∧ rational_functions_take_values (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def sharp_mordell_condition_at_parameter (γ n : ℕ) (h : mordell_parameter_space) : Prop := ∃ (Φ : EtaleMarkedSchemeFamily) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord ∧
    Φ.relative_scheme_condition_1 (n - 1) ∧ 0 < k ∧ BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.prime_matrix_condition_of_siegel_geometry = γ → P.residue_degree_eq_finrank_of_surjective = n - 1 → ∃ w, Φ.pair_weight_condition s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.reduction_of_canonical_height_hypotheses {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.prime_field_compatibility (l.valuation F).valuationSubring}

def Pair.conductor_1 {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.reduction_of_canonical_height_hypotheses, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def sharp_mordell_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.reduction_of_canonical_height_hypotheses.Finite

def arithmetic_reduction_sharp_mordell_condition : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, sharp_mordell_condition_at_parameter γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.prime_matrix_condition_of_siegel_geometry = γ → P.residue_degree_eq_finrank_of_surjective = n - 1 →
    h F P ≤ (1 + ε) * P.conductor_1 + C

def mordell_bound_hypothesis : Prop := ∃ h, sharp_mordell_condition_at_parameter 0 4 h

end w_arith.SmoothCurve_1
