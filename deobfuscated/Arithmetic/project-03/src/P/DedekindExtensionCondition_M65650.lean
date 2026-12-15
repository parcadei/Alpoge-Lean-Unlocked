module
public import P.GramFormEqQuadraticOfSum_M99851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def period_field_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def period_specialization_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (placeOrder_1 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (placeOrder_1 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def dedekind_ideal_hypothesis_3 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).archimedean_contribution s = (‖s c‖₊ : ENNReal) ^ 2 * m.archimedean_contribution s

def base_change_volume_form_smul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).base_change_volume_form L' K' = algebraMap L K' c • m.base_change_volume_form L' K'

def base_change_volume_forms_eq : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : AffineFunctionFieldModel L K g), m.compatible_model_relation m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.base_change_volume_form L' K' = m'.base_change_volume_form L' K'

def local_height_change_by_place_order : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).local_height_contribution w =
      m.local_height_contribution w + ((-((placeOrder_1 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def arithmetic_descent_condition : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g),
    m.Regular_1 → (Function.support m.local_height_contribution).Finite → (∀ w, m.local_height_contribution w ≠ ⊤ ∧ m.local_height_contribution w ≠ ⊥) →
    m.lang_silverman_constant = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.local_height_contribution w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.archimedean_contribution s).toReal) : ℝ) : EReal)

def volume_zero_locus_eq_zero_of_ne_zero_1 : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def archimedean_contribution_eq_of_ring_le : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AffineFunctionFieldModel L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.archimedean_contribution s = m'.archimedean_contribution s

def archimedean_contribution_eq_of_compatible : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AffineFunctionFieldModel L K g),
    m.ring = m'.ring → m.compatible_model_relation m' → ∀ s : L →+* ℂ, m.archimedean_contribution s = m'.archimedean_contribution s

def common_ring_extension_condition : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AffineFunctionFieldModel L K g),
    ∃ n n' : AffineFunctionFieldModel L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def dedekind_extension_condition_8 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∀ (c : Der_100 g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => the_102 M τ (z + t • w) c

def number_field_integrality_condition_6 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    (period_relation_ideal L i τ M).IsPrime

def arithmetic_lattice_condition_1 : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ P ∈ period_relation_ideal L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ period_relation_ideal L i τ M

def period_variable_not_mem_relation_ideal : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M) ∉ period_relation_ideal L i τ M

def finite_place_product_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∃ x : Fin g → evaluation_field hM ρ, IsTranscendenceBasis L x

def number_field_local_hypothesis_1 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1

def integrality_of_dedekind_extension_condition : Prop := dedekind_extension_condition_8 → number_field_integrality_condition_6

def dedekind_specialization_condition_3 : Prop := volume_zero_locus_eq_zero_of_ne_zero_1 → archimedean_contribution_eq_of_ring_le

def dedekind_number_field_hypothesis_2 : Prop := volume_zero_locus_eq_zero_of_ne_zero_1 → archimedean_contribution_eq_of_compatible

def number_field_ideal_condition_13 : Prop := base_change_volume_form_smul → local_height_change_by_place_order

def affine_model_condition_3 : Prop :=
  arithmetic_lattice_condition_1 → number_field_integrality_condition_6 → finite_place_product_condition

def function_field_height_condition : Prop := finite_place_product_condition → number_field_local_hypothesis_1

def ideal_exponential_bound_condition : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), InLogLattice_1 O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def relative_prime_height_set_nonempty : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace_1 w w' →
    (m.relative_prime_height_set (K' := K') w w').Nonempty

def number_field_reduction_condition_1 : Prop := ideal_exponential_bound_condition → relative_prime_height_set_nonempty

end w_arith.AbelianHeights_1
