module
public import P.GenusBound_M70335
public import P.VojtaBoundsDiagonal_M12552

@[expose] public section

noncomputable section
namespace w_arith.HeightOneArithmetic
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness w_arith.LogarithmicHeights_1

def field_error_estimate (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (Exceptional_1 g fun _ : Unit => θ) → Bounded_1 g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (Exceptional_1 (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def intermediate_field_growth_condition_5 : Prop :=
  field_error_estimate (fun g _ => genus_bound_2 ((g + 2) ^ 6)) fun g d L => logarithmic_degree_bound (genus_bound_2 ((g + 2) ^ 6)) d L

def intermediate_field_generation_condition_1 : Prop := field_error_estimate (fun g => faltings_coset_bound genus_bound_2 ((g + 2) ^ 6)) fun g d L =>
  genus_bound_2 ((g + 2) ^ 6) * (L / d) + genus_bound_2 ((g + 2) ^ 6 + d)

def field_approximation_error_bound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (K D A : V.CartierDivisor)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Pol_100 g →
    K.is_admissible_volume_form (φ • ProperIntegralVariety.plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ → (∀ i, 𝒜.IntegralMonicRelation g K i (κ i)) →
    D.vojta_conjecture_for_places → (∀ i, 𝒜.IntegralMonicRelation g D i (h i)) →
    A.divisor_coordinate_condition m σ → m ≤ g → (∀ l, Alg_102 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IntegralMonicRelation g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional_1 (e g j (finrank ℚ F)) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ (c : Place_1 F → Fin (q + 1)) (S : Finset (Place_1 F)), (∀ w, 𝒜.local_reconstruction_condition P w (c w)) →
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (κ (c w))))) +
          (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (h (c w))))) ≤
        (∑ᶠ (w : Place_1 F) (_ : w ∉ S), min (-Real.log (w.norm (P.value_1 (h (c w))))) w.log_residue_norm) + ∑ w ∈ S, w.log_residue_norm +
          1 / (j + 1) * (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def intermediate_field_degree_condition_23 : Prop :=
  field_approximation_error_bound (fun g j d => vojta_index_bound (g + d) j) fun g j d L => L + vojta_index_bound (g + d) j

def intermediate_number_field_property_5 : Prop := effective_vojta_conjecture (fun g j _ => vojta_index_bound g j) fun g j d L =>
  vojta_index_bound g j * (d * (1 + Real.log d) ^ vojta_index_bound g j + L)

def subextension_growth_condition : Prop := field_approximation_error_bound (fun g j _ => vojta_index_bound g j) fun g j d L =>
  vojta_index_bound g j * (d * (1 + Real.log d) ^ vojta_index_bound g j + L)

end w_arith.HeightOneArithmetic
