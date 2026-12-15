module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound
open NumberField IsDedekindDomain

section ValuationRingParametrization
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

def local_prime_subset (w : HeightOneSpectrum (𝓞 L)) : Set K :=
  {t | ∃ e : L, w.valuation L e ≤ 1 ∧ t = algebraMap L K e}

def local_parameter_subring (w : HeightOneSpectrum (𝓞 L)) {g m : ℕ} (u : Fin g → K) (s : K) (b : Fin m → K) :
    Subring K :=
  Subring.closure (local_prime_subset w ∪ Set.range u ∪ {s⁻¹} ∪ Set.range b)

end ValuationRingParametrization

def finite_place_extension_bound : Prop := scaled_log_deriv_mem_valuation_subring →
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g δ l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (D : Fin g → Derivation L K K), l.Prime →
    (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L u →
    FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    (∀ i j, D j (u i) = if i = j then 1 else 0) →
    ∃ (h : MvPolynomial (Fin g) L) (m : ℕ) (b : Fin m → K)
      (P : Fin m → Polynomial (MvPolynomial (Fin g) L)),
      (∀ d, w.valuation L (h.coeff d) ≤ 1) ∧ (∃ d, w.valuation L (h.coeff d) = 1) ∧
      MvPolynomial.aeval u h ≠ 0 ∧
      (∀ k, (P k).Monic ∧ (∀ i d, w.valuation L (((P k).coeff i).coeff d) ≤ 1) ∧
        ((P k).map (MvPolynomial.aeval u).toRingHom).eval (b k) = 0) ∧
      (∀ x : K, ∃ r ∈ local_parameter_subring w u (MvPolynomial.aeval u h) b,
        ∃ s ∈ local_parameter_subring w u (MvPolynomial.aeval u h) b, s ≠ 0 ∧ x * s = r) ∧
      ∀ j k, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j (b k) ∈
        local_parameter_subring w u (MvPolynomial.aeval u h) b

def dedekind_arithmetic_condition_81 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (g m : ℕ) (w : HeightOneSpectrum (𝓞 L))
    (h : MvPolynomial (Fin g) L) (P : Fin m → Polynomial (MvPolynomial (Fin g) L)) (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] [Algebra L Ω],
    (∀ d, w.valuation L (h.coeff d) ≤ 1) → (∃ d, w.valuation L (h.coeff d) = 1) →
    (∀ k, (P k).Monic) →
    ∃ (E : IntermediateField L Ω) (_ : NumberField E) (h_mem_747 : HeightOneSpectrum (𝓞 E))
      (u₀ : Fin g → E), IsAbovePlace_1 w h_mem_747 ∧ (∀ i, h_mem_747.valuation E (u₀ i) ≤ 1) ∧
      h_mem_747.valuation E (MvPolynomial.eval u₀ (h.map (algebraMap L E))) = 1 ∧
      ∀ k, (((P k).map (MvPolynomial.map (algebraMap L E))).map (MvPolynomial.eval u₀)).Splits

def dedekind_number_field_property_11 : Prop :=
  ∀ (L K Ω : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω]
    [Algebra L Ω] [IsScalarTower L K Ω] (E : IntermediateField L Ω) [FiniteDimensional L E]
    (g δ : ℕ) (u : Fin g → K),
    (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
    FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    let h_loc_23616 := IntermediateField.adjoin E (Set.range (algebraMap K Ω))
    let φ : K →+* h_loc_23616 := (algebraMap K Ω).codRestrict h_loc_23616
      (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
    IsCompositum_1 (algebraMap L E) (algebraMap L K) (algebraMap E h_loc_23616) φ ∧
      (∀ x : h_loc_23616, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
        x = ∑ i, algebraMap E h_loc_23616 (e i) * φ (y i)) ∧
      AlgebraicIndependent E (φ ∘ u) ∧
      FiniteDimensional (IntermediateField.adjoin E (Set.range (φ ∘ u))) h_loc_23616 ∧
      Module.finrank (IntermediateField.adjoin E (Set.range (φ ∘ u))) h_loc_23616 ≤ δ

def local_parameter_dedekind_factorization_condition : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g m : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (h : MvPolynomial (Fin g) L) (b : Fin m → K)
    (P : Fin m → Polynomial (MvPolynomial (Fin g) L)) (u₀ : Fin g → L),
    AlgebraicIndependent L u → (∀ d, w.valuation L (h.coeff d) ≤ 1) →
    (∀ i, w.valuation L (u₀ i) ≤ 1) → w.valuation L (MvPolynomial.eval u₀ h) = 1 →
    (∀ k, (P k).Monic ∧ (∀ i d, w.valuation L (((P k).coeff i).coeff d) ≤ 1) ∧
      ((P k).map (MvPolynomial.aeval u).toRingHom).eval (b k) = 0 ∧
      ((P k).map (MvPolynomial.eval u₀)).Splits) →
    ∃ ev : local_parameter_subring w u (MvPolynomial.aeval u h) b →+* L,
      (∀ c : L, w.valuation L c ≤ 1 →
        ∀ hc : algebraMap L K c ∈ local_parameter_subring w u (MvPolynomial.aeval u h) b, ev ⟨_, hc⟩ = c) ∧
      (∀ i (hi : u i ∈ local_parameter_subring w u (MvPolynomial.aeval u h) b), ev ⟨u i, hi⟩ = u₀ i) ∧
      ∀ r, w.valuation L (ev r) ≤ 1

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound
