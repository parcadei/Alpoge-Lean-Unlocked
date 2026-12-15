import Mathlib
import P.WittCoordinateLift_M28223

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G

open NumberField Polynomial

noncomputable section

def coefficient_complexity {σ : Type} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

def place_polynomial_value (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

def coefficient_weight {ι : Type} (v : ι →₀ ℤ) : ℕ :=
  ∑ x ∈ v.support, (v x).natAbs

def BoundedCoefficientFamily {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f.totalDegree ≤ n ∧ coefficient_complexity f ≤ 2 ^ n

def exists_unique_derivation_on_localization : Prop :=
  ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A),
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a)

def valuation_height_condition_5 : Prop :=
  ∀ (R K L : Type) [CommRing R] [Field K] [Field L] [CharZero K] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] (D : Derivation R K K),
    ∃! D' : Derivation R L L, ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)

def uniformizer_condition_2 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (v : AddValuation K (WithTop ℤ)) (π : K) : Prop :=
  (∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) ∧ 0 ≤ v s ∧ v π = 1

def derivation_parameter_condition {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (d : Derivation ℤ K K) : Prop :=
  ∀ p : κ[X], ∃ q : κ[X], d (aeval s p) = aeval s q

def finite_place_condition_8 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), uniformizer_condition_2 (κ := κ) s v π →
    ∀ d : Derivation ℤ K K, derivation_parameter_condition (κ := κ) s d →
      ∀ f : K, v f ≤ v (d f) +
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def number_field_place_condition_16 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), uniformizer_condition_2 (κ := κ) s v π →
    ∀ d : Derivation ℤ K K,
      (∀ c : κ, d (algebraMap κ K c) = 0) → d ≠ 0 →
        π / d π * d π = π ∧ ∀ g : K, 0 ≤ v g → 1 ≤ v (π / d π * d g)

def derivation_taylor_series {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) (b : A) : PowerSeries L :=
  PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) • α ((⇑D)^[j] b)

def local_valuation_bound_9 : Prop :=
  ∀ (A L : Type) [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L),
    (∃ Φ : A →+* PowerSeries L, ∀ b, Φ b = derivation_taylor_series D α b) ∧
      ∀ b, PowerSeries.derivative (derivation_taylor_series D α b) = derivation_taylor_series D α (D b)

def global_valuation_bound_2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℤ A A) (b : A),
    derivation_taylor_series D (RingHom.id A) (D b) =
      PowerSeries.mk fun j => D (PowerSeries.coeff j (derivation_taylor_series D (RingHom.id A) b))

def uniform_place_estimate : Prop :=
  ∀ (Y L : Type) [CommRing Y] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ Y Y) (S : Set Y),
    Subring.closure S = ⊤ → ∀ Φ : Y →+* PowerSeries L,
      (∀ g ∈ S, PowerSeries.derivative (Φ g) = Φ (D g)) →
        ∀ b, Φ b = derivation_taylor_series D ((PowerSeries.constantCoeff (R := L)).comp Φ) b

def number_field_local_condition_21 : Prop :=
  ∀ (A O : Type) [CommRing A] [CommRing O] (D : Derivation ℤ A A) (α : A →+* O) (t : O) (T : ℕ),
    IsUnit (Nat.factorial T : O) →
      ∃ ψ : A →+* O ⧸ Ideal.span {t ^ T}, ∀ b : A,
        ψ b = Ideal.Quotient.mk _
          (∑ j ∈ Finset.range T, α ((⇑D)^[j] b) * t ^ j * Ring.inverse (Nat.factorial j : O))

def bounded_bad_places : Prop :=
  ∀ (σ ι : Type) (s : Finset ι) (f : ι → MvPolynomial σ ℤ),
    coefficient_complexity (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficient_complexity (f i) ∧
      (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree

def valuation_comparison_11 : Prop :=
  ∀ (σ : Type) (f g : MvPolynomial σ ℤ),
    coefficient_complexity (f * g) ≤ coefficient_complexity f * coefficient_complexity g ∧ (f * g).totalDegree ≤ f.totalDegree + g.totalDegree

def simultaneous_place_bound : Prop :=
  ∀ (σ : Type) (i : σ) (f : MvPolynomial σ ℤ),
    coefficient_complexity (MvPolynomial.pderiv i f) ≤ f.totalDegree * coefficient_complexity f ∧
      (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree

def effective_valuation_condition_1 : Prop :=
  ∀ (σ τ : Type) (f : MvPolynomial σ ℤ) (lam : σ → MvPolynomial τ ℤ),
    (∀ M : ℕ, 1 ≤ M → (∀ i, coefficient_complexity (lam i) ≤ M) →
      coefficient_complexity (MvPolynomial.bind₁ lam f) ≤ coefficient_complexity f * M ^ f.totalDegree) ∧
    ((∀ i, (lam i).totalDegree ≤ 1) → (MvPolynomial.bind₁ lam f).totalDegree ≤ f.totalDegree)

def bounded_integral_relation_of_rational : Prop :=
  ∀ (ι : Type) (n h : ℕ) (Ψ : Fin n → ι →₀ ℤ) (i₀ : Fin n),
    (∀ i, coefficient_weight (Ψ i) ≤ 2 ^ h) →
    (∃ v : Fin n → ℚ, v i₀ ≠ 0 ∧ ∀ x : ι, ∑ i, v i * (Ψ i x : ℚ) = 0) →
      ∃ w : Fin n → ℤ, w i₀ ≠ 0 ∧ (∀ i, |w i| ≤ 2 ^ (n * (2 * h + n))) ∧
        ∀ x : ι, ∑ i, w i * Ψ i x = 0

def valuation_normalization_condition : Prop :=
  ∀ (n : ℕ) (P χ : MvPolynomial (Fin 11) ℤ), χ ≠ 0 → P ∣ χ → χ.totalDegree ≤ n →
    coefficient_complexity P ≤ 2 ^ ((n + 1) ^ 11) * coefficient_complexity χ

def extend_coordinates_1 {F ι : Type} [Field F] (ξ : ι → F) : Option ι → F :=
  fun o => o.elim 1 ξ

def finite_place_polynomial_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (b : F),
    ∑ w ∈ S, Real.log (w b)⁻¹ ≤ Height.logHeight₁ b

def polynomial_root_height_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (G : MvPolynomial ι ℤ)
    (ξ : ι → K),
    Height.logHeight₁ (MvPolynomial.aeval ξ G) ≤
      G.totalDegree * Height.logHeight (extend_coordinates_1 ξ) +
        Module.finrank ℚ K * Real.log (coefficient_complexity G)

def polynomial_evaluation_height_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K) (k m n : ℕ)
    (c : ℝ), 1 ≤ n → 1 ≤ c →
    (∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m) →
    (∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) →
      Height.logHeight (extend_coordinates_1 y) ≤
        k * Height.logHeight₁ l + Module.finrank ℚ K * (m * Real.log n + Real.log c)

def local_height_bound_condition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : ℤ[X]) (l : F), G ≠ 0 → aeval l G = 0 →
    affineHeight_1 l ≤ Real.log (place_polynomial_value G) + Real.log G.natDegree

def divisor_count_cube_bound_1 : Prop :=
  ∀ n : ℕ, n.divisors.card ^ 3 ≤ 64 * n

open Classical in
def valuation_esymm_at_threshold_card : Prop :=
  ∀ (F : Type) [Field F] (w : AddValuation F (WithTop ℤ)) (s : Multiset F) (t : WithTop ℤ),
    w (s.esymm (s.filter fun x => w x ≤ t).card) = ((s.filter fun x => w x ≤ t).map w).sum

end

end residue_matrix_condition_6.G
