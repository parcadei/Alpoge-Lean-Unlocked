import P.PolynomialTowerBound_M81623

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField IsDedekindDomain

abbrev number_field_prime_space (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section

variable {L : Type} [Field L] [NumberField L]

def submodule_exponent (w : number_field_prime_space L) (y : L) : ℤ := -WithZero.log (w.valuation L y)

def height_one_prime_extension_condition (w : number_field_prime_space L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal

def local_valuation_weight (w : number_field_prime_space L) (q : ℕ) (y : L) : ℝ :=
  (submodule_exponent w y : ℝ) / (submodule_exponent w (q : L) : ℝ)

def faltings_field_condition (w : number_field_prime_space L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1

def local_element_condition (w : number_field_prime_space L) (y : L) : Prop := ∀ g, faltings_field_condition w g → g y = y

end

def eval_sum_variables_1 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)

def evaluate_specialized_polynomial {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (eval_sum_variables_1 c x) Θ

def witt_congruent {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j = b.coeff j

def tuple_height_bound_1 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ w_arith.has_negligible_height κ m J H ∧ aeval t H = 0

def witt_coordinate_relation (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
    (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (y : WittCoordinateLift p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, witt_congruent n (aeval x D * y w) (aeval x (b w))) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
      (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y R

def uniform_witt_relation_bound (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ)
    (bi : Option φ → ν) (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J →
    (∀ l, Height.logHeight₁ (t l) ≤ k * J) → w_arith.has_negligible_height k Q J D → (∀ f w, w_arith.has_negligible_height k
        Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes,
        (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → w_arith.derivation_finset_prod M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Option φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n),
        Q₀ ≠ 0 ∧ Q₀ ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧
            witt_coordinate_relation p n D (b f) (bi f) Q₀ (R f)) →
    tuple_height_bound_1 κ m J fun l => t (.inl l)

def dedekind_prime_condition_33 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, uniform_witt_relation_bound σ ν ζ φ n k κ m J₀ Q

structure PolynomialFamilyData (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  exists_rational_intertwiner_of_weight_vanishing : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  prime_ideal_matrix_lift : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  adjoint_conjugate_bracket_coordinates : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  ideal_multiplicity_le : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (prime_ideal_matrix_lift f i).Monic

namespace PolynomialFamilyData

variable {γ σ ν η ζ φ : Type} (𝒜 : PolynomialFamilyData γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)

def PolynomialTraceRealization : Prop :=
  ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (eval_sum_variables_1 c x 𝒜.D) →
    evaluate_specialized_polynomial c x Θ 𝒜.W = 0 →
    IsUnit (evaluate_specialized_polynomial c x Θ (Polynomial.derivative 𝒜.W)) ∧
      ∀ f i, evaluate_specialized_polynomial c x (evaluate_specialized_polynomial c x Θ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.prime_ideal_matrix_lift f i) = 0

def IsForm_1 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
    (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S)
    (Y : η → S) (Z : WittCoordinateLift p ζ S) (β : S), IsUnit ((eval_sum_variables_1 c x 𝒜.D).coeff 0) →
    witt_congruent n (evaluate_specialized_polynomial c x Θ 𝒜.W) 0 →
    (∀ i, (eval_sum_variables_1 c x 𝒜.D).coeff 0 * Y i = (evaluate_specialized_polynomial c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, witt_congruent n (eval_sum_variables_1 c x 𝒜.D * Z i)
      (evaluate_specialized_polynomial c x (evaluate_specialized_polynomial c x Θ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.adjoint_conjugate_bracket_coordinates f i))) →
    (eval_sum_variables_1 c x 𝒜.D).coeff 0 * β = (evaluate_specialized_polynomial c x Θ (𝒜.be f)).coeff 0 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R

variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)

def cast_rational_coordinates (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)

def source_embedding_value (f : φ) (i : η) : L :=
  evaluate_specialized_polynomial c (cast_rational_coordinates t L) ϑ (𝒜.y f i) / eval_sum_variables_1 c (cast_rational_coordinates t L) 𝒜.D

def field_generator (f : φ) : L :=
  evaluate_specialized_polynomial c (cast_rational_coordinates t L) ϑ (𝒜.be f) / eval_sum_variables_1 c (cast_rational_coordinates t L) 𝒜.D

def target_embedding_value (f : φ) (i : ζ) : L := evaluate_specialized_polynomial c (cast_rational_coordinates t L) ϑ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)

def transported_embedding_value (f : φ) (i : ζ) : L :=
  evaluate_specialized_polynomial c (cast_rational_coordinates t L) (𝒜.target_embedding_value c t ϑ f i) (𝒜.adjoint_conjugate_bracket_coordinates f i) /
    eval_sum_variables_1 c (cast_rational_coordinates t L) 𝒜.D

end PolynomialFamilyData

def dedekind_field_condition_13 : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν]
    [Fintype η] [Fintype ζ] [Fintype φ] (𝒜 : PolynomialFamilyData γ (σ ⊕ ν) η ζ φ) (infinite_place_bounds_1 k : ℕ), 0 < k →
    𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.prime_ideal_matrix_lift f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J →
      (∀ g, Q * w_arith.derivation_finset_prod (c g) ≤ J) → 𝒜.PolynomialTraceRealization c → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
      eval_sum_variables_1 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (eval_sum_variables_1 c t)).Separable) →
      M ≠ 0 → w_arith.derivation_finset_prod M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes)
        (cls : Nat.Primes → φ) (w : Nat.Primes → number_field_prime_space L) (τ : L →+* ℂ),
        Nat.card (L ≃ₐ[ℚ] L) ≤ δ →
        (𝒜.W.map (eval_sum_variables_1 c (PolynomialFamilyData.cast_rational_coordinates t L))).Splits →
        (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (eval_sum_variables_1 c (PolynomialFamilyData.cast_rational_coordinates t L))).Splits) →
        evaluate_specialized_polynomial c (PolynomialFamilyData.cast_rational_coordinates t L) ϑ 𝒜.W = 0 →
        (∀ f, 𝒜.field_generator c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) →
        ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, height_one_prime_extension_condition (w q) q ∧ (∀ i, (w q).valuation L (𝒜.source_embedding_value c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.transported_embedding_value c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.ideal_multiplicity_le (cls q) = false → δ < (q : ℕ) ∧
            ∀ i, local_element_condition (w q) (𝒜.target_embedding_value c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.source_embedding_value c t ϑ 𝒜.inf i)‖) ≤ J) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.transported_embedding_value c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (local_valuation_weight (w q) q (𝒜.field_generator c t ϑ (cls q)) - 1 -
            if 𝒜.ideal_multiplicity_le (cls q) then (C * (infinite_place_bounds_1 + 1) : ℝ) else 0) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝒜.field_generator c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
            (R : φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧
              R f ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) infinite_place_bounds_1 ∧ 𝒜.IsForm_1 c p n f Q₀ (R f)) →
        tuple_height_bound_1 κ m J fun l => t (.inl l)

structure ParametricPolynomialPresentation (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  normalized_coordinate_ratio : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  algebraic_of_affine_coordinates : ∀ β, rk β ≤ s
  adjoin_bound_of_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

namespace ParametricPolynomialPresentation

variable {γ Φ B : Type} {s : ℕ} (𝓜 : ParametricPolynomialPresentation γ s Φ B) (c : γ → ℤ)

def optional_coordinate_values {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)

def PolynomialTraceRealization : Prop :=
  ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (eval_sum_variables_1 c T 𝓜.dl) →
    evaluate_specialized_polynomial c T Θ 𝓜.W = 0 →
    (∀ f, eval_sum_variables_1 c T 𝓜.dl * v f = evaluate_specialized_polynomial c T Θ (𝓜.el f)) →
    IsUnit (evaluate_specialized_polynomial c T Θ (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, v f * v (𝓜.inv f) = 1 ∧
      evaluate_specialized_polynomial c T (evaluate_specialized_polynomial c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_sum_variables_1 c (𝓜.optional_coordinate_values v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_sum_variables_1 c (𝓜.optional_coordinate_values v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          eval_sum_variables_1 c (𝓜.optional_coordinate_values v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

variable {L : Type} [Field L] [NumberField L]

def value_1 (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evaluate_specialized_polynomial c (fun i => (t i : L)) ϑ (𝓜.el f) / eval_sum_variables_1 c (fun i => (t i : L)) 𝓜.dl

open Classical in
def local_parameter_weight (t : Fin s → ℚ) (ϑ : L) (w : number_field_prime_space L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.value_1 c t ϑ (𝓜.fr β i)) = 1 then 0 else 1

end ParametricPolynomialPresentation

def uniform_exponent_height_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B) (k : ℕ),
    0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J →
      (∀ g, Q * w_arith.derivation_finset_prod (c g) ≤ J) → 𝓜.PolynomialTraceRealization c → (∀ i, Height.logHeight₁ (t i) ≤ k * J) →
      eval_sum_variables_1 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (eval_sum_variables_1 c t)).Separable) →
      E ≠ 0 → Q * w_arith.derivation_finset_prod E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → number_field_prime_space L)
        (β : Nat.Primes → B) (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k →
        (𝓜.W.map (eval_sum_variables_1 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (eval_sum_variables_1 c fun i => (t i : L))).Splits) →
        evaluate_specialized_polynomial c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, height_one_prime_extension_condition (w q) q ∧
          (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, local_element_condition (w q) (𝓜.value_1 c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (local_valuation_weight (w q) q (𝓜.value_1 c t ϑ (𝓜.normalized_coordinate_ratio (β q))) -
            𝓜.local_parameter_weight c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.value_1 c t ϑ (𝓜.normalized_coordinate_ratio βi))‖ →
        tuple_height_bound_1 κ m J t

end ExplicitBounds_1.IntegralPolynomialModel
