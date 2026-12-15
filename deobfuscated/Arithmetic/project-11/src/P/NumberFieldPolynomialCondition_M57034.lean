import P.StableLiftFamilySucc_M45421
import P.ExistsDenominatorOfPolynomialRelation_M70909

noncomputable section
namespace ExplicitBounds_1.ArithmeticPolynomials

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module _root_.AbcStatement_1
    height_bound_with_error.is_adapted_family
open Fintype (card)
variable (G : ℕ → ℕ)

def parametric_polynomial_condition (g : ℕ) {γ ι ζ φ : Type} (𝒜 : ParametricPolynomialData γ ι ζ φ) : Prop :=
  w_arith.V.EffectiveForm_1.Bounded_1 g 𝒜.D ∧ w_arith.V.EffectiveForm_1.height_polynomial_bound g 𝒜.W ∧
    (∀ f i, w_arith.V.EffectiveForm_1.height_polynomial_bound g (𝒜.z f i)) ∧ ∀ f, w_arith.V.EffectiveForm_1.height_polynomial_bound g (𝒜.β f)

def invariant_family_estimate_1 {γ σ ν ζ φ : Type} (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishes_on_ideal I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → eval_sum_vars c t 𝒜.D ≠ 0 → eval_parameter_polynomial c t ϑ 𝒜.W = 0 →
      (∀ f, eval_parameter_polynomial c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (eval_parameter_polynomial c t ϑ (𝒜.z (b w) i) / eval_sum_vars c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (eval_parameter_polynomial c t ϑ (𝒜.z (a v) i) / eval_sum_vars c t 𝒜.D) ≤ 1) →
      δ * J ≤ place_selection_height
          (fun f => eval_parameter_polynomial c t ϑ (𝒜.β f) / eval_sum_vars c t 𝒜.D) a b →
      tuple_height_bound_1 e (r * J) fun l => t (.inl l)

def _root_.w_arith.V.EffectiveForm_1.FiniteIndexData.arithmetic_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.OpenFlagRestriction I → 𝒜.lift_compatibility I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    parametric_polynomial_condition g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ invariant_family_estimate_1 𝒜 I d e δ C r ρ

def weighted_witt_fraction_bound_transfer : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  witt_polynomial_weight_bound p K n den num e u τ γ κ k →
    weighted_witt_fraction_bound p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def twisted_representation_of_specialization : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  w_arith.V.EffectiveForm_1.Bounded_1 g den →
  (∀ l, w_arith.V.EffectiveForm_1.Bounded_1 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * w_arith.derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      IntegralPolynomialModel.sum_variable_polynomial p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    bounded_integral_coordinates_1 κ (r * J) fun i => z (.inl (e i))

def number_field_height_condition_4 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  w_arith.V.EffectiveForm_1.Bounded_1 g den →
  (∀ l, w_arith.V.EffectiveForm_1.Bounded_1 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      witt_polynomial_weight_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    bounded_integral_coordinates_1 κ (r * J) fun i => z (.inl (e i))

def number_field_degree_condition_29 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    w_arith.translated_modular_norm.number_field_log_bound F ≤ ρ * J → (∀ l, w_arith.translated_modular_norm.lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w_arith.translated_modular_norm.lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → w_arith.derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) ∧
      ∀ Q ∈ w_arith.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def bounded_weight_filtration_recurrence : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) (g : IntegralPolynomialModel.polynomial_coordinate_index K n ι)
  (h ℓ t w v : Fin d → IntegralPolynomialModel.polynomial_coordinate_index K n ι), g ∈ weight_filtration_1 p _ K 1 c →
  (∀ i, h i ∈ weight_filtration_1 p _ K 1 c ∧ ℓ i ∈ weight_filtration_1 p _ K 1 c ∧ t i ∈ weight_filtration_1 p _ K 1 c ∧ w i ∈ weight_filtration_1 p _ K 1 c ∧
    v i ∈ weight_filtration_1 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → IntegralPolynomialModel.polynomial_coordinate_index K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weight_filtration_1 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * weight_filtration_1 p _ K 1 k

def bounded_integral_matrix_approximation : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (y i) ≤ Y) → L + Y + C * w_arith.translated_modular_norm.number_field_log_bound F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      w_arith.translated_modular_norm.lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * w_arith.translated_modular_norm.number_field_log_bound F ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (v b i) ≤ 2 * Real.log w

def number_field_polynomial_condition_26 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    w_arith.V.EffectiveForm_1.Bounded_1 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, w_arith.translated_modular_norm.lie_hom_of_commutator (c j) ≤ L) →
    (∀ a, w_arith.translated_modular_norm.lie_hom_of_commutator ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, w_arith.translated_modular_norm.lie_hom_of_commutator (x l) ≤ L) → w_arith.translated_modular_norm.lie_hom_of_commutator (eval_sum_vars c x f) ≤ G g * L

def invariant_family_polynomial_hypothesis : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ w_arith.derivation_finset_prod m + G (finrank ℚ F) * w_arith.translated_modular_norm.number_field_log_bound F

def arithmetic_polynomial_condition_6 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : polynomial_relation_index α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, weighted_witt_fraction_bound p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : WittCoordinateLift p (polynomial_relation_index α β μ × Fin d) K,
      (∀ Q ∈ w_arith.null (ι := polynomial_relation_index α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => exists_universal_support_polynomial p (fun _ : polynomial_relation_index α β μ × Fin d => n) K (l, q.2))
          (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def place_selection_height_inequality : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w_arith.translated_modular_norm.number_field_log_bound F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, w_arith.translated_modular_norm.lie_hom_of_commutator (y f) ≤ ν' ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator U ≤ N * J ∧ M ≠ 0 ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator M ≤ N * w_arith.translated_modular_norm.number_field_log_bound F ∧ w_arith.translated_modular_norm.lie_hom_of_commutator μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + place_selection_height β a b ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ U) + N * w_arith.translated_modular_norm.number_field_log_bound F

def number_field_polynomial_condition_88 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : ParametricPolynomialData γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → parametric_polynomial_condition g 𝒜 →
  ∃ den cof num, w_arith.V.EffectiveForm_1.Bounded_1 (G g) den ∧ w_arith.V.EffectiveForm_1.Bounded_1 (G g) cof ∧
    (∀ l, w_arith.V.EffectiveForm_1.Bounded_1 (G g) (num l)) ∧ CompatiblePolynomialPresentation 𝒜 A e den cof num

def specialized_witt_homogeneous_certificate : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → parametric_polynomial_condition g 𝒜 →
  w_arith.V.EffectiveForm_1.Bounded_1 g den → w_arith.V.EffectiveForm_1.Bounded_1 g cof →
  (∀ l, w_arith.V.EffectiveForm_1.Bounded_1 g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → IntegralPolynomialModel.polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n σ)
      (R : Fin m → φ → IntegralPolynomialModel.polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n ζ)
      (h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p)), h ≠ 0 → h.totalDegree ≤ e →
      disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧
      ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.uniform_atlas_condition p n c f (Q i) (R i f)) →
    ∀ (τ : polynomial_index_family (σ ⊕ ν) φ ⊕ polynomial_index_type_of_two_types ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (polynomial_index_family.exists_denominator_of_polynomial_relation f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      witt_polynomial_weight_bound p _ n (specialize c' den) (fun l => specialize c' (num l)) polynomial_index_family.exists_torsion_scalar_translate
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def uniform_arithmetic_bound_3 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → effective_coset_condition_3 G →
    number_field_degree_condition_29 G'
def uniform_polynomial_condition_10 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → bounded_weight_filtration_recurrence G'
def uniform_height_condition_6 : Prop := IntegralPolynomialModel.polynomial_tower_condition → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' →
    bounded_weight_filtration_recurrence G → arithmetic_polynomial_condition_6 G'
def uniform_degree_condition_4 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_condition_26 G'
def uniform_specialization_condition : Prop := matrix_determinant_condition → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' →
  invariant_family_polynomial_hypothesis G' ∧ bounded_integral_matrix_approximation G'
def uniform_extension_condition_2 : Prop := ideal_element_log_approximation → ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' →
    number_field_degree_condition_29 G → arithmetic_polynomial_condition_6 G → bounded_integral_matrix_approximation G →
    number_field_polynomial_condition_26 G → twisted_representation_of_specialization G'
def effective_arithmetic_bound : Prop := IntegralPolynomialModel.polynomial_tower_condition → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' →
    weighted_witt_fraction_bound_transfer G'
def effective_polynomial_condition : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → weighted_witt_fraction_bound_transfer G →
    number_field_polynomial_condition_26 G → twisted_representation_of_specialization G → number_field_height_condition_4 G'
def effective_height_condition : Prop := ideal_element_log_approximation → exists_common_denominator_with_height_bounds → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' →
    invariant_family_polynomial_hypothesis G → place_selection_height_inequality G'
def effective_degree_condition : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_condition_88 G'
def effective_specialization_condition : Prop := IntegralPolynomialModel.polynomial_tower_condition → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' →
    number_field_polynomial_condition_26 G → specialized_witt_homogeneous_certificate G'
def effective_extension_condition : Prop := exists_common_denominator_with_height_bounds → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' →
    number_field_height_condition_4 G → place_selection_height_inequality G → number_field_polynomial_condition_88 G → specialized_witt_homogeneous_certificate G →
    number_field_polynomial_condition_26 G → w_arith.V.EffectiveForm_1.quot_of_size_height_bound G → w_arith.V.EffectiveForm_1.FiniteIndexData.arithmetic_predicate_condition G' (· = 1)

end ExplicitBounds_1.ArithmeticPolynomials
