module
public import P.AnalyticCoordinateData_M99312

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition

def polynomial_interpolation_condition : Prop := GrowthDualityHypotheses → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : AnalyticCoordinateData K n (α ⊕ β))
  (I : Mat_100 fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ weight_filtration_1 p _ K 1 b →
  sum_coordinate_data p K n den ^ e * A - C * Y ∈ wronskian_bounds_of_group_data p K n (θ + 1 : ℕ) b (rel p K n den num) * weight_filtration_1 p _ K 1 b → finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ →
  sum_coordinate_data p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ associated_submodule_2 p K n b (rel p K n den num)) *
      weight_filtration_1 p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def exists_finsupp_finite_place_exponents {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def null_membership_of_filtered_product_conditions : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : AnalyticCoordinateData K n ι) (u : φ → AnalyticCoordinateData K n ι) (𝒳 : Submodule K (AnalyticCoordinateData K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 k → a ∈ weight_filtration_1 p _ K 1 1 → g ∈ weight_filtration_1 p _ K 1 k → t ∈ weight_filtration_1 p _ K 1 1 →
  w ∈ weight_filtration_1 p _ K 1 1 → h ∈ weight_filtration_1 p _ K 1 k → ℓ ∈ weight_filtration_1 p _ K 1 1 → ℓ ∈ weight_filtration_1 p _ K τ (γ 2) → 𝒳 ≤ weight_filtration_1 p _ K 1 k → 𝒳 ≤ weight_filtration_1 p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_filtration_1 p _ K 1 k, X - u f * B ∈ weight_filtration_1 p _ K 1 k ∧ X - u f * B ∈ weight_filtration_1 p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ associated_submodule_2 p K n k r) * weight_filtration_1 p _ K 1 k → ℓ - (t * h + v * w) ∈ associated_submodule_2 p K n k r →
  ℓ ∈ null p K n k' r τ γ (exists_finsupp_finite_place_exponents v u) 3
def negligible_height_homogeneous_relation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ associated_submodule_2 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (integer_witt_lift p K z) (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def polynomial_coordinate_hypothesis_1 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ derivation_finset_prod (1 + a * d ^ E) ∧ derivation_finset_prod (1 + a * d ^ E) ≤ X + E * derivation_finset_prod d + 2 ∧ derivation_finset_prod a ≤ X + 1
def matrix_image_polynomial_specialization_condition : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, derivation_finset_prod (F.coeff a) ≤ A) → (∀ l, derivation_finset_prod (z l) ≤ B) → derivation_finset_prod (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev polynomial_variable_index_1 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def weighted_degree_descent : Prop := logarithmic_field_height_error_bound → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (polynomial_variable_index_1 σ κ))
  (_ : DecidableEq (polynomial_variable_index_1 σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, derivation_finset_prod (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ derivation_finset_prod v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ has_negligible_height κ m J H ∧ eval x H = 0) →
    ∃ (t : polynomial_variable_index_1 σ κ → ℤ) (w y : polynomial_variable_index_1 σ κ → polynomial_variable_index_1 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ derivation_finset_prod (Matrix.of y).det ≤ C * derivation_finset_prod v ∧
      ∀ b i, derivation_finset_prod (y b i) ≤ derivation_finset_prod v - J / (4 * m) ∧ derivation_finset_prod (t b) ≤ derivation_finset_prod v ∧ derivation_finset_prod (w b i) ≤ derivation_finset_prod v
def finite_height_parameters (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → has_negligible_height k Q J den → (∀ l, has_negligible_height k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, derivation_finset_prod (z (.inl (u f))) / J → M ≠ 0 → derivation_finset_prod M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ,
      FilteredLocalRepresentation p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ has_negligible_height κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def exists_filtered_coordinate_subspace (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : AnalyticCoordinateData K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    sum_coordinate_data p K n (β := β) den ≠ 0 → FilteredLocalRepresentation p K n den num e u k P → ∃ 𝒳, FilteredCoordinateSubspace p K n den num e u a t κ E k' P 𝒳

def polynomial_variable_index_condition (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (polynomial_variable_index_1 σ κ)] [DecidableEq (polynomial_variable_index_1 σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, derivation_finset_prod (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ derivation_finset_prod v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ has_negligible_height κ m J H ∧ eval x H = 0) →
    ∃ (t : polynomial_variable_index_1 σ κ → ℤ) (w y : polynomial_variable_index_1 σ κ → polynomial_variable_index_1 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ derivation_finset_prod (Matrix.of y).det ≤ C * derivation_finset_prod v ∧
      ∀ b i, derivation_finset_prod (y b i) ≤ derivation_finset_prod v - J / (4 * m) ∧ derivation_finset_prod (t b) ≤ derivation_finset_prod v ∧ derivation_finset_prod (w b i) ≤ derivation_finset_prod v

abbrev FilteredNilpotentSystem (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ polynomial_variable_index_1 σ κ ⊕ polynomial_variable_index_1 σ κ × polynomial_variable_index_1 σ κ ⊕ polynomial_variable_index_1 σ κ × polynomial_variable_index_1 σ κ)
abbrev CanonicalAnticommutationRelations (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ polynomial_variable_index_1 σ κ × polynomial_variable_index_1 σ κ)
def substitution_degree_bound (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def period_family_condition : Prop := GrowthDualityHypotheses → null_membership_of_filtered_product_conditions → negligible_height_homogeneous_relation → polynomial_coordinate_hypothesis_1 → matrix_image_polynomial_specialization_condition →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ weighted_coefficient_identity_1 h_arg_3000 integral_transform_congruence : ℕ)
    [Fintype (polynomial_variable_index_1 σ κ)] [DecidableEq (polynomial_variable_index_1 σ κ)], 0 < n → 0 < k → 0 < m →
    exists_filtered_coordinate_subspace (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → polynomial_variable_index_condition σ κ m k J₁ C₁ →
    relation_complexity_condition (FilteredNilpotentSystem α β σ κ) (CanonicalAnticommutationRelations β σ κ) (Option φ) n 3 weighted_coefficient_identity_1 h_arg_3000 integral_transform_congruence → substitution_degree_bound k κ E k' m C₁ (k * (k * t + 1)) ≤ weighted_coefficient_identity_1 →
    finite_height_parameters α β σ φ n k κ m (h_arg_3000 + J₁ + k * Fintype.card α + 4 * integral_transform_congruence + 1) (2 * integral_transform_congruence + 1)

def polynomial_substitution_condition_3 : Prop := null_membership_of_filtered_product_conditions → negligible_height_homogeneous_relation → polynomial_coordinate_hypothesis_1 → matrix_image_polynomial_specialization_condition → weighted_degree_descent → arithmetic_coeff_condition

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def polynomial_coordinate_conclusion : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → has_negligible_height k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → Bou_100 k m J t
def witt_weight_filtration_membership : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → has_negligible_height k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  has_negligible_height k' Q J (rename e F * monomial a 1) ∧ has_negligible_height k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def multivariate_polynomial_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ derivation_finset_prod N ≤ Fintype.card ι * B ∧ (∀ l, derivation_finset_prod (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def ParameterFamilyControl : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      derivation_finset_prod (u f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (A f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (B f) ≤ derivation_finset_prod b ∧ derivation_finset_prod (lam f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (mu f) ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, derivation_finset_prod (u f)
def polynomial_evaluation_condition_5 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev IndependentTriple (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev linear_transform_condition (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def compare_compatible_matrix_images (σ ν : Type) (T : Finset φ) : MvPolynomial (IndependentTriple σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def o097893 (σ : Type) (f : Option φ) : MvPolynomial (IndependentTriple σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def auxiliary_relation_polynomial_2 : MvPolynomial (IndependentTriple σ ν φ) ℤ := rename .inl (hom k D) * (o097893 bi σ none * compare_compatible_matrix_images σ ν Finset.univ)
def relation_polynomial_2 : linear_transform_condition ζ φ → MvPolynomial (IndependentTriple σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * o097893 bi σ none * compare_compatible_matrix_images σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (compare_compatible_matrix_images σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * o097893 bi σ (some f) * X (.inr (.inl none)) ^ a
      else o097893 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def polynomial_growth_principle : Prop := GrowthDualityHypotheses → polynomial_coordinate_conclusion → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n σ)
    (R : Option φ → AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weight_filtration_1 p _ _ 1 k → (∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧ local_atlas_condition p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, FilteredLocalRepresentation p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p (auxiliary_relation_polynomial_2 k D bi)) (fun l => up p (relation_polynomial_2 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weight_filtration_1 p _ _ τ (t₀ * (n * k : ℕ))
def finite_parameter_condition_2 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n σ)
    (R : Option φ → AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weight_filtration_1 p _ _ 1 k → (∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧ local_atlas_condition p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, FilteredLocalRepresentation p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p (auxiliary_relation_polynomial_2 k D bi)) (fun l => up p (relation_polynomial_2 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weight_filtration_1 p _ _ τ (t₀ * (n * k : ℕ))

def period_growth_bound_1 (n k k' h_le_1771 h_le_3116 h_arg_2747 period_growth_bounds : ℕ) : ℕ :=
  8 * (n * k + 2) * (h_arg_2747 + 1) * (h_le_1771 + h_le_3116 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * period_growth_bounds + n * k + 3

def arithmetic_parameters_of_finite_height : Prop := polynomial_coordinate_conclusion → witt_weight_filtration_membership → multivariate_polynomial_condition_1 → ParameterFamilyControl → polynomial_evaluation_condition_5 → matrix_image_polynomial_specialization_condition →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' h_le_1158 κ m h_arg_8124 h_loc_19311 : ℕ),
    0 < n → 0 < k → finite_parameter_condition_2 σ ν ζ φ n k k' →
    finite_height_parameters (IndependentTriple σ ν φ) (linear_transform_condition ζ φ) (Option σ) φ n h_le_1158 κ m h_arg_8124 h_loc_19311 →
    period_growth_bound_1 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ h_le_1158 →
    arithmetic_parameter_condition_2 σ ν ζ φ n k κ m (h_arg_8124 + h_le_1158 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * h_loc_19311 + 1)
      (3 * h_loc_19311 + 2 * n * k ^ 2 + 1)

def polynomial_growth_condition_5 : Prop := arithmetic_parameters_of_finite_height → polynomial_coordinate_conclusion → witt_weight_filtration_membership → multivariate_polynomial_condition_1 → ParameterFamilyControl → polynomial_evaluation_condition_5 → matrix_image_polynomial_specialization_condition → polynomial_growth_principle → polynomial_reduction_condition_8

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
