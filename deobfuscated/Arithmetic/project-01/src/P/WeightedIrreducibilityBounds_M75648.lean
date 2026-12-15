import Mathlib
import P.ExistsRingMapsWithNilpotentImages_M59315

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace LinearApproximation

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def exists_monic_division_degree_bound (v : ι → Mie_100 ι) (f : Mie_100 ι) : Mie_100 ι := ∑ j, v j * deriv_eval_eq_sum_linear_coeff_mul_deriv j f
def WeightedIrreducibilityBounds (f : Mie_100 ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def PeriodUniformization (v : ι → Mie_100 ι) (s : Mie_100 ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def lie_word_list_condition (α : ℕ) (L : List (Mie_100 ι)) : Prop := ∀ φ ∈ L, WeightedIrreducibilityBounds φ ∧ ∀ j, deriv_eval_eq_sum_linear_coeff_mul_deriv j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : Mie_100 ι) : Mie_100 κ := fun x => f (x ∘ e)

structure PolynomialListBounds (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (Mie_100 ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (Mie_100 ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ lie_word_list_condition S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → Mie_100 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ EquivariantDomainMap H p) →
      P.card ≤ exists_ring_maps_with_nilpotent_images c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def DerivationEmbeddingInvariance {c : ℕ} (K : PolynomialListBounds c) {A : Type} (S : ℕ) (L : List (Mie_100 ι)) (H : ι → Mie_100 ι) (HomogeneousEliminationData : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ HomogeneousEliminationData → H i (pt a) = 0) ∧ EquivariantDomainMap H (pt a)
def has_normalized_inverse_data {A μ : Type} [Fintype μ] (S : ℕ) (L : List (Mie_100 ι)) (F : μ → Mie_100 ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def PlaneCurveAtInfinity {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def real_function_family_finset_condition {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def alg_of_size_of_invariant_siegel_quot : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (Mie_100 ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → Mie_100 ι) (f : Mie_100 ι) x, exists_monic_division_degree_bound v f x = fderiv ℝ f x fun j => v j x) ∧
    (ProjectiveKobayashiChain α L → lie_word_list_condition α L ∧ (∀ α', α ≤ α' → ProjectiveKobayashiChain α' L) ∧ (∀ L', ProjectiveKobayashiChain α L' → ProjectiveKobayashiChain α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), ProjectiveKobayashiChain α (L.map (pull e))) ∧
    (lie_word_list_condition α L → (∀ f ∈ W L ^ D, WeightedIrreducibilityBounds f ∧ ∀ j, deriv_eval_eq_sum_linear_coeff_mul_deriv j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → Mie_100 ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → Mie_100 ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → exists_monic_division_degree_bound v (H i) = 0) ∧
        ∀ f x, (EquivariantDomainMap (Function.update H a f) x ↔ exists_monic_division_degree_bound v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', PlaneCurveAtInfinity Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images b x) = exists_ring_maps_with_nilpotent_images (a + b) x ∧ (a ≤ b → x ≤ y → exists_ring_maps_with_nilpotent_images a x ≤ exists_ring_maps_with_nilpotent_images b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def uniformization_uniqueness_and_boundary_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → Mie_100 ι), (∀ j, WeightedIrreducibilityBounds (v j)) →
    (∀ (s : Mie_100 ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), WeightedIrreducibilityBounds s → PeriodUniformization v s γ a b → PeriodUniformization v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → Mie_100 ι) (f : Mie_100 ι) (P : Finset (ι → ℝ)), (∀ k, WeightedIrreducibilityBounds (h k)) → WeightedIrreducibilityBounds f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → exists_monic_division_degree_bound v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ PeriodUniformization v (exists_monic_division_degree_bound v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ exists_monic_division_degree_bound v (h k) (γ t) ≠ 0

def exists_germ_in_orbit (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (Mie_100 ι)) (H : ι → Mie_100 ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → ProjectiveKobayashiChain D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ EquivariantDomainMap H p) → P.card ≤ B
def prime_field_condition_10 : Prop := ∀ N D : ℕ, exists_germ_in_orbit N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def periodicity_condition : Prop := ∀ N q D B : ℕ, exists_germ_in_orbit (N + 1) q (4 * (N + 2) * (D + 1)) B → exists_germ_in_orbit N (q + 1) D (6 * (N + 1) * B)

def polynomial_elimination_condition_76 : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def saturated_subfield_valuation_obstruction : Prop :=
  ∀ (c : ℕ) (K : PolynomialListBounds c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (Mie_100 ι)) (H : ι → Mie_100 ι)
    (HomogeneousEliminationData : Finset ι) (F : μ → Mie_100 ι) (pt : A → ι → ℝ) (P : Finset A), DerivationEmbeddingInvariance K S L H HomogeneousEliminationData pt P → has_normalized_inverse_data S L F pt P →
    HomogeneousEliminationData.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (Mie_100 (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → Mie_100 (Option (ι ⊕ ι))) (h_arg_6536 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → Mie_100 (Option (ι ⊕ ι))) (exists_specialization_aeval_ne_zero : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      PlaneCurveAtInfinity (exists_ring_maps_with_nilpotent_images 2 S / ρ ^ 2) P P' ∧ DerivationEmbeddingInvariance K (2 ^ S) L' H' h_arg_6536 exists_specialization_aeval_ne_zero P' ∧ has_normalized_inverse_data (2 ^ S) L' F' exists_specialization_aeval_ne_zero P' ∧ h_arg_6536.card + 1 = HomogeneousEliminationData.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ exists_ring_maps_with_nilpotent_images 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (exists_specialization_aeval_ne_zero a)| ≤ exists_ring_maps_with_nilpotent_images 2 S * ρ ^ (κ + 1)

def polynomial_coefficient_condition_5 : Prop :=
  ∀ (c : ℕ) (K : PolynomialListBounds c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (Mie_100 ι)) (H : ι → Mie_100 ι)
    (HomogeneousEliminationData : Finset ι) (F : μ → Mie_100 ι) (pt : A → ι → ℝ) (P : Finset A), DerivationEmbeddingInvariance K S L H HomogeneousEliminationData pt P → has_normalized_inverse_data S L F pt P →
    HomogeneousEliminationData.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', PlaneCurveAtInfinity (exists_ring_maps_with_nilpotent_images (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      real_function_family_finset_condition ((κ + 1) ^ m) ((2 * exists_ring_maps_with_nilpotent_images (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def modular_matrix_condition_4 : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), real_function_family_finset_condition r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def independent_multiples_small_span_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : Mie_100 ι) (HomogeneousEliminationData : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), WeightedIrreducibilityBounds g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ HomogeneousEliminationData, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ HomogeneousEliminationData → deriv_eval_eq_sum_linear_coeff_mul_deriv i g (pt p) = c i) ∧
        EquivariantDomainMap (fun i x => if i ∈ HomogeneousEliminationData then x i else deriv_eval_eq_sum_linear_coeff_mul_deriv i g x - c i) (pt p)

def indexed_monomial_sum_vanishes_on {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def intermediate_field_valuation_condition : Prop :=
  ∀ (c : ℕ) (K : PolynomialListBounds c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (Mie_100 ι)) (g : Mie_100 ι) (HomogeneousEliminationData : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ HomogeneousEliminationData → 1 ≤ e →
    (2 * e) ^ (HomogeneousEliminationData.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ HomogeneousEliminationData, x i = p i) → x = p) ∧
      ∀ i ∈ insert l HomogeneousEliminationData, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', PlaneCurveAtInfinity (exists_ring_maps_with_nilpotent_images (HomogeneousEliminationData.card + c + 3) S * T ^ (8 * (HomogeneousEliminationData.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        indexed_monomial_sum_vanishes_on ((2 * e) ^ (HomogeneousEliminationData.card + 1)) (insert l HomogeneousEliminationData) P'

def polynomial_evaluation_hypothesis_2 : Prop :=
  ∀ (c : ℕ) (K : PolynomialListBounds c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (Mie_100 ι)) (g : Mie_100 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ OrderedFamilyIso g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ exists_ring_maps_with_nilpotent_images (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure MatrixImplicationChain : Prop where
  alg : alg_of_size_of_invariant_siegel_quot
  exit : uniformization_uniqueness_and_boundary_condition
  pow_mem_span_of_homogeneous : alg_of_size_of_invariant_siegel_quot → prime_field_condition_10
  coeff_inl_false : alg_of_size_of_invariant_siegel_quot → uniformization_uniqueness_and_boundary_condition → periodicity_condition
  linear_approximation_filter : alg_of_size_of_invariant_siegel_quot → prime_field_condition_10 → periodicity_condition → differential_valuation_family_bound
  lan : polynomial_elimination_condition_76
  step : alg_of_size_of_invariant_siegel_quot → uniformization_uniqueness_and_boundary_condition → polynomial_elimination_condition_76 → saturated_subfield_valuation_obstruction
  level_presentation_criterion : alg_of_size_of_invariant_siegel_quot → saturated_subfield_valuation_obstruction → polynomial_coefficient_condition_5
  det : modular_matrix_condition_4
  reg : independent_multiples_small_span_bound
  hyp : alg_of_size_of_invariant_siegel_quot → polynomial_coefficient_condition_5 → modular_matrix_condition_4 → independent_multiples_small_span_bound → intermediate_field_valuation_condition
  linear_approximation_eq : alg_of_size_of_invariant_siegel_quot → independent_multiples_small_span_bound → intermediate_field_valuation_condition → polynomial_evaluation_hypothesis_2
  lie_102 : alg_of_size_of_invariant_siegel_quot → differential_valuation_family_bound → polynomial_evaluation_hypothesis_2 → intermediate_field_valuation_extension_property

theorem arithmetic_growth_of_auxiliary_bounds (l : MatrixImplicationChain) : differential_valuation_family_bound ∧ intermediate_field_valuation_extension_property ∧ polynomial_evaluation_hypothesis_2 :=
  have k := l.linear_approximation_filter l.alg (l.pow_mem_span_of_homogeneous l.alg) (l.coeff_inl_false l.alg l.exit)
  have c := l.linear_approximation_eq l.alg l.reg (l.hyp l.alg (l.level_presentation_criterion l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.lie_102 l.alg k c, c⟩

end

end LinearApproximation
