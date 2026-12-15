module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M98485
public import P.MatrixDeterminantCondition_M94055
public import P.PolynomialAtlasEstimate_M34892

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev AnalyticCoordinateData (ι : Type) : Type := Pol_101 K fun _ : ι => n
def witt_vector_mv_polynomial_eval {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : AnalyticCoordinateData K n σ →ₐ[K] AnalyticCoordinateData K n ι := ev K _ fun s => exists_universal_support_polynomial p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : WittCoordinateLift p β (AnalyticCoordinateData K n (α ⊕ β)) := fun l =>
  witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den * exists_universal_support_polynomial p _ K (.inr l) - witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)
def sum_coordinate_data : AnalyticCoordinateData K n (α ⊕ β) := (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def flag_vanishing_condition (A : AnalyticCoordinateData K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (α ⊕ β) S),
  (witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_vector_mv_polynomial_eval p K (x ∘ .inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def wronskian_bounds_of_group_data {ι κ : Type} (t : ℝ) (k : ℕ) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) : Submodule K (AnalyticCoordinateData K n ι) :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 t ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def witt_inverse_coeff_clearing_condition : Prop := ∀ {ι : Type} (c : ℕ) (Isr_100 : WittVector p (AnalyticCoordinateData K n ι)), 0 < n → Isr_100.coeff 0 ≠ 0 →
  (∀ j < n, Isr_100.coeff j ∈ weight_filtration_1 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (AnalyticCoordinateData K n ι)), WittVector.map (algebraMap _ _) Isr_100 * E = 1 → ∀ j < n,
    ∃ B ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Isr_100.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def finite_pair_condition [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  sum_coordinate_data p K n (β := β) den ≠ 0 → ∃ T : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = sum_coordinate_data p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_filtration_1 p _ K τ γ →
      T A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
      sum_coordinate_data p K n den ^ (n * (b - t)) * T A ∈ wronskian_bounds_of_group_data p K n t b (rel p K n den num) * weight_filtration_1 p _ K 1 (b + n * c * b : ℕ)
def witt_weight_filtration_derivative_bound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : Mat_100 fun _ : ι => n) (A : AnalyticCoordinateData K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ wronskian_bounds_of_group_data p K n t k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (F i)) * weight_filtration_1 p _ K 1 b →
  D p K I A ∈ wronskian_bounds_of_group_data p K n (t - finrank_adjoin_le_card_of_galois_labels p 1 I) k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (F i)) * weight_filtration_1 p _ K 1 (b + c * k)
def witt_coordinate_filtered_span_condition : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : AnalyticCoordinateData K n ι)
  (I : Mat_100 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → finrank_adjoin_le_card_of_galois_labels p 1 I < e →
  let g := (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 I ∧ x = D p K I' (g * A)} * weight_filtration_1 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weight_filtration_1 p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_filtration_1 p _ K 1 (b + c * e)
def polynomial_elimination_condition_8 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weight_filtration_1 p _ K (τ ∘ e) γ → pull p K n e A ∈ weight_filtration_1 p _ K τ γ) ∧
  (∀ I, ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' = finrank_adjoin_le_card_of_galois_labels p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (disjoint_average_norm_dist_bounds p _ K h) = disjoint_average_norm_dist_bounds p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : WittCoordinateLift p κ (AnalyticCoordinateData K n σ)) (r' : WittCoordinateLift p κ' (AnalyticCoordinateData K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, MonicPlaneModel n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (associated_submodule_2 p K n k r).map (pull p K n e).toLinearMap ≤ associated_submodule_2 p K n k r'
def chart_good_locus : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : AnalyticCoordinateData K n ζ), 0 < n → R ∈ weight_filtration_1 p _ K 1 k →
  ∃ R' : AnalyticCoordinateData K n (Option ζ), R' ∈ weighted_polynomial_subspace p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def left_coordinate_data (a : α) : AnalyticCoordinateData K n (α ⊕ β) := (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure FilteredLocalRepresentation {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : AnalyticCoordinateData K n (α ⊕ β)) : Prop where
  deg : P ∈ weight_filtration_1 p _ K 1 k
  loc : ∀ f, ∃ R ∈ weight_filtration_1 p _ K 1 k, flag_vanishing_condition p K n den num (P - left_coordinate_data p K n (u f) * R)
  top : ∃ (Q : AnalyticCoordinateData K n σ) (γ : ℝ) (A : AnalyticCoordinateData K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ weighted_polynomial_subspace p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weight_filtration_1 p _ K 1 k ∧
    flag_vanishing_condition p K n den num (sum_coordinate_data p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure FilteredCoordinateSubspace {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : AnalyticCoordinateData K n (α ⊕ β))
    (𝒳 : Submodule K (AnalyticCoordinateData K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weight_filtration_1 p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weight_filtration_1 p _ K τ γ → 𝒳 ≤ weight_filtration_1 p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_filtration_1 p _ K 1 k', left_coordinate_data p K n (u f) ^ a * B ∈ weight_filtration_1 p _ K 1 k' ∧
    sum_coordinate_data p K n den ^ E * (X - left_coordinate_data p K n (u f) ^ a * B) ∈ associated_submodule_2 p K n k' (rel p K n den num) * weight_filtration_1 p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    sum_coordinate_data p K n den ^ E * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ associated_submodule_2 p K n k' (rel p K n den num)) * weight_filtration_1 p _ K 1 k'
end

def polynomial_moment_hypothesis : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : AnalyticCoordinateData K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    sum_coordinate_data p K n (β := β) den ≠ 0 → FilteredLocalRepresentation p K n den num e u k P → ∃ 𝒳, FilteredCoordinateSubspace p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def ideal_parameter_bound : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → has_negligible_height k Q J den → (∀ l, has_negligible_height k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, derivation_finset_prod (z (.inl (u f))) / J → M ≠ 0 → derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ,
        FilteredLocalRepresentation p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ has_negligible_height κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def GrowthDualityHypotheses : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    finite_pair_condition p K n den num) ∧ witt_weight_filtration_derivative_bound p K n ∧ witt_coordinate_filtered_span_condition p K n ∧ polynomial_elimination_condition_8 p K n ∧ chart_good_locus p K n
def filtered_coordinates_of_growth_duality : Prop := GrowthDualityHypotheses → polynomial_moment_hypothesis
def arithmetic_coeff_condition : Prop := finite_family_finiteness_condition → logarithmic_field_height_error_bound → GrowthDualityHypotheses → polynomial_moment_hypothesis → ideal_parameter_bound
def polynomial_reduction_condition_8 : Prop := GrowthDualityHypotheses → ideal_parameter_bound → indexed_substitution_condition

end w_arith.exists_symplectic_action_with_shift.cartier_image_condition
