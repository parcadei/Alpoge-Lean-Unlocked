import P.Value_M93817
import P.MatrixDeterminantCondition_M79129

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev polynomial_coordinate_index (ι : Type) : Type := Pol_101 K fun _ : ι => n

def witt_vector_mv_polynomial_eval {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
  eval₂Hom (WittVector.map (algebraMap K S)) x

def torus_approximation_of_linear_maps {σ ι : Type} (e : σ → ι) : polynomial_coordinate_index K n σ →ₐ[K] polynomial_coordinate_index K n ι :=
  ev K _ fun s => exists_universal_support_polynomial p _ K (e s)

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def right_witt_coordinate_lift : WittCoordinateLift p β (polynomial_coordinate_index K n (α ⊕ β)) := fun l =>
  witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den * exists_universal_support_polynomial p _ K (.inr l) -
    witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)

def sum_variable_polynomial : polynomial_coordinate_index K n (α ⊕ β) :=
  (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)

def vanishes_on_witt_graph (A : polynomial_coordinate_index K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (α ⊕ β) S),
    (witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0 ≠ 0 →
    (∀ l, witt_vector_mv_polynomial_eval p K (x ∘ .inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ .inl) (num l)) →
    ev K _ x A = 0

def witt_coordinate_submodule {ι κ : Type} (t : ℝ) (k : ℕ) (r : WittCoordinateLift p κ (polynomial_coordinate_index K n ι)) :
    Submodule K (polynomial_coordinate_index K n ι) :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 t ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k).map
    (ev K (fun _ : κ => n) r).toLinearMap

def finite_pair_condition [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
    sum_variable_polynomial p K n (β := β) den ≠ 0 →
    ∃ T : polynomial_coordinate_index K n (α ⊕ β) →ₗ[K] polynomial_coordinate_index K n (α ⊕ β),
      (∀ N A, T (torus_approximation_of_linear_maps p K n .inl N * A) = torus_approximation_of_linear_maps p K n .inl N * T A) ∧
      T 1 = sum_variable_polynomial p K n den ^ (n * t) ∧
      (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
        A ∈ weight_filtration_1 p _ K τ γ → T A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
      ∀ (b : ℕ) A, t ≤ b → A ∈ weight_filtration_1 p _ K 1 b → vanishes_on_witt_graph p K n den num A →
        sum_variable_polynomial p K n den ^ (n * (b - t)) * T A ∈
          witt_coordinate_submodule p K n t b (right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 (b + n * c * b : ℕ)

def witt_weight_filtration_derivative_bound : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ) (I : Mat_100 fun _ : ι => n) (A : polynomial_coordinate_index K n ι), (∀ i, (F i).totalDegree ≤ c) →
    A ∈ witt_coordinate_submodule p K n t k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (F i)) * weight_filtration_1 p _ K 1 b →
    D p K I A ∈ witt_coordinate_submodule p K n (t - finrank_adjoin_le_card_of_galois_labels p 1 I) k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (F i)) *
      weight_filtration_1 p _ K 1 (b + c * k)

def polynomial_degree_condition_57 : Prop :=
  ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : polynomial_coordinate_index K n ι)
    (I : Mat_100 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → finrank_adjoin_le_card_of_galois_labels p 1 I < e →
    let g := (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) F).coeff 0 ^ p ^ (n - 1)
    g ^ e * D p K I A ∈
        Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 I ∧ x = D p K I' (g * A)} *
          weight_filtration_1 p _ K 1 (c * e : ℕ) ∧
      ∀ (a : ℕ) (b : ℝ), A ∈ weight_filtration_1 p _ K 1 b →
        D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_filtration_1 p _ K 1 (b + c * e)

def witt_submodule_map_le_of_injective : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
    (∀ (τ : ι → ℝ) γ A, A ∈ weight_filtration_1 p _ K (τ ∘ e) γ → torus_approximation_of_linear_maps p K n e A ∈ weight_filtration_1 p _ K τ γ) ∧
    (∀ I, ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' = finrank_adjoin_le_card_of_galois_labels p 1 I ∧
      ∀ A, torus_approximation_of_linear_maps p K n e (D p K I A) = D p K I' (torus_approximation_of_linear_maps p K n e A)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) A,
      ev K _ x (torus_approximation_of_linear_maps p K n e A) = ev K _ (x ∘ e) A) ∧
    (∀ h, torus_approximation_of_linear_maps p K n e (disjoint_average_norm_dist_bounds p _ K h) = disjoint_average_norm_dist_bounds p _ K (rename e h)) ∧
    ∀ {κ κ' : Type} (e' : κ → κ') (r : WittCoordinateLift p κ (polynomial_coordinate_index K n σ))
      (r' : WittCoordinateLift p κ' (polynomial_coordinate_index K n ι)) (k : ℕ), Function.Injective e' →
      (∀ i, witt_congruent n (WittVector.map (torus_approximation_of_linear_maps p K n e).toRingHom (r i)) (r' (e' i))) →
      (w_arith.associated_submodule_2 p K n k r).map (torus_approximation_of_linear_maps p K n e).toLinearMap ≤ w_arith.associated_submodule_2 p K n k r'

def pow_mul_specialization_lift : Prop :=
  ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : polynomial_coordinate_index K n ζ), 0 < n → R ∈ weight_filtration_1 p _ K 1 k →
    ∃ R' : polynomial_coordinate_index K n (Option ζ), R' ∈ weighted_polynomial_subspace p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
      ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S),
        (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def left_variable (a : α) : polynomial_coordinate_index K n (α ⊕ β) :=
  (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)

structure FilteredPolynomialDivisibility {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ)
    (P : polynomial_coordinate_index K n (α ⊕ β)) : Prop where
  deg : P ∈ weight_filtration_1 p _ K 1 k
  loc : ∀ f, ∃ R ∈ weight_filtration_1 p _ K 1 k,
    vanishes_on_witt_graph p K n den num (P - left_variable p K n (u f) * R)
  top : ∃ (Q : polynomial_coordinate_index K n σ) (γ : ℝ) (A : polynomial_coordinate_index K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧
    Q ∈ weighted_polynomial_subspace p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weight_filtration_1 p _ K 1 k ∧
    vanishes_on_witt_graph p K n den num (sum_variable_polynomial p K n den ^ j *
      torus_approximation_of_linear_maps p K n (fun s => .inl (e s)) Q - torus_approximation_of_linear_maps p K n .inl A * P)

structure WeightedSubspaceBounds {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ)
    (P : polynomial_coordinate_index K n (α ⊕ β)) (𝒳 : Submodule K (polynomial_coordinate_index K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weight_filtration_1 p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ →
    P ∈ weight_filtration_1 p _ K τ γ → 𝒳 ≤ weight_filtration_1 p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_filtration_1 p _ K 1 k', left_variable p K n (u f) ^ a * B ∈ weight_filtration_1 p _ K 1 k' ∧
    sum_variable_polynomial p K n den ^ E * (X - left_variable p K n (u f) ^ a * B) ∈
      w_arith.associated_submodule_2 p K n k' (right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    sum_variable_polynomial p K n den ^ E * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ w_arith.associated_submodule_2 p K n k' (right_witt_coordinate_lift p K n den num)) * weight_filtration_1 p _ K 1 k'

end

def polynomial_model_condition_2 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β]
      [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
      (P : polynomial_coordinate_index K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e →
      den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
      sum_variable_polynomial p K n (β := β) den ≠ 0 → FilteredPolynomialDivisibility p K n den num e u k P →
      ∃ 𝒳, WeightedSubspaceBounds p K n den num e u a t κ E k' P 𝒳

abbrev witt_polynomial_ring (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) :
    MvPolynomial α (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :=
  MvPolynomial.map (Int.castRingHom _) F

def weighted_coeff_condition : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ)
      (num : β → MvPolynomial α ℤ) (e : σ → α) (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → Function.Injective e →
      (∀ l, w_arith.derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → w_arith.has_negligible_height k Q J den → (∀ l,
          w_arith.has_negligible_height k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) →
      Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, w_arith.derivation_finset_prod (z (.inl (u f))) / J → M ≠ 0 → w_arith.derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ,
        FilteredPolynomialDivisibility p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (witt_polynomial_ring p den) (fun l => witt_polynomial_ring p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ w_arith.has_negligible_height κ m J H ∧
        eval (fun s => z (.inl (e s))) H = 0

def polynomial_tower_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), finite_pair_condition p K n den num) ∧
    witt_weight_filtration_derivative_bound p K n ∧ polynomial_degree_condition_57 p K n ∧ witt_submodule_map_le_of_injective p K n ∧ pow_mul_specialization_lift p K n

def presentation_ideal_bound : Prop :=
  w_arith.exists_symplectic_action_with_shift.Core.finite_family_finiteness_condition → logarithmic_field_height_error_bound → polynomial_tower_condition → polynomial_model_condition_2 → weighted_coeff_condition

def polynomial_presentation_condition_2 : Prop := polynomial_tower_condition → weighted_coeff_condition → dedekind_prime_condition_33

end ExplicitBounds_1.IntegralPolynomialModel
