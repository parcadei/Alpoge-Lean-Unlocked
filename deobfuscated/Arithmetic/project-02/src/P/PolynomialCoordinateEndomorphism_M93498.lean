module
public import P.NumberFieldPolynomialHypothesis_M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

def polynomial_coordinate_endomorphism (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    Pol_101 K (fun _ : ι × Fin d => n) →ₐ[K] Pol_101 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) * exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a))

def coordinate_endomorphism_monomial_mem_weight_space : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : Mat_100 (fun _ : ι × Fin d => n)),
    polynomial_coordinate_endomorphism p K ι d n c (monomial a 1) ∈ weighted_polynomial_subspace p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (finrank_adjoin_le_card_of_galois_labels p (fun q => ω q.1) a)

def number_field_polynomial_condition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : WittCoordinateLift p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (polynomial_coordinate_endomorphism p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def arithmetic_polynomial_degree_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    polynomial_coordinate_endomorphism p K ι d n c (disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K (X q)) =
      disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def map_null_le_of_span_compatibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : Pol_101 K (fun _ : ν => n) →ₐ[K] Pol_101 K (fun _ : ν => n)) (r : WittCoordinateLift p κ (Pol_101 K fun _ : ν => n))
    (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → Pol_101 K fun _ : ν => n),
    (weight_filtration_1 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_filtration_1 p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (weight_filtration_1 p (fun _ : ν => n) K 1 k ⊓ weight_filtration_1 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : ν => n) K 1 k' ⊓ weight_filtration_1 p (fun _ : ν => n) K τ' (γ' j)) →
    (associated_submodule_2 p K n k r).map ψ.toLinearMap ≤ associated_submodule_2 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def arithmetic_polynomial_system_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    weight_filtration_1 p (fun _ : ν => n) K 1 k ⊓ weight_filtration_1 p (fun _ : ν => n) K τ γ ≤
      weight_filtration_1 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def map_associated_submodule_le_of_coeff_eq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : Pol_101 K (fun _ : ν => n) →ₐ[K] Pol_101 K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : WittCoordinateLift p (κ × Fin d) (Pol_101 K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (associated_submodule_2 p K n k r).map ψ.toLinearMap ≤ associated_submodule_2 p K n k r'

def witt_coeff_coordinate_change_formula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
    MonicFieldPresentation F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (exists_homogeneous_substitution (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ' (i, b))).coeff j

def norm_polynomial_eq_product_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
    MonicFieldPresentation F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def arithmetic_coordinates_of_polynomial_bounds : Prop :=
  coordinate_endomorphism_monomial_mem_weight_space → number_field_polynomial_condition_18 → arithmetic_polynomial_degree_condition_1 → map_null_le_of_span_compatibility → arithmetic_polynomial_system_condition → map_associated_submodule_le_of_coeff_eq → witt_coeff_coordinate_change_formula → norm_polynomial_eq_product_condition → arithmetic_coordinate_condition_1

def simple_root_lifts_to_witt_vector : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : PrimeLocalAnalysis.padic_matrix_set_transform p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def witt_norm_factorization_of_polynomial_condition : Prop := simple_root_lifts_to_witt_vector → witt_embedding_product_norm_condition

end w_arith
