module
public import P.CommonFormallyEtaleHypersurfaceChart_M67441
public import P.MemIffSupportWeightLe_M28137

@[expose] public section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def witt_evaluation_submodule {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) : Submodule K S :=
  (weight_filtration_1 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def bounded_adjoin_representation {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ) (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def polynomial_elimination_condition_70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (witt_evaluation_submodule p K n x) ∧ (1 : S) ∈ witt_evaluation_submodule p K n x 0 ∧
    (∀ a b y z, y ∈ witt_evaluation_submodule p K n x a → z ∈ witt_evaluation_submodule p K n x b → y * z ∈ witt_evaluation_submodule p K n x (a + b)) ∧
    (∀ l, bounded_adjoin_representation p K n x 1 (x l)) ∧ (∀ m : ℤ, bounded_adjoin_representation p K n x 0 m) ∧
    (∀ (c : ℕ) a b, bounded_adjoin_representation p K n x c a → bounded_adjoin_representation p K n x c b → bounded_adjoin_representation p K n x c (a + b) ∧ bounded_adjoin_representation p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, bounded_adjoin_representation p K n x c a → bounded_adjoin_representation p K n x c' b → bounded_adjoin_representation p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, bounded_adjoin_representation p K n x c (y l)) →
      witt_evaluation_submodule p K n y k ≤ witt_evaluation_submodule p K n x (c * k)

def polynomial_lifting_property_1 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, bounded_adjoin_representation p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)) → bounded_adjoin_representation p K n x c (WittVector.teichmuller p u) →
    bounded_adjoin_representation p K n x c' θ

def polynomial_parametrization_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ witt_evaluation_submodule p K n x ((c + 1) * k : ℕ)

def sum_mem_witt_submodule_of_const_base_change : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ witt_evaluation_submodule p K n x k

def weighted_norm_mul_le {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def InnerProductRingAction : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : Pol_101 K fun _ : ζ => n) (y : Ω),
    (∀ i, (weighted_norm_mul_le ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_filtration_1 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, weighted_norm_mul_le ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_evaluation_submodule p K n x k'

def root_derivative_power_sum_in_coefficients : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, weighted_norm_mul_le ε i ^ E

def weighted_norm_specialization_condition : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j = (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def witt_splitting_of_separable_reduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i => (Θ i).coeff 0

def FieldTuple : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] (x : WittCoordinateLift p (σ ⊕ ν) Ω) (β : WittVector p Ω)
      (Z : WittCoordinateLift p ζ Ω), let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)
      Function.Injective (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x) → (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, eval_nested_mv_polynomial c' x 𝒜.D * Z i = eval_polynomial_mv_polynomial c' x 0 (𝒜.z f i)) → eval_nested_mv_polynomial c' x 𝒜.D * β = eval_polynomial_mv_polynomial c' x 0 (𝒜.β f) →
      ∃ y ∈ witt_evaluation_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n Z k,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k, 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure TrivialPolynomialReduction {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : SeparatingFormFamily γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (eval_nested_mv_polynomial c x ℬ.D) →
    let χ := eval_nested_mv_polynomial c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f, IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, eval_nested_mv_polynomial c x ℬ.D * β = eval_polynomial_mv_polynomial c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, eval_nested_mv_polynomial c x ℬ.D * Z w = eval_polynomial_mv_polynomial c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) * (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) = (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := eval_nested_mv_polynomial c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      eval_nested_mv_polynomial c x ℬ.D ≠ 0

def polynomial_identity_condition : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), ∃ ℬ, TrivialPolynomialReduction 𝒜 M τ ℬ

def integer_mv_polynomial_size_bound {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop := ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, weighted_norm_mul_le ε i ^ E

def witt_polynomial_atlas_condition {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ weight_filtration_1 p (fun _ : ζ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : WittCoordinateLift p ζ S), eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 →
        (∀ i, eval_nested_mv_polynomial c' x 𝒜.D * Z i = eval_polynomial_mv_polynomial c' x Θ (𝒜.z f i)) → eval_nested_mv_polynomial c' x 𝒜.D * β = eval_polynomial_mv_polynomial c' x Θ (𝒜.β f) →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ Z R

def exists_filtered_singular_etale_chart : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.IsIntegralPlanePresentation I → integer_mv_polynomial_size_bound E τ → TrivialPolynomialReduction 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) f Q₀, graded_configuration_bound I c → witt_polynomial_atlas_condition 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k', ℬ.CommonFormallyEtaleHypersurfaceChart p n c f Q₀ R'

def polynomial_iteration_condition : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (M E : ℕ)
  τ ℬ (d e : ℕ) (δ C : ℝ), 0 < E → 𝒜.IsIntegralPlanePresentation I → integer_mv_polynomial_size_bound E τ → TrivialPolynomialReduction 𝒜 M τ ℬ →
    ℬ.invariant_family_growth I d e δ C → 𝒜.invariant_family_growth I d e δ C

def inner_product_ring_action_of_polynomial_charts : Prop := polynomial_elimination_condition_70 → polynomial_lifting_property_1 → polynomial_parametrization_condition_1 → sum_mem_witt_submodule_of_const_base_change → InnerProductRingAction
def polynomial_elimination_condition_78 : Prop := polynomial_elimination_condition_70 → InnerProductRingAction → weighted_norm_specialization_condition → witt_splitting_of_separable_reduction → FieldTuple → exists_filtered_singular_etale_chart

theorem arithmetic_scheme_of_form_and_lift (sum : root_derivative_power_sum_in_coefficients) (base : polynomial_identity_condition) (form : exists_filtered_singular_etale_chart) (lift : polynomial_iteration_condition) : separated_basis_arithmetic_scheme_condition := by
  intro h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d _ hn exists_unique_adic_variable_lift filtered_piece_le_homogeneous_image δ hδ C
  obtain ⟨M, hM⟩ : ∃ M, ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M := by
    obtain ⟨M₁, h₁⟩ := (Set.finite_range fun f => (𝒜.β f).natDegree).bddAbove
    obtain ⟨M₂, h₂⟩ := (Set.finite_range fun q : φ × ζ => (𝒜.z q.1 q.2).natDegree).bddAbove
    exact ⟨max M₁ M₂, fun f => ⟨le_max_of_le_left (h₁ ⟨f, rfl⟩), fun i => le_max_of_le_right (h₂ ⟨(f, i), rfl⟩)⟩⟩
  obtain ⟨E, k', hE, hk, form⟩ := form 𝒜.W.natDegree M n k hn
  obtain ⟨τ, hτ⟩ := sum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬ⟩ := base γ σ ν ζ φ 𝒜 M τ
  have et' : ℬ.IsIntegralPlanePresentation I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, eval_polynomial_mv_polynomial]
  have h_loc_12718 : ℬ.lift_compatibility I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, g, h₀, he, hg, hR⟩ := filtered_piece_le_homogeneous_image p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM exists_unique_adic_variable_lift hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', g, h₀, he, hg, fun i =>
      ⟨mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  exact lift γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE exists_unique_adic_variable_lift hτ hℬ
    (h γ σ (Option ν) _ φ ℬ I n k' e d (by simp [hℬ.trivial]) hn et' h_loc_12718 δ hδ C)

end w_arith.V.SeparatingFormFamily
