module
public import P.WittCoordinateLift_M07304

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

structure InvertibleGeneratorFrames (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ) (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  algebraic_of_affine_coordinates : ∀ β, rk β ≤ s
  adjoin_bound_of_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  root_mul_prod_inverse_eq_one : jac root = 1
  gen_prod_eq_neg_parent : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  pow_zero_eq : ω 0 = 1
  polynomial_eq_2 : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace InvertibleGeneratorFrames
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

def exists_scaled_comparison_maps (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (β : B) : 𝒜 := M.jac β * ∏ i, M.gen (M.fr β i)

end InvertibleGeneratorFrames

abbrev polynomial_index_family_2 (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def indexed_monomial_value {s m : ℕ} : polynomial_index_family_2 s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def witt_coordinate_assignment {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) :
    polynomial_index_family_2 s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

def InvertibleGeneratorFrames.atlas_exponent_condition {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ) (Q : Pol_101 K fun _ : Fin s => m + 1)
    (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ polynomial_index_family_2 s m) K, weighted_polynomial_relation_1 (Sum.elim 1 0) D R ∧ weighted_polynomial_relation_1 (Sum.elim 0 (indexed_monomial_value p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.exists_scaled_comparison_maps β)).coeff 0 ^ (l * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (witt_coordinate_assignment p u u' t)) R

def comparison_map_specialization_condition : Prop := ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
  (s g ρ l c' : ℕ) (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  ∃ Q : Pol_101 K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ weight_filtration_1 p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧ ∀ β,
    M.atlas_exponent_condition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
    (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
      M.atlas_exponent_condition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
        (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
        (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)) ∧
    ∀ e : Fin s → ℤ, M.atlas_exponent_condition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1 ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
