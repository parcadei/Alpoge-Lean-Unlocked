import Q.LinearFactorPowDvdOfWeightGap_M32042
import P.WittCoordinateLift_M36453

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure MultiplicativeAlgebraFiltration_1 (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  space : ℕ → Submodule K R
  mono : Monotone space
  one_mem : (1 : R) ∈ space 0
  mul_mem : ∀ {a b x y}, x ∈ space a → y ∈ space b → x * y ∈ space (a + b)
  finite : ∀ D, Module.Finite K (space D) ∧ Module.finrank K (space D) ≤ H * (D + 1) ^ s

abbrev polynomial_coordinate_ring (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R

def relation_coefficient {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ :=
  if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0

def prime_local_pole_data {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)

def eval_witt_polynomial {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P

def eval_witt_polynomial_1 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations p K A) x P

def witt_of_head_tail {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with
    | 0 => x₀
    | j + 1 => if h : j < m then y ⟨j, h⟩ else 0

structure WittPolynomialWitness_1 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : MultiplicativeAlgebraFiltration_1 K R s H)
    (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  total_degree_lt : P.totalDegree < g
  mem : y ∈ Φ.space 1 ∧ (∀ i, ξ i ∈ Φ.space 1) ∧ u ∈ Φ.space 1 ∧ u' ∈ Φ.space 1
  hom_103 : eval_witt_polynomial p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  mul_eval_pderiv_eq_one : u * eval_witt_polynomial p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  mul_eval_pderiv_eq_one_1 :
    u' * eval_witt_polynomial p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1

def WittPolynomialWitness_1.witt_witness_value {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : MultiplicativeAlgebraFiltration_1 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittPolynomialWitness_1 p K Φ g y ξ) : R :=
  -(E.u * eval_witt_polynomial p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))

def WittPolynomialWitness_1.witt_witness_value_1 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : MultiplicativeAlgebraFiltration_1 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittPolynomialWitness_1 p K Φ g y ξ) : R :=
  -(E.u' * eval_witt_polynomial p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))

structure FilteredUnitFamily {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : MultiplicativeAlgebraFiltration_1 K R s H)
    (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  coordinate_values : B → Fin s → R
  inv : ∀ β i, ξ β i * coordinate_values β i = 1 ∧ ξ β i ∈ Φ.space 1 ∧ coordinate_values β i ∈ Φ.space 1
  root : B
  parent : B → B
  depth : B → ℕ
  depth_le : ∀ β, depth β ≤ s
  depth_root : depth root = 0
  pos : B → Fin s
  exchange : ∀ β, β ≠ root → WittPolynomialWitness_1 p K Φ g (ξ (parent β) (pos β)) (ξ β)
  step : ∀ β h, depth (parent β) < depth β ∧ (exchange β h).i₀ = pos β ∧
    ∀ i ≠ pos β, ξ (parent β) i = ξ β i
  jac : B → R
  root_mul_prod_inverse_eq_one : jac root = 1
  gen_prod_eq_neg_parent : ∀ β h, jac β = jac (parent β) * (exchange β h).witt_witness_value

structure FilteredUnitFamily.WittCoordinatePoint {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : MultiplicativeAlgebraFiltration_1 K R s H} {g : ℕ} {B : Type} (𝒯 : FilteredUnitFamily p K Φ g B) (m : ℕ) (A : Type)
    [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  coeff_zero : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  coeff_eq : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.parent β) i).coeff j = (x β i).coeff j
  exchange_coeff_eq_zero : ∀ β h, ∀ j ≤ m, (eval_witt_polynomial_1 p K
    (fun o : Option (Fin s) => o.elim (x (𝒯.parent β) (𝒯.pos β)) (x β))
      (𝒯.exchange β h).P).coeff j = 0

def variable_substitution (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    polynomial_coordinate_ring R s m →ₐ[R] polynomial_coordinate_ring R s m :=
  aeval fun v => ((witt_of_head_tail p (A := polynomial_coordinate_ring R s m) 1 (fun j => X (i₀, j)) ^
      (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else witt_of_head_tail p (A := polynomial_coordinate_ring R s m) 1 fun j => X (v.1, j)) :
      WittVector p (polynomial_coordinate_ring R s m))).coeff (v.2 + 1)

def weighted_polynomial_condition_15 : Prop :=
  ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
    (Φ : MultiplicativeAlgebraFiltration_1 K R s H) (𝒯 : FilteredUnitFamily p K Φ g B), 0 < s → 0 < g → 0 < H →
    2 * 2 ^ l ≤ p → 100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    let m := 2 ^ l; let c := 4 * c'
    ∃ (Q : Pol_101 K fun _ : Fin s => m + 1) (q : B → polynomial_coordinate_ring R s m), Q ≠ 0 ∧
      Q ∈ weight_filtration_1 p _ K 1 (s * (l + c + 1) : ℕ) ∧
      (∀ β, (∀ b, (q β).coeff b ∈ Φ.space (27 * g * s ^ 2 * c * p ^ m)) ∧
        weighted_polynomial_relation_1 (prime_local_pole_data p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
        ∀ e i₀, weighted_polynomial_relation_1 (relation_coefficient p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m)
          (variable_substitution p R m e i₀ (q β))) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.WittCoordinatePoint p K m A) (β : B),
        Ari_102.Pri_101.PolynomialElimination_2.ev K _ (z.x 𝒯.root) Q =
          z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
            eval₂ z.f.toRingHom
              (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.coordinate_values β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)

end ExplicitBounds_1.IntegralPolynomialModel
