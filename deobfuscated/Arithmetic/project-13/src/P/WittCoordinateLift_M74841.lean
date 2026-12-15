import Q.LinearFactorPowDvdOfWeightGap_M32042
import P.WittCoordinateLift_M36453

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure PolynomialGrowthFiltration (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev GradedVanishingFiltration (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def block_coordinate_index {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def siegel_family_bound {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def aeval_ad_mul_vec_eq_zero_descends {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def witt_polynomial_eval {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations p K A) x P
def exi_110 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure WittPolynomialWitness {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) (g : ℕ) (y : R)
    (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def WittPolynomialWitness.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : WittPolynomialWitness p K Φ g y ξ) : R :=
        -(E.u * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
structure FramePoleData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) (g : ℕ)
    (B : Type) where
  ξ : B → Fin s → R
  coordinate_values : B → Fin s → R
  inv : ∀ β i, ξ β i * coordinate_values β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ coordinate_values β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  algebraic_of_affine_coordinates : ∀ β, rk β ≤ s
  adjoin_bound_of_root : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → WittPolynomialWitness p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  root_mul_prod_inverse_eq_one : jac root = 1
  gen_prod_eq_neg_parent : ∀ β h, jac β = jac (par β) * (E β h).M
structure FramePoleData.WittCoordinateLift {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ}
    {B : Type} (𝒯 : FramePoleData p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  norm_kronecker_eq_mul : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  sta_101 : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β))
      (𝒯.E β h).P).coeff j = 0
def graded_coordinate_endomorphism (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    GradedVanishingFiltration R s m →ₐ[R] GradedVanishingFiltration R s m :=
  aeval fun v => ((exi_110 p (A := GradedVanishingFiltration R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else exi_110 p (A := GradedVanishingFiltration R s m) 1 fun j => X (v.1, j)) :
        WittVector p (GradedVanishingFiltration R s m))).coeff (v.2 + 1)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
