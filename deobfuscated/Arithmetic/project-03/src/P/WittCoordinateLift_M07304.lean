module
public import Q.LinearFactorPowDvdOfWeightGap_M32042
public import P.WittCoordinateLift_M36453

@[expose] public section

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
def aeval_ad_mul_vec_eq_zero_descends {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def witt_polynomial_eval {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations p K A) x P
def exi_110 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure WittPolynomialWitness {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def WittPolynomialWitness.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittPolynomialWitness p K Φ g y ξ) : R := -(E.u * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
def WittPolynomialWitness.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittPolynomialWitness p K Φ g y ξ) : R := -(E.u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
structure FramePoleData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) (g : ℕ) (B : Type) where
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
structure FramePoleData.WittCoordinateLift {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {B : Type} (𝒯 : FramePoleData p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  norm_kronecker_eq_mul : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  sta_101 : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β)) (𝒯.E β h).P).coeff j = 0
def graded_coordinate_endomorphism (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : GradedVanishingFiltration R s m →ₐ[R] GradedVanishingFiltration R s m :=
  aeval fun v => ((exi_110 p (A := GradedVanishingFiltration R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else exi_110 p (A := GradedVanishingFiltration R s m) 1 fun j => X (v.1, j)) : WittVector p (GradedVanishingFiltration R s m))).coeff (v.2 + 1)

def witt_lift_polynomial_condition : Prop := ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
  (Φ : PolynomialGrowthFiltration K R s H) (𝒯 : FramePoleData p K Φ g B), 0 < s → 0 < g → 0 < H → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ (Q : Pol_101 K fun _ : Fin s => m + 1) (q : B → GradedVanishingFiltration R s m), Q ≠ 0 ∧ Q ∈ weight_filtration_1 p _ K 1 (s * (l + c + 1) : ℕ) ∧
    (∀ β, (∀ b, (q β).coeff b ∈ Φ.F (27 * g * s ^ 2 * c * p ^ m)) ∧ weighted_polynomial_relation_1 (siegel_family_bound p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
      ∀ e i₀, weighted_polynomial_relation_1 (block_coordinate_index p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m) (graded_coordinate_endomorphism p R m e i₀ (q β))) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.WittCoordinateLift p K m A) (β : B),
      Ari_102.Pri_101.PolynomialElimination_2.ev K _ (z.x 𝒯.root) Q = z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.coordinate_values β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)


end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
