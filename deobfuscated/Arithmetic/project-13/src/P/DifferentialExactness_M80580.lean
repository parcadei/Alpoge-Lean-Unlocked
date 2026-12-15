import P.WittCoordinateLift_M74841
import Q.TruncatePowModPrimePower_M43683

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

structure InvertibleGeneratorFrames (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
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
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
      (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  root_mul_prod_inverse_eq_one : jac root = 1
  gen_prod_eq_neg_parent : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  pow_zero_eq : ω 0 = 1
  polynomial_eq_2 : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b,
        aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace InvertibleGeneratorFrames
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

end InvertibleGeneratorFrames

abbrev polynomial_index_family_2 (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def indexed_monomial_value {s m : ℕ} : polynomial_index_family_2 s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def witt_coordinate_assignment {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A)
    (t : Fin s → A) :
    polynomial_index_family_2 s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def graded_vanishing_condition {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : GradedVanishingFiltration R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ configuration_set : MvPolynomial (polynomial_index_family_2 s m) R, (∀ a, configuration_set.coeff a ∈ V) ∧ weighted_polynomial_relation_1 (indexed_monomial_value p) κ configuration_set ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
        (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v =>
          (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (witt_coordinate_assignment p u u' t) configuration_set

def matrix_action_condition_1 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : GradedVanishingFiltration R s m),
  (∀ b, q.coeff b ∈ V) → weighted_polynomial_relation_1 (siegel_family_bound p) W q → graded_vanishing_condition p K V (2 * W) q 0 0 0

def polynomial_order_transfer : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : GradedVanishingFiltration R s m),
  (∀ b, q.coeff b ∈ V) → weighted_polynomial_relation_1 (siegel_family_bound p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    weighted_polynomial_relation_1 (block_coordinate_index p i₀) N (graded_coordinate_endomorphism p R m e i₀ q) → graded_vanishing_condition p K V (4 * W) q e 0 (min N W)

def scalar_extension_condition_2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : GradedVanishingFiltration R s m),
  (∀ b, q.coeff b ∈ V) → weighted_polynomial_relation_1 (siegel_family_bound p) W q → ∀ e : Fin s → ℤ, graded_vanishing_condition p K V (2 * W) q e 1 W

def witt_normalized_pow_mod_prime_pow : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ)
    (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
      (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def weighted_homogenization_eval2_identity : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A)
    (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), weighted_polynomial_relation_1 d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support,
      C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def matrix_action_of_polynomial_relation : Prop := weighted_homogenization_eval2_identity → matrix_action_condition_1 p K

def weighted_polynomial_condition_13 : Prop := witt_normalized_pow_mod_prime_pow p → weighted_homogenization_eval2_identity → polynomial_order_transfer p K

def scalar_extension_of_support_and_relation : Prop := witt_normalized_pow_mod_prime_pow p → weighted_homogenization_eval2_identity → scalar_extension_condition_2 p K

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

end

end

section

namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness

theorem coeff_eq_iff_truncate_eq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ)
    (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x =
        WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem to_nat_mod_prime_power (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat % p ^ m = ((e % (p : ℤ) ^ m).toNat + (-e).toNat) % p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e % (p : ℤ) ^ m).toNat : ℤ) = e % (p : ℤ) ^ m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow,
      Int.emod_add_emod]
  congr 1
  linarith

theorem factor_power_product {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (wed_100 : v ^ P = v ^ (r + N)) (hc : c * a = 1)
    (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * wed_100 - y * c ^ P * u' *
      v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2

theorem ideal_norm_character : ∀ (p : ℕ) [Fact p.Prime], witt_normalized_pow_mod_prime_pow p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have height_cons_one_le_sum : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key height_cons_one_le_sum ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [coeff_eq_iff_truncate_eq] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine factor_power_product (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, MultivariatePolynomial_2.PolynomialIdentities_6.truncate_pow_mod_prime_power height_cons_one_le_sum e.toNat,
        MultivariatePolynomial_2.PolynomialIdentities_6.truncate_pow_mod_prime_power height_cons_one_le_sum (_ + _),
      to_nat_mod_prime_power e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, MultivariatePolynomial_2.truncate_prime_power_eq_one height_cons_one_le_sum]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial

theorem finsupp_weight_eq_sum {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

open MvPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness : w_arith.exists_symplectic_action_with_shift.DifferentialExactness.weighted_homogenization_eval2_identity := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm),
        Finset.prod_pow_eq_pow_sum,
      ← w_arith.exists_symplectic_action_with_shift.DifferentialExactness.finsupp_weight_eq_sum, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

variable (p : ℕ)

def indexed_variable {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (polynomial_index_family_2 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def pair_exponent {s m : ℕ} (v : Fin s × Fin m) : polynomial_index_family_2 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem substitution_variable_eq_monomial {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (indexed_variable p v : MvPolynomial (polynomial_index_family_2 s m) R) = monomial (pair_exponent p v) 1 := by
  simp only [indexed_variable, pair_exponent, X, monomial_pow, one_pow, Finsupp.smul_single_one,
      monomial_mul_monomial,
    mul_one]

theorem weight_substitution_monomial {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (indexed_monomial_value p) (pair_exponent p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [pair_exponent, map_add, Finsupp.weight_apply, indexed_monomial_value, Fin.val_succ]
  ring

theorem polynomial_substitution_eq_sum_monomial {R : Type} [CommRing R] {s m : ℕ} (q : GradedVanishingFiltration R s m) :
    bind₁ (indexed_variable p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • pair_exponent p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, substitution_variable_eq_monomial, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem coeff_bind_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : GradedVanishingFiltration R s m) (hq : ∀ b, q.coeff b ∈ V) (a : polynomial_index_family_2 s m →₀ ℕ) :
    (bind₁ (indexed_variable p) q).coeff a ∈ V := by
  rw [polynomial_substitution_eq_sum_monomial, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem weighted_relation_bind_double {R : Type} [CommRing R] {s m W : ℕ} (q : GradedVanishingFiltration R s m)
    (hW : weighted_polynomial_relation_1 (siegel_family_bound p) W q) :
    weighted_polynomial_relation_1 (indexed_monomial_value p) (2 * W) (bind₁ (indexed_variable p) q) := by
  intro a ha
  rw [polynomial_substitution_eq_sum_monomial] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, weight_substitution_monomial, smul_eq_mul, smul_eq_mul, siegel_family_bound]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

theorem w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness_criterion : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w_arith.exists_symplectic_action_with_shift.DifferentialExactness.matrix_action_of_polynomial_relation p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (w_arith.exists_symplectic_action_with_shift.DifferentialExactness.indexed_variable p) q,
    w_arith.exists_symplectic_action_with_shift.DifferentialExactness.coeff_bind_mem p V q hq,
    w_arith.exists_symplectic_action_with_shift.DifferentialExactness.weighted_relation_bind_double p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [w_arith.exists_symplectic_action_with_shift.DifferentialExactness.indexed_variable, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, w_arith.exists_symplectic_action_with_shift.DifferentialExactness.witt_coordinate_assignment, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]

end

end
