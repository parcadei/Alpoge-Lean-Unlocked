module
public import P.PolynomialOrderTransfer_M90796

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

variable (p : ℕ)

def indexed_variable {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (polynomial_index_family_2 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def pair_exponent {s m : ℕ} (v : Fin s × Fin m) : polynomial_index_family_2 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem substitution_variable_eq_monomial {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (indexed_variable p v : MvPolynomial (polynomial_index_family_2 s m) R) = monomial (pair_exponent p v) 1 := by
  simp only [indexed_variable, pair_exponent, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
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

theorem weighted_relation_bind_double {R : Type} [CommRing R] {s m W : ℕ} (q : GradedVanishingFiltration R s m) (hW : weighted_polynomial_relation_1 (siegel_family_bound p) W q) :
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
