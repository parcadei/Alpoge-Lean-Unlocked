module
public import P.ProjectiveImageCriterion_M90199
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype
open scoped Nat Matrix

section CommonModulusApproximation_1
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem effective_form_bound_mono (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_zero_1 : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0
  exact h i

private theorem bounded_int_const (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h m hm

private theorem bounded_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g P P
  exact h hP

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q
  exact h hP hQ

private theorem bounded_pow_1 (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g P P
  exact h hP k

private theorem degree_height_aeval_le {τ : Type} (hP : Bounded_1 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g' P 0
  exact h hP f hf

private theorem bounded_sum_of_card_le_pow_two {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0
  exact (h s f hf).1

private theorem bounded_finset_prod {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0
  exact (h s f hf).2

private theorem height_bound_option_equiv_1 (R : MvPolynomial (Option σ) ℤ) (hR : Bounded_1 g R) :
    height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h R hR

private theorem bounded_of_option_height_bound_1 (R : MvPolynomial (Option σ) ℤ)
    (hR : height_polynomial_bound g (optionEquivLeft ℤ σ R)) : Bounded_1 (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h R hR

private theorem height_bound_const_of_bounded (hP : Bounded_1 g P) : height_polynomial_bound g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, bounded_zero_1]

private theorem bounded_option_equiv_of_height_bound {p : Polynomial (MvPolynomial σ ℤ)} (hp : height_polynomial_bound g p) :
    Bounded_1 (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  bounded_of_option_height_bound_1 _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem height_bound_of_bounded_option_equiv {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : Bounded_1 g ((optionEquivLeft ℤ σ).symm p)) : height_polynomial_bound g p := by
  simpa using height_bound_option_equiv_1 _ hp

private theorem bounded_nsmul_variable {n : ℕ} (hn : n ≤ g) (i : σ) :
    Bounded_1 (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine mv_polynomial_mul_bounded_add (bounded_int_const _ ?_) (degree_coeff_bound_variable i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end CommonModulusApproximation_1

namespace ProjectiveImageCriterion
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ProjectiveImageCriterion g w)

def integer_coordinate_polynomial (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem constraint_mem_witt_polynomials (l : ι) : M.integer_coordinate_polynomial l ∈ witt_constraint_polynomials w := M.integral_polynomial_eq l

theorem nat_degree_mod_monic_lt (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.equation_monic l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem scaled_power_difference_mem_relation_ideal (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.integer_coordinate_polynomial) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def exists_dual_tangent_expansion (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem tangent_expansion_linear_combination (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.exists_dual_tangent_expansion (fun β => r * a β + r' * a' β) = aeval M.base r * M.exists_dual_tangent_expansion a + aeval M.base r' * M.exists_dual_tangent_expansion a' := by
  simp only [exists_dual_tangent_expansion, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem tangent_expansion_sum_mul {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.exists_dual_tangent_expansion (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.exists_dual_tangent_expansion (fun β => c β j) := by
  simp only [exists_dual_tangent_expansion, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def indexed_monomial_1 (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem prod_remainders_eq_tangent_expansion (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.exists_dual_tangent_expansion (M.indexed_monomial_1 u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.nat_degree_mod_monic_lt l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, indexed_monomial_1, map_prod]

theorem monomial_difference_mem_ideal_pow (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.exists_dual_tangent_expansion (fun β => C c * M.indexed_monomial_1 u β) ∈
      Ideal.span (Set.range M.integer_coordinate_polynomial) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.exists_dual_tangent_expansion (fun β => C c * M.indexed_monomial_1 u β) = C c * M.exists_dual_tangent_expansion (M.indexed_monomial_1 u) := by
    simp only [exists_dual_tangent_expansion, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.exists_dual_tangent_expansion (M.indexed_monomial_1 u) ∈
      Ideal.span (Set.range M.integer_coordinate_polynomial) := by
    rw [← M.prod_remainders_eq_tangent_expansion, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.scaled_power_difference_mem_relation_ideal l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem exists_lead_pow_reduction_mod_span (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.exists_dual_tangent_expansion a ∈ Ideal.span (Set.range M.integer_coordinate_polynomial) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.monomial_difference_mem_ideal_pow u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.tangent_expansion_linear_combination, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.exists_dual_tangent_expansion a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.exists_dual_tangent_expansion a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.exists_dual_tangent_expansion a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.exists_dual_tangent_expansion a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end ProjectiveImageCriterion

private theorem sum_fin_values_le {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace ProjectiveImageCriterion
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ProjectiveImageCriterion g w)

abbrev coordinate_tuple : Fin M.dim → K := fun k => aeval w (M.base k)

theorem aeval_aeval_eq_composite (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.coordinate_tuple p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def polynomial_specialization_hom : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem polynomial_evaluation_tower (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.polynomial_specialization_hom q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem eval_constant_polynomial_1 (p : MvPolynomial (Fin M.dim) ℤ) : M.polynomial_specialization_hom (Polynomial.C p) = aeval M.coordinate_tuple p := by
  rw [polynomial_evaluation_tower, Polynomial.eval₂_C]
  exact M.aeval_aeval_eq_composite p

theorem eval_numerator (l : ι) : M.polynomial_specialization_hom (M.num l) = aeval M.coordinate_tuple M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [polynomial_evaluation_tower, ← h]
  exact congrArg (· * w l) (M.aeval_aeval_eq_composite M.den)

theorem eval_denominator_ne_zero_1 : aeval M.coordinate_tuple M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def cyc_100 (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def modular_matrix_sum (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.cyc_100 β

theorem eval_scaled_tangent_expansion (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.polynomial_specialization_hom (M.modular_matrix_sum a) = aeval M.coordinate_tuple M.den ^ (card ι * g) * aeval w (M.exists_dual_tangent_expansion a) := by
  simp only [modular_matrix_sum, exists_dual_tangent_expansion, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [cyc_100, map_mul, map_pow, map_prod, eval_constant_polynomial_1, eval_numerator, nsmul_eq_mul, map_natCast,
    aeval_X, M.aeval_aeval_eq_composite]
  have hs := sum_fin_values_le β
  set δ := aeval M.coordinate_tuple M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem constraint_mem_iff_minimal_dvd (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.exists_dual_tangent_expansion a ∈ witt_constraint_polynomials w ↔ M.minimal ∣ M.modular_matrix_sum a := by
  rw [← M.polynomial_tower_condition_2, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.polynomial_specialization_hom (M.modular_matrix_sum a) = 0
  rw [eval_scaled_tangent_expansion, mul_eq_zero, or_iff_right (pow_ne_zero _ M.eval_denominator_ne_zero_1)]

end ProjectiveImageCriterion

def polynomial_complexity_bound_4 (g c : ℕ) : ℕ := c * g * g + 1

def quadratic_complexity_parameter (g c : ℕ) : ℕ := c * g * g + g + 1

namespace ProjectiveImageCriterion
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ProjectiveImageCriterion g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cyclotomic_degree_le (β : ι → Fin (g + 1)) : (M.cyc_100 β).natDegree ≤ card ι * g * g := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [← Polynomial.C_pow, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ l, ((Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)).natDegree ≤ (β l : ℕ) * g := by
    intro l
    have h2 := Polynomial.natDegree_C_mul_le (C (M.lead : ℤ)) (M.num l)
    have h3 := (M.size.2.2.2.2.1 l).2.1
    have h4 := Polynomial.natDegree_pow_le (p := Polynomial.C (C (M.lead : ℤ)) * M.num l) (n := (β l : ℕ))
    exact h4.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
  rw [← Finset.sum_mul] at h5
  exact h5.trans (Nat.mul_le_mul_right _ (sum_fin_values_le β))

def model_relation_polynomial (x : (ι → Fin (g + 1)) ⊕ Fin (polynomial_complexity_bound_4 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.cyc_100 β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem auxiliary_polynomial_nat_degree_lt (x : (ι → Fin (g + 1)) ⊕ Fin (polynomial_complexity_bound_4 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.model_relation_polynomial x).natDegree < quadratic_complexity_parameter g (card ι) := by
  have stable_subspace_of_commuting_span := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.cyclotomic_degree_le β)) ?_
    unfold quadratic_complexity_parameter
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold polynomial_complexity_bound_4 at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold quadratic_complexity_parameter
      omega

def presentation_relation : Matrix (Fin (quadratic_complexity_parameter g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (polynomial_complexity_bound_4 g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.cyc_100 β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem presentation_mul_vec_apply (x : (ι → Fin (g + 1)) ⊕ Fin (polynomial_complexity_bound_4 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (quadratic_complexity_parameter g (card ι))) : (M.presentation_relation *ᵥ x) i = (M.model_relation_polynomial x).coeff i := by
  rw [model_relation_polynomial, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, presentation_relation, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem presentation_kernel_iff (x : (ι → Fin (g + 1)) ⊕ Fin (polynomial_complexity_bound_4 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.presentation_relation *ᵥ x = 0 ↔ M.model_relation_polynomial x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < quadratic_complexity_parameter g (card ι)
    · rw [← M.presentation_mul_vec_apply x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.auxiliary_polynomial_nat_degree_lt x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.presentation_mul_vec_apply, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem tangent_expansion_mem_witt_constraints (x : (ι → Fin (g + 1)) ⊕ Fin (polynomial_complexity_bound_4 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.presentation_relation *ᵥ x = 0) : M.exists_dual_tangent_expansion (fun β => x (.inl β)) ∈ witt_constraint_polynomials w := by
  rw [M.constraint_mem_iff_minimal_dvd]
  have h' := sub_eq_zero.mp ((M.presentation_kernel_iff x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [modular_matrix_sum, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_presentation_relation_lift (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.exists_dual_tangent_expansion a ∈ witt_constraint_polynomials w) :
    ∃ s : Fin (polynomial_complexity_bound_4 g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.presentation_relation *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.constraint_mem_iff_minimal_dvd a).mp h
  have exists_weighted_homogeneous_monic_relation : r.natDegree < polynomial_complexity_bound_4 g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [polynomial_complexity_bound_4]
    · have h1 := Polynomial.Monic.natDegree_mul' M.mapped_monic hr0
      have h2 : (M.modular_matrix_sum a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.cyclotomic_degree_le β)
      rw [hr, h1] at h2
      unfold polynomial_complexity_bound_4
      omega
  refine ⟨fun j => r.coeff j, (M.presentation_kernel_iff _).mpr ?_⟩
  have hsum : ∑ j : Fin (polynomial_complexity_bound_4 g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ exists_weighted_homogeneous_monic_relation]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [model_relation_polynomial, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, modular_matrix_sum, sub_self]

end ProjectiveImageCriterion

def polynomial_growth_bound_1 (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def analytic_growth_factor (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def three_parameter_matrix_size_bound (g c : ℕ) : ℕ := g + quadratic_complexity_parameter g c + ((g + 1) ^ c + polynomial_complexity_bound_4 g c) + (g + analytic_growth_factor g c)

def polynomial_elimination_bound_6 (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace ProjectiveImageCriterion
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ProjectiveImageCriterion g w)

theorem bounded_presentation_generator (l : ι) : Bounded_1 (polynomial_growth_bound_1 g) (M.integer_coordinate_polynomial l) := by
  obtain ⟨-, hlead, hbase, -, h_mem_1469, -⟩ := M.size
  rw [integer_coordinate_polynomial, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (h_mem_1469 l).1.1)]
  have h := bounded_sum_of_card_le_pow_two (Finset.range (g + 1)) _ fun i hi => mv_polynomial_mul_bounded_add
    (degree_height_aeval_le ((h_mem_1469 l).1.2 i) M.base hbase)
    (effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (bounded_pow_1 (bounded_nsmul_variable hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cyclotomic_polynomial_height_bound (β : ι → Fin (g + 1)) : height_polynomial_bound (analytic_growth_factor g (card ι)) (M.cyc_100 β) := by
  obtain ⟨-, hlead, -, -, h_mem_1469, -, hden⟩ := M.size
  refine height_bound_of_bounded_option_equiv ?_
  simp only [cyc_100, map_mul, map_pow, map_prod]
  have hC : Bounded_1 g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    bounded_int_const _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have ten_101 : ∀ l, Bounded_1 (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (bounded_pow_1 (mv_polynomial_mul_bounded_add (bounded_option_equiv_of_height_bound (height_bound_const_of_bounded hC)) (bounded_option_equiv_of_height_bound (h_mem_1469 l).2)) _)
  have height_bound_prod := bounded_finset_prod Finset.univ _ fun l _ => ten_101 l
  rw [Finset.card_univ] at height_bound_prod
  have h_loc_23569 := effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (bounded_pow_1 (bounded_option_equiv_of_height_bound (height_bound_const_of_bounded hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact mv_polynomial_mul_bounded_add h_loc_23569 height_bound_prod

theorem presentation_relation_field_condition : projective_point_field_condition (three_parameter_matrix_size_bound g (card ι)) M.presentation_relation := by
  obtain ⟨hdim, -, -, -, -, stable_subspace_of_commuting_span, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold three_parameter_matrix_size_bound
    omega
  · rcases j with β | j
    · exact effective_form_bound_mono (by unfold three_parameter_matrix_size_bound; omega) ((M.cyclotomic_polynomial_height_bound β).2 i)
    · refine effective_form_bound_mono (show g ≤ three_parameter_matrix_size_bound g (card ι) by unfold three_parameter_matrix_size_bound; omega) ?_
      simp only [presentation_relation, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [bounded_neg (stable_subspace_of_commuting_span.2 _), bounded_neg bounded_zero_1]

theorem bounded_tangent_expansion {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, Bounded_1 b (a β)) :
    Bounded_1 (polynomial_elimination_bound_6 g (card ι) b) (M.exists_dual_tangent_expansion a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := bounded_sum_of_card_le_pow_two Finset.univ _ fun β (_ : β ∈ Finset.univ) => mv_polynomial_mul_bounded_add
    (degree_height_aeval_le (ha β) M.base hbase)
    (by
      have := bounded_finset_prod Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (bounded_pow_1 (bounded_nsmul_variable (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end ProjectiveImageCriterion

end w_arith.number_field_absolute_value_condition_33
