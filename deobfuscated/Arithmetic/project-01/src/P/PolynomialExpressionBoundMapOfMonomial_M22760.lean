module

public import P.RationalAdjointSpan_M30052

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace polynomial_data_over_field
open weighted_atlas_transform MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem eq_sum_coefficient_images (m : Mat_100 n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : Mat_100 n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def exists_polynomial_gl_curve_of_nilpotent (m : Mat_100 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem extended_exponent_apply (m : Mat_100 n) (i : Fin 3) : exists_polynomial_gl_curve_of_nilpotent m i = m.1 i := rfl

theorem bounded_exponent_map_injective : Function.Injective (exists_polynomial_gl_curve_of_nilpotent : Mat_100 n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem degree_of_rational_monomial (m : Mat_100 n) : (exists_polynomial_gl_curve_of_nilpotent m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact eq_sum_coefficient_images m

theorem permuted_exponent_sum (σ : Equiv.Perm (Fin 3)) (m : Mat_100 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := eq_sum_coefficient_images m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem polynomial_coefficient_expansion {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : Mat_100 n, monomial (exists_polynomial_gl_curve_of_nilpotent m) (f.coeff (exists_polynomial_gl_curve_of_nilpotent m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : Mat_100 n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : exists_polynomial_gl_curve_of_nilpotent m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (bounded_exponent_map_injective (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, degree_of_rational_monomial])]

def polynomial_expression_bound_map_of_monomials (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def homogeneous_gradient_estimate (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, polynomial_expression_bound_map_of_monomials g r ^ a r

theorem adjoint_matrix_entry (g : Matrix (Fin 3) (Fin 3) K) (m m' : Mat_100 n) :
    induced_adjoint_matrix g n m m' = (homogeneous_gradient_estimate g m'.1).coeff (exists_polynomial_gl_curve_of_nilpotent m) := rfl

theorem is_homogeneous_map_coeff_linear (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (polynomial_expression_bound_map_of_monomials g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem gradient_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : Mat_100 n) : (homogeneous_gradient_estimate g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => polynomial_expression_bound_map_of_monomials g r ^ m.1 r) m.1 fun r _ => by
    simpa using (is_homogeneous_map_coeff_linear g r).pow (m.1 r)
  rwa [eq_sum_coefficient_images] at this

theorem linear_generator_single {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : polynomial_expression_bound_map_of_monomials g r = X i := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem product_eq_monomial (m : Mat_100 n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (exists_polynomial_gl_curve_of_nilpotent m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem induced_adjoint_matrix_one : induced_adjoint_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, polynomial_expression_bound_map_of_monomials (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    linear_generator_single (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [adjoint_matrix_entry, homogeneous_gradient_estimate, this, product_eq_monomial, coeff_monomial, Matrix.one_apply, bounded_exponent_map_injective.eq_iff, eq_comm]

theorem aeval_fraction_generators (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (polynomial_expression_bound_map_of_monomials γ) (polynomial_expression_bound_map_of_monomials g r) = polynomial_expression_bound_map_of_monomials (g * γ) r := by
  simp only [polynomial_expression_bound_map_of_monomials, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem induced_adjoint_matrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) : induced_adjoint_matrix (g * γ) n = induced_adjoint_matrix γ n * induced_adjoint_matrix g n := by
  ext m m'
  have e : homogeneous_gradient_estimate (g * γ) m'.1 = aeval (polynomial_expression_bound_map_of_monomials γ) (homogeneous_gradient_estimate g m'.1) := by simp only [homogeneous_gradient_estimate, map_prod, map_pow, aeval_fraction_generators]
  rw [adjoint_matrix_entry, e, polynomial_coefficient_expansion (gradient_is_homogeneous g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : Mat_100 n) : Mat_100 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, eq_sum_coefficient_images])

theorem up_apply_1 (i : Fin 3) (m : Mat_100 n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem up_injective_1 (i : Fin 3) : Function.Injective (up i : Mat_100 n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem exists_scaled_weights_with_log_bound {i : Fin 3} {m : Mat_100 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := eq_sum_coefficient_images m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [up_apply_1]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem induced_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : Mat_100 n) :
    induced_adjoint_matrix g (n + 1) (up i m) (up r m') = induced_adjoint_matrix g n m m' := by
  have e₁ : homogeneous_gradient_estimate g (up r m').1 = X i * homogeneous_gradient_estimate g m'.1 := by
    simp only [homogeneous_gradient_estimate, up_apply_1, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, linear_generator_single h, mul_comm]
  have e₂ : exists_polynomial_gl_curve_of_nilpotent (up i m) = Finsupp.single i 1 + exists_polynomial_gl_curve_of_nilpotent m := Finsupp.ext fun k => by
    simp [up_apply_1, Finsupp.single_apply, eq_comm, add_comm]
  rw [adjoint_matrix_entry, adjoint_matrix_entry, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem arithmetic_comp_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : Mat_100 (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : arithmeticAction_1 W (induced_adjoint_matrix g (n + 1)) y ∘ up i = arithmeticAction_1 W (induced_adjoint_matrix g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, binary_map_apply_eq_sum, binary_map_apply_eq_sum]
  refine (Fintype.sum_of_injective (up r) (up_injective_1 r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (exists_scaled_weights_with_log_bound h)), smul_zero]
  · rw [induced_up h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : Mat_100 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_first_coordinate : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_second_coordinate : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_coordinate_eq_sub : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem adjoint_span_ext (σ : Equiv.Perm (Fin 3)) {m m' : Mat_100 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := permuted_exponent_sum σ m
  have := permuted_exponent_sum σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← slice_first_coordinate σ hd r, h, slice_first_coordinate])

theorem algebraic_interpolation_bound (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : Mat_100 n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := permuted_exponent_sum σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, adjoint_span_ext σ (slice_first_coordinate ..) (by rw [slice_coordinate_eq_sub, h])⟩

open Polynomial in
def dehomogenize_ne_zero_of_is_homogeneous (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem nested_coeff_eq (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : Mat_100 n) :
    ((dehomogenize_ne_zero_of_is_homogeneous K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (exists_polynomial_gl_curve_of_nilpotent m) := by
  have e : ∀ (a : Mat_100 n) (c : K), dehomogenize_ne_zero_of_is_homogeneous K τ (monomial (exists_polynomial_gl_curve_of_nilpotent a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [dehomogenize_ne_zero_of_is_homogeneous, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [polynomial_coefficient_expansion hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (adjoint_span_ext τ h₀ h₂)]
    · rfl

def permuted_minor_condition (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem permuted_minor_condition.monomial_specialization (hg : permuted_minor_condition g σ τ h) (a : Fin 3 → ℕ) : dehomogenize_ne_zero_of_is_homogeneous K τ (homogeneous_gradient_estimate g a) =
    Polynomial.monomial (a (σ 2)) (matrix_row_polynomial h 0 ^ a (σ 0) * matrix_row_polynomial h 1 ^ a (σ 1)) := by
  have e : ∀ r, dehomogenize_ne_zero_of_is_homogeneous K τ (polynomial_expression_bound_map_of_monomials g (σ r)) = ![Polynomial.C (matrix_row_polynomial h 0), Polynomial.C (matrix_row_polynomial h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [polynomial_expression_bound_map_of_monomials, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [dehomogenize_ne_zero_of_is_homogeneous, matrix_row_polynomial]
  rw [homogeneous_gradient_estimate, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem permuted_minor_condition.symmetric_power_action_slice (hg : permuted_minor_condition g σ τ h) {d : ℕ} (hd : d ≤ n) (y : Mat_100 n → W) :
    arithmeticAction_1 W (induced_adjoint_matrix g n) y ∘ slice τ hd = arithmeticAction_1 W (symmetric_power_matrix h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', induced_adjoint_matrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (matrix_row_polynomial h 0 ^ m'.1 (σ 0) * matrix_row_polynomial h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [adjoint_matrix_entry, ← nested_coeff_eq τ (gradient_is_homogeneous g m'), hg.monomial_specialization, slice_first_coordinate, slice_coordinate_eq_sub,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, binary_map_apply_eq_sum, binary_map_apply_eq_sum]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_injective σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (algebraic_interpolation_bound σ hd h), zero_smul]
  · rw [e, ite_eq_left (slice_coordinate_eq_sub ..), slice_first_coordinate, slice_second_coordinate]
    rfl

end polynomial_data_over_field
end Ari_102.PrimeLocalAnalysis
