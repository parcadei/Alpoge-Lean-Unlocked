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

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : Mat_100 n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def exists_polynomial_gl_curve_of_nilpotent (m : Mat_100 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem extended_exponent_apply (m : Mat_100 n) (i : Fin 3) : exists_polynomial_gl_curve_of_nilpotent m i = m.1 i := rfl

theorem bounded_exponent_map_injective : Function.Injective (exists_polynomial_gl_curve_of_nilpotent : Mat_100 n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem degree_of_rational_monomial (m : Mat_100 n) : (exists_polynomial_gl_curve_of_nilpotent m).degree = n := by
  simp [Finsupp.degree_eq_sum, eq_sum_coefficient_images]

theorem permuted_exponent_sum (σ : Equiv.Perm (Fin 3)) (m : Mat_100 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (eq_sum_coefficient_images m)

theorem polynomial_coefficient_expansion {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : Mat_100 n, monomial (exists_polynomial_gl_curve_of_nilpotent m) (f.coeff (exists_polynomial_gl_curve_of_nilpotent m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : exists_polynomial_gl_curve_of_nilpotent (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [bounded_exponent_map_injective.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ degree_of_rational_monomial m) hd).symm

def polynomial_expression_bound_map_of_monomials (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def homogeneous_gradient_estimate (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, polynomial_expression_bound_map_of_monomials g r ^ a r

theorem adjoint_matrix_entry (g : Matrix (Fin 3) (Fin 3) K) (m m' : Mat_100 n) :
    induced_adjoint_matrix g n m m' = (homogeneous_gradient_estimate g m'.1).coeff (exists_polynomial_gl_curve_of_nilpotent m) := rfl

theorem is_homogeneous_map_coeff_linear (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (polynomial_expression_bound_map_of_monomials g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem gradient_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : Mat_100 n) :
    (homogeneous_gradient_estimate g m.1).IsHomogeneous n := by
  simpa [eq_sum_coefficient_images, homogeneous_gradient_estimate] using IsHomogeneous.prod Finset.univ (fun r => polynomial_expression_bound_map_of_monomials g r ^ m.1 r) _
    fun r _ => (is_homogeneous_map_coeff_linear g r).pow (m.1 r)

theorem linear_generator_single {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    polynomial_expression_bound_map_of_monomials g r = X i := by
  simp [polynomial_expression_bound_map_of_monomials, h, Pi.single_apply]

theorem product_eq_monomial (m : Mat_100 n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (exists_polynomial_gl_curve_of_nilpotent m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem monomial_eq_const_mul_prod (k : Mat_100 n) (c : K) :
    monomial (exists_polynomial_gl_curve_of_nilpotent k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [product_eq_monomial, C_mul_monomial, mul_one]

theorem induced_adjoint_matrix_one : induced_adjoint_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [adjoint_matrix_entry, homogeneous_gradient_estimate, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, product_eq_monomial, coeff_monomial,
    bounded_exponent_map_injective.eq_iff, eq_comm]

theorem aeval_fraction_generators (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (polynomial_expression_bound_map_of_monomials γ) (polynomial_expression_bound_map_of_monomials g r) = polynomial_expression_bound_map_of_monomials (g * γ) r := by
  simp only [polynomial_expression_bound_map_of_monomials, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem induced_adjoint_matrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) :
    induced_adjoint_matrix (g * γ) n = induced_adjoint_matrix γ n * induced_adjoint_matrix g n := by
  ext m m'
  have hc : homogeneous_gradient_estimate (g * γ) m'.1 = ∑ k : Mat_100 n, C ((homogeneous_gradient_estimate g m'.1).coeff (exists_polynomial_gl_curve_of_nilpotent k)) * homogeneous_gradient_estimate γ k.1 := by
    simpa only [map_sum, monomial_eq_const_mul_prod, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aeval_fraction_generators, homogeneous_gradient_estimate] using congrArg (aeval (polynomial_expression_bound_map_of_monomials γ)) (polynomial_coefficient_expansion (gradient_is_homogeneous g m'))
  simp only [adjoint_matrix_entry, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : Mat_100 n) : Mat_100 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, eq_sum_coefficient_images])

theorem up_apply_1 (i : Fin 3) (m : Mat_100 n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem up_injective_1 (i : Fin 3) : Function.Injective (up i : Mat_100 n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [up_apply_1] using congrFun (congrArg Subtype.val h) k

theorem exists_scaled_weights_with_log_bound {i : Fin 3} {m : Mat_100 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, eq_sum_coefficient_images]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem induced_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : Mat_100 n) : induced_adjoint_matrix g (n + 1) (up i m) (up r m') = induced_adjoint_matrix g n m m' := by
  have hcol : homogeneous_gradient_estimate g (up r m').1 = homogeneous_gradient_estimate g m'.1 * X i := by
    simp only [homogeneous_gradient_estimate, up_apply_1, pow_add, Finset.prod_mul_distrib]
    simp [← linear_generator_single h, pow_ite]
  have he : exists_polynomial_gl_curve_of_nilpotent (up i m) = exists_polynomial_gl_curve_of_nilpotent m + Finsupp.single i 1 := by
    ext k
    simp [up_apply_1, Finsupp.single_apply, eq_comm]
  rw [adjoint_matrix_entry, adjoint_matrix_entry, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem arithmetic_comp_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : Mat_100 (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    arithmeticAction_1 W (induced_adjoint_matrix g (n + 1)) y ∘ up i = arithmeticAction_1 W (induced_adjoint_matrix g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, binary_map_apply_eq_sum]
  refine (Fintype.sum_of_injective (up r) (up_injective_1 r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (exists_scaled_weights_with_log_bound h0)), smul_zero]
  · rw [induced_up h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : Mat_100 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_first_coordinate : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_second_coordinate : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_coordinate_eq_sub : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem adjoint_span_ext (σ : Equiv.Perm (Fin 3)) {m m' : Mat_100 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := permuted_exponent_sum σ m
    have := permuted_exponent_sum σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← slice_first_coordinate σ hd r, ← slice_first_coordinate σ hd r', h])

theorem algebraic_interpolation_bound (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : Mat_100 n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := permuted_exponent_sum σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, adjoint_span_ext σ ?_ ?_⟩
  · rw [slice_first_coordinate]
  · rw [slice_coordinate_eq_sub, h]

open Polynomial in
def dehomogenize_ne_zero_of_is_homogeneous (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem permuted_monomial_apply (τ : Equiv.Perm (Fin 3)) (k : Mat_100 n) (c : K) :
    dehomogenize_ne_zero_of_is_homogeneous K τ (monomial (exists_polynomial_gl_curve_of_nilpotent k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [monomial_eq_const_mul_prod, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [dehomogenize_ne_zero_of_is_homogeneous, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem nested_coeff_eq (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : Mat_100 n) : ((dehomogenize_ne_zero_of_is_homogeneous K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (exists_polynomial_gl_curve_of_nilpotent m) := by
  conv_lhs => rw [polynomial_coefficient_expansion hf]
  simp only [map_sum, permuted_monomial_apply, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (adjoint_span_ext τ h0 h2) hk

def permuted_minor_condition (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem permuted_minor_condition.monomial_specialization (hg : permuted_minor_condition g σ τ h) (a : Fin 3 → ℕ) : dehomogenize_ne_zero_of_is_homogeneous K τ (homogeneous_gradient_estimate g a) =
    Polynomial.monomial (a (σ 2)) (matrix_row_polynomial h 0 ^ a (σ 0) * matrix_row_polynomial h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, dehomogenize_ne_zero_of_is_homogeneous K τ (polynomial_expression_bound_map_of_monomials g (σ j)) =
      ![Polynomial.C (matrix_row_polynomial h 0), Polynomial.C (matrix_row_polynomial h 1), Polynomial.X] j := by
    intro j
    rw [polynomial_expression_bound_map_of_monomials, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, dehomogenize_ne_zero_of_is_homogeneous, matrix_row_polynomial, Polynomial.algebraMap_apply]
  rw [homogeneous_gradient_estimate, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem permuted_minor_condition.symmetric_power_action_slice (hg : permuted_minor_condition g σ τ h) {d : ℕ} (hd : d ≤ n) (y : Mat_100 n → W) :
    arithmeticAction_1 W (induced_adjoint_matrix g n) y ∘ slice τ hd = arithmeticAction_1 W (symmetric_power_matrix h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : Mat_100 n), induced_adjoint_matrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (matrix_row_polynomial h 0 ^ m'.1 (σ 0) * matrix_row_polynomial h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [adjoint_matrix_entry, ← nested_coeff_eq τ (gradient_is_homogeneous g m') (slice τ hd r), hg.monomial_specialization,
      slice_coordinate_eq_sub, slice_first_coordinate, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, binary_map_apply_eq_sum, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_injective σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (algebraic_interpolation_bound σ hd h2) hx) fun x => ?_).symm
  simp [slice_first_coordinate, slice_second_coordinate, slice_coordinate_eq_sub, symmetric_power_matrix]

end polynomial_data_over_field
end Ari_102.PrimeLocalAnalysis
