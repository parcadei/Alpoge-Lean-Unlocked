module
public import P.DerivationEvaluationChainRule_M86687

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.rational_shadow_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem exists_linear_substitution_coeffs (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.extended_substitution c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    eval_polynomial_mv_polynomial c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) - (e 𝒮.B m - eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      eval_polynomial_mv_polynomial c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [MonicPolynomialSystem.extended_substitution, MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem extended_substitution_sub (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim z y) l - 𝒮.extended_substitution c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := exists_linear_substitution_coeffs 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem updated_determinant_identity (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim z y) l * 𝒮.row_100 c t ϑ I -
        ∑ i, 𝒮.extended_substitution c t ϑ (Sum.elim z y) (I i) * 𝒮.row_100 c t ϑ (Function.update I i l) =
      𝒮.extended_substitution c t ϑ (Sum.elim z y') l * 𝒮.row_100 c t ϑ I -
        ∑ i, 𝒮.extended_substitution c t ϑ (Sum.elim z y') (I i) * 𝒮.row_100 c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have h_loc_8800 : 𝒮.row_100 c t ϑ I = M.det := rfl
  have h_loc_12675 : ∀ i, 𝒮.row_100 c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold MonicPolynomialSystem.row_100
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have h_loc_16502 : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.extended_substitution c t ϑ (Sum.elim z y) l' =
      𝒮.extended_substitution c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← extended_substitution_sub 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [h_loc_12675, h_loc_8800, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← h_loc_16502, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem extended_substitution_mul_det (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (wed_100 : ∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim z y) l * 𝒮.row_100 c t ϑ I =
      𝒮.extended_substitution c t ϑ (Sum.elim z y') l * 𝒮.row_100 c t ϑ I -
        ∑ i, 𝒮.extended_substitution c t ϑ (Sum.elim z y') (I i) * 𝒮.row_100 c t ϑ (Function.update I i l) := by
  rw [← updated_determinant_identity 𝒮 c t ϑ I z y y' l]
  simp [wed_100]

end Linear

section pair_compatibility_polynomial_criterion
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (arithmetic_analytic_parametrization_base_change : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) (fun i => X (some i)))) (X none)

def exi_109 {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem eval_rename_option {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ h = aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change h) := by
  unfold eval_polynomial_mv_polynomial exi_109 subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [eval_nested_mv_polynomial]
    · intro i; cases i <;> simp [eval_nested_mv_polynomial]
  · simp

def specialize_auxiliary_polynomial (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst arithmetic_analytic_parametrization_base_change (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def substitute_coefficients_1 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  specialize_auxiliary_polynomial arithmetic_analytic_parametrization_base_change ζ h * subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative 𝒮.W) - subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative h) * specialize_auxiliary_polynomial arithmetic_analytic_parametrization_base_change ζ 𝒮.W

theorem sum_eval_nested_derivatives {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * eval_polynomial_mv_polynomial (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (exi_109 t ϑ) (specialize_auxiliary_polynomial arithmetic_analytic_parametrization_base_change ζ h) := by
  simp [specialize_auxiliary_polynomial, map_sum, eval_rename_option]

omit [Fintype σ] [DecidableEq σ] in
theorem fiber_sum_of_derivative_ne_zero {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.finsum_over_fiber_eq_base_add_ite (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative 𝒮.W)) = aeval (exi_109 t ϑ) (substitute_coefficients_1 𝒮 arithmetic_analytic_parametrization_base_change ζ h) := by
  have e := sum_eval_nested_derivatives arithmetic_analytic_parametrization_base_change t ϑ ζ
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, eval_rename_option] at *
  rw [e, e, substitute_coefficients_1, map_sub, map_mul, map_mul]
  field_simp

def auxiliary_option_poly : MvPolynomial (Option (Fin s)) k :=
  subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative 𝒮.W) * subst arithmetic_analytic_parametrization_base_change 𝒮.B * ∏ l, subst arithmetic_analytic_parametrization_base_change (𝒮.A l)

def substitution_coordinate_polynomial (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (substitute_coefficients_1 𝒮 arithmetic_analytic_parametrization_base_change ζ (𝒮.A l) * subst arithmetic_analytic_parametrization_base_change 𝒮.B - substitute_coefficients_1 𝒮 arithmetic_analytic_parametrization_base_change ζ 𝒮.B * subst arithmetic_analytic_parametrization_base_change (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst arithmetic_analytic_parametrization_base_change (𝒮.A l')

theorem extended_substitution_mul_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ (algebraMap k S ∘ ζ) l * aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) =
      aeval (exi_109 t ϑ) (substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change ζ l) := by
  have height_bound_prod := Finset.mul_prod_erase Finset.univ (fun l => aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [auxiliary_option_poly, map_mul, map_prod] at hP
  rw [← height_bound_prod] at hP
  have hw : aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := fiber_sum_of_derivative_ne_zero 𝒮 arithmetic_analytic_parametrization_base_change t ϑ ζ (𝒮.A l) hw
  have hB := fiber_sum_of_derivative_ne_zero 𝒮 arithmetic_analytic_parametrization_base_change t ϑ ζ 𝒮.B hw
  simp only [MonicPolynomialSystem.extended_substitution, auxiliary_option_poly, substitution_coordinate_polynomial, eval_rename_option, map_mul, map_sub, map_prod]
  rw [← height_bound_prod, ← hA, ← hB]
  field_simp

def augmented_index_polynomial (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem auxiliary_option_eval_formula {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.row_100 (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ I * aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ s =
      aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (exi_109 t ϑ)) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ s = (aeval (exi_109 t ϑ)) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [MonicPolynomialSystem.row_100, augmented_index_polynomial, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, extended_substitution_mul_aeval 𝒮 arithmetic_analytic_parametrization_base_change t ϑ _ hP]

def indexed_substitution_polynomial_1 (scaled_product_le : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Sum.elim scaled_product_le 0) l * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I -
    ∑ i, substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Sum.elim scaled_product_le 0) (I i) * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Function.update I i l)

theorem extended_substitution_of_auxiliary_root {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (scaled_product_le : γ → k)
    (hP : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (wed_100 : ∀ j, 𝒮.extended_substitution (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k S ∘ scaled_product_le) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.extended_substitution (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k S ∘ scaled_product_le) y) l *
        aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) =
      aeval (exi_109 t ϑ) (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change scaled_product_le I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ scaled_product_le) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim scaled_product_le 0 := by
    funext x; cases x <;> simp
  have hC := extended_substitution_mul_det 𝒮 (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ I (algebraMap k S ∘ scaled_product_le) y 0 wed_100 l
  rw [hw0] at hC
  have hm := auxiliary_option_eval_formula 𝒮 arithmetic_analytic_parametrization_base_change t ϑ hP
  have hn := extended_substitution_mul_aeval 𝒮 arithmetic_analytic_parametrization_base_change t ϑ (Sum.elim scaled_product_le 0) hP
  have hsum : ∑ i, aeval (exi_109 t ϑ) (substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Sum.elim scaled_product_le 0) (I i)) *
      aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Function.update I i l)) =
      (aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ s * aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change)) *
        ∑ i, 𝒮.extended_substitution (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ (algebraMap k S ∘ Sum.elim scaled_product_le 0) (I i) *
          𝒮.row_100 (algebraMap k S ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [indexed_substitution_polynomial_1, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ s * aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change)) * hC

end pair_compatibility_polynomial_criterion

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def exists_homogeneous_substitution (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def cyc_100 (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), exists_homogeneous_substitution M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem eval_homogenization_eq_scaled_aeval_1 (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (exists_homogeneous_substitution M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [exists_homogeneous_substitution, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : m.degree ≤ M := (le_totalDegree hm).trans hp
  have height_bound_prod : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [height_bound_prod, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel exists_weighted_homogeneous_monic_relation, pow_add, Nat.add_sub_cancel]
  field_simp

theorem map_cyclotomic_size_bound (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (cyc_100 Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), cyc_100, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, eval_homogenization_eq_scaled_aeval_1 φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem total_degree_coeff_mul_le_1 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem total_degree_coeff_prod_le_2 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact total_degree_coeff_mul_le_1 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem total_degree_coeff_mul_pow_le {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem monic_mul_pow_of_nat_degree_le {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem eval_monic_eq_pow_add_sum_1 (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.rational_shadow_condition
