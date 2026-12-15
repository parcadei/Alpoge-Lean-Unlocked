import P.ExistsMonicDivisionDegreeBound_M40876

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open Polynomial D

section CommonFormallyEtaleHypersurfaceChart
variable {F : Type} [Field F]

def polynomial_tripotent_decomposition (f : F[X]) (n : ℕ) : OrthogonalTripotentDecomposition F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def auxiliary_polynomial_lift (f : F[X]) (n N : ℕ) : (OrthogonalTripotentDecomposition F)[X] := X ^ N - C (polynomial_tripotent_decomposition f n)

theorem homogeneous_polynomial_lift (f : F[X]) (n : ℕ) : (polynomial_tripotent_decomposition f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem eval_homogenization_one {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (polynomial_tripotent_decomposition f n) = f.eval t := by
  rw [polynomial_tripotent_decomposition, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem homogenization_ne_zero {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    polynomial_tripotent_decomposition f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [polynomial_tripotent_decomposition] using h

theorem auxiliary_lift_monic (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (auxiliary_polynomial_lift f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem auxiliary_lift_nat_degree (f : F[X]) (n N : ℕ) : (auxiliary_polynomial_lift f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem auxiliary_etale_chart (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : CommonFormallyEtaleHypersurfaceChart a N (auxiliary_polynomial_lift f (a * N) N) where
  monic := auxiliary_lift_monic f _ hN
  deg := auxiliary_lift_nat_degree f _ N
  hom i hi := by
    rw [auxiliary_polynomial_lift, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | mul_vec_mem_kernel
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (homogeneous_polynomial_lift               f _).neg
    · by_cases nonnegative_scale_3 : i = N
      · subst nonnegative_scale_3
        simp only [ite_true, mul_vec_mem_kernel.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [nonnegative_scale_3, mul_vec_mem_kernel.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem auxiliary_eval_eq_sub {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (auxiliary_polynomial_lift f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [auxiliary_polynomial_lift, eval₂_sub, eval_homogenization_one hn]

end CommonFormallyEtaleHypersurfaceChart

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

private theorem height_neg_1 (x : F) : AbcStatement_1.ht (-x) = AbcStatement_1.ht x := by
  unfold AbcStatement_1.ht; rw [Height.logHeight₁_neg]

private theorem abc_height_nonneg (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_homogenization {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : hP_1 (polynomial_tripotent_decomposition f n) = hU_1 f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold hP_1 hU_1 polynomial_tripotent_decomposition
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem auxiliary_height_le {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    bivariate_coefficient_height (auxiliary_polynomial_lift f n N) ≤ hU_1 f := by
  classical
  have hnn : ∀ P : OrthogonalTripotentDecomposition F, 0 ≤ hP_1 P := fun P => Finset.sum_nonneg fun _ _ => abc_height_nonneg _
  have hsub : (auxiliary_polynomial_lift f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, auxiliary_polynomial_lift, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold bivariate_coefficient_height
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have h_le_4111 : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair h_le_4111]
  have hc0 : (auxiliary_polynomial_lift f n N).coeff 0 = -polynomial_tripotent_decomposition f n := by
    simp [auxiliary_polynomial_lift, coeff_X_pow, h_le_4111]
  have hle_103 : (auxiliary_polynomial_lift f n N).coeff N = 1 := by
    simp [auxiliary_polynomial_lift, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero h_le_4111.symm).ne']
  have hneg : hP_1 (-polynomial_tripotent_decomposition f n) = hP_1 (polynomial_tripotent_decomposition f n) := by
    unfold hP_1
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, height_neg_1]
  have bounded_field_representation_one : hP_1 (1 : OrthogonalTripotentDecomposition F) = 0 := by
    unfold hP_1
    rw [MvPolynomial.support_one]
    simp [AbcStatement_1.ht, Height.logHeight₁_one]
  rw [hc0, hle_103, hneg, bounded_field_representation_one, height_homogenization hn, add_zero]

end number_field_zeta_condition

end ExplicitBounds_1.ArithmeticCoordinates
