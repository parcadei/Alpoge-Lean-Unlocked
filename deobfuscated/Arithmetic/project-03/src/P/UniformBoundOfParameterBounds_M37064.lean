import P.NatDegreeMonicRemainder_M39943
import P.PolynomialSizeNonneg_M66195

noncomputable section
namespace w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem house_one_1 : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem bivariate_height_zero : bivariate_polynomial_height_1 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [bivariate_polynomial_height_1]

private theorem bivariate_height_neg_1 (P : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (-P) = bivariate_polynomial_height_1 P := by
  simp [bivariate_polynomial_height_1, house]

private theorem polynomial_bound_one_le_one : bivariate_polynomial_height_1 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using polynomial_norm_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem bivariate_height_var_pow_le_one (k : ℕ) : bivariate_polynomial_height_1 ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : bivariate_polynomial_height_1 (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [bivariate_polynomial_height_1, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [house_one_1]
  refine (polynomial_norm_pow_le X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem height_const_coeff_le (P : (𝓞 K)[X][X]) (i : ℕ) : bivariate_polynomial_height_1 (C (P.coeff i)) ≤ bivariate_polynomial_height_1 P := by
  rw [bivariate_height_const_eq_sum_house]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using polynomial_size_nonneg P

private theorem bivariate_height_sub_le (P Q : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (P - Q) ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 Q := by
  rw [sub_eq_add_neg, ← bivariate_height_neg_1 Q]
  exact bivariate_polynomial_height_add_le P (-Q)

private theorem bivariate_height_prod_le {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    bivariate_polynomial_height_1 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, bivariate_polynomial_height_1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_bound_one_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polynomial_size_nonneg _))

private theorem height_mod_by_monic_le {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    bivariate_polynomial_height_1 (P %ₘ g) ≤ bivariate_polynomial_height_1 P * (1 + bivariate_polynomial_height_1 g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + bivariate_polynomial_height_1 g := le_add_of_nonneg_right (polynomial_size_nonneg g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (polynomial_size_nonneg P) (one_le_pow₀ h1)
    have h_loc_5630 : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have orbit_height : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have h_mem_229 : bivariate_polynomial_height_1 Q ≤ bivariate_polynomial_height_1 P * (1 + bivariate_polynomial_height_1 g) := by
      have h_le_3913 : bivariate_polynomial_height_1 T ≤ bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 g := by
        refine (polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (polynomial_size_nonneg g))
        refine (polynomial_height_mul_le _ _).trans ?_
        calc bivariate_polynomial_height_1 (C P.leadingCoeff) * bivariate_polynomial_height_1 (X ^ (P.natDegree - g.natDegree))
            ≤ bivariate_polynomial_height_1 P * 1 := mul_le_mul (height_const_coeff_le P _) (bivariate_height_var_pow_le_one _)
              (polynomial_size_nonneg _) (polynomial_size_nonneg _)
          _ = bivariate_polynomial_height_1 P := mul_one _
      calc bivariate_polynomial_height_1 Q ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 T := bivariate_height_sub_le P T
        _ ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 g := by linarith
        _ = bivariate_polynomial_height_1 P * (1 + bivariate_polynomial_height_1 g) := by ring
    by_cases h_ne_zero_368 : Q = 0
    · rw [orbit_height, h_ne_zero_368, zero_modByMonic, bivariate_height_zero]
      exact mul_nonneg (polynomial_size_nonneg P) (pow_nonneg (zero_le_one.trans h1) _)
    have h_ne_zero_311 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have adj_101 : T ≠ 0 := mul_ne_zero (by simpa using h_ne_zero_311) hg.ne_zero
    have h_loc_24393 : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using h_ne_zero_311) hg.ne_zero, natDegree_C_mul_X_pow _ _ h_ne_zero_311]
      omega
    have h_loc_8471 : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have h_lt_1353 : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree h_ne_zero_368 (degree_sub_lt_left ?_ hP0 h_loc_8471.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree adj_101, h_loc_24393]
    rw [orbit_height]
    calc bivariate_polynomial_height_1 (Q %ₘ g) ≤ bivariate_polynomial_height_1 Q * (1 + bivariate_polynomial_height_1 g) ^ Q.natDegree := ih _ h_lt_1353 Q rfl
      _ ≤ bivariate_polynomial_height_1 P * (1 + bivariate_polynomial_height_1 g) * (1 + bivariate_polynomial_height_1 g) ^ (n - 1) :=
        mul_le_mul h_mem_229 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (polynomial_size_nonneg P) (zero_le_one.trans h1))
      _ = bivariate_polynomial_height_1 P * (1 + bivariate_polynomial_height_1 g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega


private theorem adjoin_root_left_mul_matrix_entry {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) i j =
      ((A * X ^ (j : ℕ)) %ₘ g).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])

private theorem one_add_le_exp_one_add {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem uni_113 {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem log_house_remainder_coeff_le {δ m : ℕ} {Λ L : ℝ} (M : ProjectiveImageCriterion K δ Λ) (A : (𝓞 K)[X][X])
    (hA : Sized_1 A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((monic_remainder M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := bivariate_polynomial_height_1 M.g with h_arg_11003
  set E := bivariate_polynomial_height_1 A * (1 + H) ^ (m + N) with hE
  have h_ne_zero_173 : 0 ≤ H := polynomial_size_nonneg M.g
  have h_loc_9798 : 1 ≤ 1 + H := le_add_of_nonneg_right h_ne_zero_173
  have h_loc_1940 : 0 ≤ E := mul_nonneg (polynomial_size_nonneg A) (pow_nonneg (zero_le_one.trans h_loc_9798) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A) with h_le_3085
  have hentry : ∀ i l, bivariate_polynomial_height_1 (C (Mat i l)) ≤ E := by
    intro i l
    rw [h_le_3085, adjoin_root_left_mul_matrix_entry]
    refine (height_const_coeff_le _ _).trans ((height_mod_by_monic_le M.monic _).trans ?_)
    have exists_weighted_homogeneous_monic_relation : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ h_loc_9798 exists_weighted_homogeneous_monic_relation) (pow_nonneg (zero_le_one.trans h_loc_9798) _)
      (polynomial_size_nonneg A)
    calc bivariate_polynomial_height_1 (A * X ^ (l : ℕ)) ≤ bivariate_polynomial_height_1 A * 1 :=
          (polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_left (bivariate_height_var_pow_le_one _) (polynomial_size_nonneg A))
      _ = bivariate_polynomial_height_1 A := mul_one _
  have hchar : ∀ i l, bivariate_polynomial_height_1 (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (bivariate_height_sub_le _ _).trans (add_le_add ?_ (hentry i l))
    by_cases intermediate_valuation_condition_holds_2 : i = l
    · simpa [intermediate_valuation_condition_holds_2] using bivariate_height_var_pow_le_one (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ intermediate_valuation_condition_holds_2, bivariate_height_zero]
  have dif_105 : bivariate_polynomial_height_1 (monic_remainder M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [monic_remainder, ← h_le_3085, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive bivariate_polynomial_height_1 bivariate_height_zero.le bivariate_polynomial_height_add_le _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have height_bound_prod : bivariate_polynomial_height_1 (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (bivariate_height_prod_le _ _).trans ?_
              calc ∏ i, bivariate_polynomial_height_1 (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => polynomial_size_nonneg _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using height_bound_prod
            · simpa [hs, Units.smul_def, bivariate_height_neg_1] using height_bound_prod
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have h_loc_9136 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have h_le_121 : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := bivariate_height_le_of_sized M.sized.1
    push_cast at hs
    have h_loc_14487 : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have exists_normalized_moment_derivative : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (h_loc_9136 _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 exists_normalized_moment_derivative (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_loc_241 : bivariate_polynomial_height_1 A ≤ Real.exp (2 * m + L) := by
    calc bivariate_polynomial_height_1 A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast bivariate_height_le_of_sized hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact h_loc_9136 _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have h_le_5487 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact one_add_le_exp_one_add (by positivity) h_le_121
  have h_le_4895 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine one_add_le_exp_one_add (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul h_loc_241 (pow_le_pow_left₀ (zero_le_one.trans h_loc_9798) h_le_5487 _)
            (pow_nonneg (zero_le_one.trans h_loc_9798) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_le_5527 : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity) (by linarith [h_loc_9136 N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have h_loc_19864 : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul h_le_5527 (pow_le_pow_left₀ (by positivity) h_le_4895 N) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (uni_113 (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((house_coeff_le_height_1 _ j k).trans (dif_105.trans h_loc_19864))

end w_arith.PlaneModel_1
