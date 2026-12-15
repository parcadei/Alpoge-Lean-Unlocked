module
public import P.WeightedHeightInequalityWithError_M16860

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial Module AbcStatement_1 w_arith.V.EffectiveForm_1

variable {F : Type} [Field F]

private theorem rat_coeffs_zero_of_complex_sum [CharZero F] {j : F} (hj : j ^ 2 = -1) {a b : ℚ}
    (h : (a : F) + j * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
    have h_mem_1544 : j = ((-a / b : ℚ) : F) := by
      push_cast
      field_simp
      linear_combination h
    have hsq : ((-a / b) ^ 2 : ℚ) = -1 := by
      rw [h_mem_1544] at hj
      exact_mod_cast hj
    nlinarith [sq_nonneg (-a / b)]
  subst hb
  simpa using h

private theorem linear_independent_one_sqrt_neg_one [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    LinearIndependent ℚ ![1, j] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [Rat.smul_def, Rat.smul_def, mul_one, mul_comm] at h
  exact rat_coeffs_zero_of_complex_sum hj h

private theorem exists_rational_polynomial_decomposition [NumberField F] (hF : finrank ℚ F = 2) {j : F}
    (hj : j ^ 2 = -1) (K : MvPolynomial (Fin 2) F) :
    ∃ A B : MvPolynomial (Fin 2) ℚ, K = map (Rat.castHom F) A + C j * map (Rat.castHom F) B := by
  have hli := linear_independent_one_sqrt_neg_one hj
  have hc : Fintype.card (Fin 2) = finrank ℚ F := by rw [Fintype.card_fin, hF]
  obtain ⟨b, hb1⟩ : ∃ b : Basis (Fin 2) ℚ F, ⇑b = ![1, j] :=
    ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hc).ge, Basis.coe_mk _ _⟩
  have hb (a : F) : a = (b.repr a 0 : F) + j * b.repr a 1 := by
    conv_lhs => rw [← b.sum_repr a]
    simp [hb1, Fin.sum_univ_two, Rat.smul_def, mul_comm]
  let A (k : Fin 2) : MvPolynomial (Fin 2) ℚ := ∑ m ∈ K.support, monomial m (b.repr (K.coeff m) k)
  have hA (k : Fin 2) (m : Fin 2 →₀ ℕ) : (A k).coeff m = b.repr (K.coeff m) k := by
    simp only [A, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp [notMem_support_iff.1 h]
  refine ⟨A 0, A 1, ?_⟩
  ext m
  simpa [hA, coeff_map] using hb (K.coeff m)

private theorem eval_map_rat_cast_binary [CharZero F] (A : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    eval ![(x : F), y] (map (Rat.castHom F) A) = eval ![x, y] A := by
  rw [eval_map, show ((eval ![x, y] A : ℚ) : F) = Rat.castHom F (eval ![x, y] A) from rfl,
    eval₂_comp]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem height_two_eq_log_two [NumberField F] : ht (2 : F) = Real.log 2 := by
  rw [show (2 : F) = ((2 : ℤ) : F) by norm_num, height_int_cast_1]
  norm_num

private theorem ht_nat_cast_le_log [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  rw [← Int.cast_natCast, height_int_cast_1]
  have hpos : (0 : ℝ) < max |((c : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  have hmax : max |((c : ℤ) : ℝ)| 1 ≤ c + 1 := by
    refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) c])
    simp
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem genus_condition_of_bounded [NumberField F] {g : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : Bounded_1 g H) : genus_condition g (map (Int.castRingHom F) H) := by
  refine ⟨le_trans (Finset.sup_mono (support_map_subset _ H)) hH.1, fun m => ?_⟩
  rw [coeff_map, eq_intCast, height_int_cast_1]
  have hm : (H.coeff m).natAbs ≤ 2 ^ g := by
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm).trans hH.2
    · simp [notMem_support_iff.1 hm]
  have h1 : max |((H.coeff m : ℤ) : ℝ)| 1 ≤ 2 ^ g := by
    refine max_le ?_ (one_le_pow₀ one_le_two)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hm
  calc Real.log (max |((H.coeff m : ℤ) : ℝ)| 1) ≤ Real.log (2 ^ g) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) h1
    _ = g * Real.log 2 := Real.log_pow 2 g
    _ ≤ g := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (Real.log_two_lt_d9.le.trans (by norm_num))

private theorem genus_condition_linear_form [NumberField F] {g c : ℕ} (hc : c ≤ g) {u : F}
    (hu : ht u = 0) : genus_condition (g + 2) (X 0 + C (c : F) + C u * X 1) := by
  refine ⟨?_, fun m => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]
      omega
    · rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
      omega
  · have hX (i : Fin 2) : ht ((X i : MvPolynomial (Fin 2) F).coeff m) ≤ 0 := by
      rw [coeff_X]
      split_ifs <;> simp
    have hC : ht ((C (c : F) : MvPolynomial (Fin 2) F).coeff m) ≤ c := by
      rw [coeff_C]
      split_ifs
      · exact ht_nat_cast_le_log c
      · simp
    have h2 := Real.log_two_lt_d9
    have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_C_mul]
    refine (ht_add_le _ _).trans ?_
    push_cast
    linarith [ht_add_le ((X 0 : MvPolynomial (Fin 2) F).coeff m) ((C (c : F)).coeff m),
      height_mul_le_2 u ((X 1 : MvPolynomial (Fin 2) F).coeff m), hX 0, hX 1]

private theorem conjugate_substitution_ne_zero [CharZero F] {j : F} (hj : j ≠ 0) (c : F)
    {P : MvPolynomial (Fin 2) F} (hP : P ≠ 0) :
    bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P ≠ 0 := by
  have h1 : (C j * C (2 * j)⁻¹ : MvPolynomial (Fin 2) F) = C 2⁻¹ := by
    rw [← C_mul]
    congr 1
    field_simp
  have h2 : (2 * C 2⁻¹ : MvPolynomial (Fin 2) F) = 1 := by
    rw [← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]
  have hX : (fun i => bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] i)) = X := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, bind₁_X_right,
        bind₁_C_right, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (X 0 - X 1) * h1 + X 0 * h2
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
        map_mul, map_neg, bind₁_X_right, bind₁_C_right, Matrix.cons_val_zero]
      linear_combination -(X 0 - X 1) * h1 + X 1 * h2
  have hinv : bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P) =
        P := by
    rw [bind₁_bind₁, hX, bind₁_X_left]
    rfl
  exact fun h => hP (hinv.symm.trans ((congrArg _ h).trans (map_zero _)))

private theorem exceptional_mono_1 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R}
    (h : Exceptional_1 e t) (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem number_field_binary_form_bound : field_family_uniformity_condition := by
  intro G G' hGG' h_loc_22492 h_loc_13585 h_loc_10158 g c F _ _ τ j hF hj hτ hc x y ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    norm_num at hj
  have h_loc_23651 : ht j = 0 := by
    have h4 : j ^ 4 = 1 := by linear_combination (j ^ 2 - 1) * hj
    have := ht_pow j 4
    rw [h4, height_singleton_le] at this
    push_cast at this
    linarith [ht_nonneg_of_number_field j]
  set P := map (Int.castRingHom F) H with h_loc_20177
  have hPb : genus_condition (g + 2) P := (genus_condition_of_bounded h_loc_24104).mono (by omega)
  have hP0 : P ≠ 0 := fun h => h_ne_zero_173 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  set Q : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C j * X 1, X 0 + C (c : F) + C (-j) * X 1] with h_loc_22225
  set Q' : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C (-j) * X 1, X 0 + C (c : F) + C j * X 1] with h_arg_3443
  have h_loc_23697 : ht (-j) = 0 := by rw [height_neg, h_loc_23651]
  have hQ (i : Fin 2) : genus_condition (g + 2) (Q i) := by
    fin_cases i
    exacts [genus_condition_linear_form hc h_loc_23651, genus_condition_linear_form hc h_loc_23697]
  have hQ' (i : Fin 2) : genus_condition (g + 2) (Q' i) := by
    fin_cases i
    exacts [genus_condition_linear_form hc h_loc_23697, genus_condition_linear_form hc h_loc_23651]
  set K := bind₁ Q P with h_loc_10744
  have hK := h_loc_13585 (g + 2) F P Q hPb hQ
  have h_loc_24555 : map (τ : F →+* F) K = bind₁ Q' P := by
    have h_mem_426 : (fun i => map (τ : F →+* F) (Q i)) = Q' := by
      funext i
      fin_cases i <;> simp [h_loc_22225, h_arg_3443, hτ]
    rw [h_loc_10744, map_bind₁, h_loc_20177, map_map, h_mem_426, RingHom.ext_int ((τ : F →+* F).comp _) _]
  have hK' := h_loc_13585 (g + 2) F P Q' hPb hQ'
  rw [← h_loc_24555] at hK'
  obtain ⟨A, B, hAB⟩ := exists_rational_polynomial_decomposition hF hj K
  have h_loc_10638 (m : Fin 2 →₀ ℕ) : K.coeff m = (A.coeff m : F) + j * B.coeff m := by
    rw [hAB]
    simp [coeff_map]
  set N := 2 * G (g + 2) + 2 with h_loc_22791
  have h2 := Real.log_two_lt_d9
  have hcoeff (m : Fin 2 →₀ ℕ) :
      ht ((A.coeff m : ℚ) : F) ≤ (N : ℕ) ∧ ht ((B.coeff m : ℚ) : F) ≤ (N : ℕ) := by
    have h_le_6863 : τ (K.coeff m) = A.coeff m - j * B.coeff m := by
      rw [h_loc_10638]
      simp [map_ratCast, hτ]
      ring
    have e1 : ((A.coeff m : ℚ) : F) = (K.coeff m + τ (K.coeff m)) / 2 := by
      rw [h_le_6863, h_loc_10638]
      ring
    have e2 : ((B.coeff m : ℚ) : F) = (K.coeff m - τ (K.coeff m)) / (2 * j) := by
      rw [h_le_6863, h_loc_10638]
      field_simp
      ring
    have shifted_commutator_sandwich_eq_zero := hK.2 m
    have mul_106 : ht (τ (K.coeff m)) ≤ G (g + 2) := by simpa [coeff_map] using hK'.2 m
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := height_mul_le_2 (2 : F) j
    rw [h_loc_22791, e1, e2]
    push_cast
    constructor
    · linarith [height_div_le_2 (K.coeff m + τ (K.coeff m)) 2, ht_add_le (K.coeff m) (τ (K.coeff m)),
        height_two_eq_log_two (F := F)]
    · linarith [height_div_le_2 (K.coeff m - τ (K.coeff m)) (2 * j),
        height_sub_le_1 (K.coeff m) (τ (K.coeff m)), height_two_eq_log_two (F := F)]
  have hsupp (m : Fin 2 →₀ ℕ) (hm : K.coeff m = 0) : A.coeff m = 0 ∧ B.coeff m = 0 :=
    rat_coeffs_zero_of_complex_sum hj ((h_loc_10638 m).symm.trans hm)
  have h_loc_21352 : eval ![(x : F), y] K = 0 := by
    have wed_100 : (fun i => eval ![(x : F), y] (Q i)) =
        ![(x : F) + c + j * y, (x : F) + c - j * y] := by
      funext i
      fin_cases i
      · simp [h_loc_22225]
      · simp [h_loc_22225]
        ring
    change eval₂Hom (RingHom.id F) _ (bind₁ Q P) = 0
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval ![(x : F), y] (Q i)) P = 0
    rw [wed_100, h_loc_20177, eval_map, ← h_loc_9833, aeval_def, algebraMap_int_eq]
  rw [hAB, map_add, map_mul, eval_C, eval_map_rat_cast_binary, eval_map_rat_cast_binary] at h_loc_21352
  have hxy := rat_coeffs_zero_of_complex_sum hj h_loc_21352
  have hK0 : K ≠ 0 := conjugate_substitution_ne_zero hj0 _ hP0
  have exists_weighted_homogeneous_monic_relation (R : MvPolynomial (Fin 2) ℚ) (hR : ∀ m, K.coeff m = 0 → R.coeff m = 0) :
      R.totalDegree ≤ 3 ^ N := by
    refine le_trans (Finset.sup_mono fun m hm => ?_) (hK.1.trans ?_)
    · exact mem_support_iff.2 fun h => mem_support_iff.1 hm (hR m h)
    · exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans' (by omega)
  have h_loc_8793 (q : ℚ) (h : ht (q : F) ≤ (N : ℕ)) : rational_parameter_condition (3 ^ N) q := (h_loc_22492 F q N).2 h
  have hex : Exceptional_1 (G (3 ^ N)) ![x, y] := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun hB => hK0 (by rw [hAB, hA, hB]; simp)
      exact h_loc_10158 (3 ^ N) B hB (exists_weighted_homogeneous_monic_relation B fun m h => (hsupp m h).2)
        (fun m => h_loc_8793 _ (hcoeff m).2) ![x, y] hxy.2
    · exact h_loc_10158 (3 ^ N) A hA (exists_weighted_homogeneous_monic_relation A fun m h => (hsupp m h).1)
        (fun m => h_loc_8793 _ (hcoeff m).1) ![x, y] hxy.1
  have hG := hGG'.1
  have h1 : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have h_loc_21473 : 1000 ≤ G^[2] g := hG.thousand_le_majorant g
  have hb2 : G (g + 2) ≤ G^[2] g := hG.apply_le_iterate_succ h1
  have h_mem_2364 : 2 * G (g + 2) ≤ G^[3] g := hG.mat_101 (by omega) hb2
  have h_loc_15306 : N ≤ G^[4] g := hG.lev_100 h_mem_2364 (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have h_le_8493 : 3 ^ N ≤ G^[5] g := hG.pow_le_span_bounded_monomials (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num)) h_loc_15306
  exact exceptional_mono_1 hex (hGG'.le (hG.apply_le_iterate_succ h_le_8493) (by norm_num))

end Corollaries_1.NumberFieldPolynomials_4
