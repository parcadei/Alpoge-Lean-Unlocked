module
public import P.FinitePrimeConditionOfWeierstrass_M83014

public section

namespace Corollaries_1

open MvPolynomial Finset

private noncomputable def binary_exponent (d e : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e + Finsupp.single 1 (d - e)

private lemma bidegree_exponent_zero (d e : ℕ) : binary_exponent d e 0 = e := by
  simp [binary_exponent]

private lemma binary_exponent_one (d e : ℕ) : binary_exponent d e 1 = d - e := by
  simp [binary_exponent]

private lemma binary_exponent_eq {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m.degree = d) :
    m 0 < d + 1 ∧ m = binary_exponent d (m 0) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i
  · simp [bidegree_exponent_zero]
  · simp only [Fin.mk_one, binary_exponent_one]
    omega

private lemma eval_binary_form_1 {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : Fin 2 → ℚ) :
    eval w f =
      ∑ e ∈ range (d + 1), f.coeff (binary_exponent d e) * (w 0 ^ e * w 1 ^ (d - e)) := by
  have hinj : Set.InjOn (binary_exponent d) (range (d + 1)) := by
    intro a _ b _ h
    simpa [bidegree_exponent_zero] using DFunLike.congr_fun h 0
  have hsub : f.support ⊆ (range (d + 1)).image (binary_exponent d) := by
    intro m hm
    have exists_weighted_homogeneous_monic_relation : m.degree = d := by
      by_contra hd
      exact (mem_support_iff.mp hm) (hf.coeff_eq_zero hd)
    obtain ⟨h0, hm0⟩ := binary_exponent_eq exists_weighted_homogeneous_monic_relation
    exact mem_image.2 ⟨m 0, mem_range.2 h0, hm0.symm⟩
  rw [eval_eq', sum_subset hsub fun m _ hm => by simp [notMem_support_iff.mp hm], sum_image hinj]
  refine sum_congr rfl fun e _ => ?_
  simp [Fin.prod_univ_two, bidegree_exponent_zero, binary_exponent_one]

private lemma homogeneous_eq_zero_of_coeff_eq_zero {f : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hc : ∀ e < d + 1, f.coeff (binary_exponent d e) = 0) : f = 0 := by
  by_contra eq_zero_of_rat_mul_integral
  obtain ⟨m, hm⟩ := ne_zero_iff.mp eq_zero_of_rat_mul_integral
  have exists_weighted_homogeneous_monic_relation : m.degree = d := by
    by_contra hd
    exact hm (hf.coeff_eq_zero hd)
  obtain ⟨h0, hm0⟩ := binary_exponent_eq exists_weighted_homogeneous_monic_relation
  exact hm (by rw [hm0]; exact hc _ h0)

private lemma projective_interpolation_of_distinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d) (w : ι → Fin 2 → ℚ)
    (hcard : Fintype.card ι = d + 1) (hw : ∀ b, w b ≠ 0)
    (h_loc_758 : ∀ b b', b ≠ b' → w b 0 * w b' 1 ≠ w b' 0 * w b 1)
    (house_zero_2 : ∀ b, eval (w b) f = 0) : f = 0 := by
  set c : ℕ → ℚ := fun e => f.coeff (binary_exponent d e) with hc
  set p : Polynomial ℚ := ∑ e ∈ range (d + 1), Polynomial.C (c e) * Polynomial.X ^ e with hp
  have hpc : ∀ m, p.coeff m = if m < d + 1 then c m else 0 := by
    intro m
    simp [hp, Polynomial.finsetSum_coeff]
  have hpe : ∀ b, w b 1 ≠ 0 → w b 1 ^ d * p.eval (w b 0 / w b 1) = 0 := by
    intro b hb
    rw [← house_zero_2 b, eval_binary_form_1 hf, hp, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hle : e ≤ d := Nat.lt_succ_iff.mp (mem_range.mp he)
    have ten_101 : w b 1 ^ d = w b 1 ^ (d - e) * w b 1 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ten_101, div_pow, hc]
    field_simp
  have hp0 : p = 0 := by
    set S := univ.filter fun b => w b 1 ≠ 0 with hS
    have hinj : Set.InjOn (fun b => w b 0 / w b 1) S := by
      intro b hb b' hb' h
      by_contra eva_108
      simp only [hS, mem_coe, mem_filter, mem_univ, true_and] at hb hb'
      exact h_loc_758 b b' eva_108 ((div_eq_div_iff hb hb').mp h)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (S.image fun b => w b 0 / w b 1) ?_ ?_
    · rw [card_image_of_injOn hinj]
      by_cases szp_100 : ∀ b, w b 1 ≠ 0
      · have h_ne_zero_275 : S = univ := filter_true_of_mem fun b _ => szp_100 b
        rw [h_ne_zero_275, card_univ, hcard, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc, ite_eq_right_iff]
        omega
      · simp only [not_forall, not_not] at szp_100
        obtain ⟨b₀, hb₀⟩ := szp_100
        have hx : w b₀ 0 ≠ 0 := by
          intro h0
          apply hw b₀
          ext i
          fin_cases i <;> simp [h0, hb₀]
        have hcd : c d = 0 := by
          have h := house_zero_2 b₀
          rw [eval_binary_form_1 hf, sum_eq_single d] at h
          · simpa [hb₀, hx, hc] using h
          · intro e he eva_108
            have : d - e ≠ 0 := by
              have := mem_range.mp he
              omega
            simp [hb₀, this]
          · intro h
            simp at h
        have hsub : univ.erase b₀ ⊆ S := by
          intro b hb
          simp only [hS, mem_filter, mem_univ, true_and]
          intro h1
          exact h_loc_758 b b₀ (ne_of_mem_erase hb) (by simp [h1, hb₀])
        have h_loc_14249 : d ≤ S.card := by
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at this
          omega
        refine lt_of_lt_of_le (b := (d : WithBot ℕ)) ?_ (WithBot.coe_le_coe.mpr h_loc_14249)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc]
        split_ifs with h
        · rw [show m = d by omega]
          exact hcd
        · rfl
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      have hb1 : w b 1 ≠ 0 := (mem_filter.mp hb).2
      exact (mul_eq_zero.mp (hpe b hb1)).resolve_left (pow_ne_zero _ hb1)
  refine homogeneous_eq_zero_of_coeff_eq_zero hf fun e he => ?_
  have h := congrArg (fun q => Polynomial.coeff q e) hp0
  simp only [hpc, he, ite_true, Polynomial.coeff_zero] at h
  exact h

private lemma is_homogeneous_of_degree_eq {p : MvPolynomial (Fin 2) ℤ} {m n : ℕ} (h : p.IsHomogeneous m)
    (hmn : m = n) : p.IsHomogeneous n :=
  hmn ▸ h

private lemma is_homogeneous_int_cast (z : ℤ) : (z : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 := by
  convert isHomogeneous_C (Fin 2) z using 1
  simp

private lemma iterate_coordinate_polynomials_homogeneous (A B : ℤ) (i : ℕ) (c : Fin 2) :
    (iterate_coordinate_polynomials A B i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simpa [iterate_coordinate_polynomials] using isHomogeneous_X ℤ _
  | succ i ih =>
    have hU := ih 0
    have hV := ih 1
    have h2 := is_homogeneous_int_cast 2
    have h4 := is_homogeneous_int_cast 4
    have h_loc_9582 := is_homogeneous_int_cast 8
    have hA := is_homogeneous_int_cast A
    have hB := is_homogeneous_int_cast B
    push_cast at h2 h4 h_loc_9582
    fin_cases c
    · show (weierstrass_coordinate_map A B (iterate_coordinate_polynomials A B i) 0).IsHomogeneous _
      simp only [weierstrass_coordinate_map, Matrix.cons_val_zero]
      refine ((((is_homogeneous_of_degree_eq (n := 4 ^ (i + 1)) (hU.pow 4) ?_).sub
        (is_homogeneous_of_degree_eq (n := 4 ^ (i + 1)) (((h2.mul hA).mul (hU.pow 2)).mul (hV.pow 2))
          ?_)).sub
        (is_homogeneous_of_degree_eq (n := 4 ^ (i + 1)) (((h_loc_9582.mul hB).mul hU).mul (hV.pow 3)) ?_)).add
        (is_homogeneous_of_degree_eq (n := 4 ^ (i + 1)) ((hA.pow 2).mul (hV.pow 4)) ?_)) <;> ring
    · show (weierstrass_coordinate_map A B (iterate_coordinate_polynomials A B i) 1).IsHomogeneous _
      simp only [weierstrass_coordinate_map, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine is_homogeneous_of_degree_eq (n := 4 ^ (i + 1)) ((h4.mul hV).mul
        (((is_homogeneous_of_degree_eq (n := 3 * 4 ^ i) (hU.pow 3) ?_).add
          (is_homogeneous_of_degree_eq (n := 3 * 4 ^ i) ((hA.mul hU).mul (hV.pow 2)) ?_)).add
          (is_homogeneous_of_degree_eq (n := 3 * 4 ^ i) (hB.mul (hV.pow 3)) ?_))) ?_ <;> ring

private lemma geometric_sum_four (j : ℕ) : ∑ i ∈ range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_pow n 4 (by norm_num)
    omega

private lemma iterate_aux_is_homogeneous (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (weierstrass_word_polynomial A B j a).IsHomogeneous (4 ^ j - 1) := by
  have h3 : ∀ i : Fin j, 4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ)) =
      3 * 4 ^ (i : ℕ) := by
    intro i
    have := (a i).isLt
    rw [← mul_add, Nat.add_sub_cancel' (by omega), mul_comm]
  have hsum : ∑ i : Fin j, (4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ))) =
      4 ^ j - 1 := by
    rw [sum_congr rfl fun i _ => h3 i, Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i) j,
      geometric_sum_four]
  rw [← hsum]
  exact IsHomogeneous.prod _ _ _ fun i _ =>
    ((iterate_coordinate_polynomials_homogeneous A B i 0).pow _).mul ((iterate_coordinate_polynomials_homogeneous A B i 1).pow _)

private lemma rat_cast_eval_int (x : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    ((eval x p : ℤ) : ℚ) = eval (fun i => (x i : ℚ)) (map (Int.castRingHom ℚ) p) := by
  rw [eval_map, ← eq_intCast (Int.castRingHom ℚ), eval, coe_eval₂Hom, eval₂_comp_left,
    RingHom.comp_id]
  rfl

theorem weierstrass_model_of_polynomial_condition : weierstrass_polynomial_condition_transfer := by
  intro h_loc_10636 A B hAB j v wed_100 h_loc_758 dif_105
  set M := weierstrass_integer_matrix A B j v with hM
  have hdet' : (M.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, dif_105, map_zero]
  obtain ⟨lam, homogeneous_pred, weierstrass_root_parameters⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet'
  set s : (Fin j → Fin 4) → MvPolynomial (Fin 2) ℚ :=
    fun a => map (Int.castRingHom ℚ) (weierstrass_word_polynomial A B j a) with hs
  have eq_zero_of_rat_mul_integral : ∑ a, lam a • s a ≠ 0 := by
    intro h
    apply homogeneous_pred
    funext a
    exact Fintype.linearIndependent_iff.mp (h_loc_10636 A B hAB j) lam h a
  have hfh : (∑ a, lam a • s a).IsHomogeneous (4 ^ j - 1) := by
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [smul_eq_C_mul]
    exact ((iterate_aux_is_homogeneous A B j a).map _).C_mul _
  refine eq_zero_of_rat_mul_integral (projective_interpolation_of_distinct hfh (fun b i => (v b i : ℚ)) ?_ ?_ ?_ ?_)
  · have := Nat.one_le_pow j 4 (by norm_num)
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  · intro b h
    apply wed_100 b
    funext i
    simpa using congrFun h i
  · intro b b' eva_108 h
    exact h_loc_758 b b' eva_108 (by exact_mod_cast h)
  · intro b
    have h := congrFun weierstrass_root_parameters b
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hM, weierstrass_integer_matrix, Matrix.of_apply,
      Pi.zero_apply, eq_intCast, rat_cast_eval_int] at h
    simpa [map_sum, smul_eval, hs] using h

end Corollaries_1
