module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial w_arith.V.EffectiveForm_1

private theorem mul_pow_le_pow_of_lt {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem rational_parameter_zero {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : rational_parameter_condition (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem rational_parameter_abs {g : ℕ} {q : ℚ} (h : rational_parameter_condition g q) : rational_parameter_condition g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.exi_106]

private theorem rational_bound_sum {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, rational_parameter_condition (K ^ a) (f i)) :
    rational_parameter_condition (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rational_parameter_condition]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem rational_parameter_coeff_bound {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, rational_parameter_condition (K ^ a) (p.coeff k)) (hq : ∀ k, rational_parameter_condition (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    rational_parameter_condition (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := rational_bound_sum (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact rational_parameter_zero (by omega) e

private def rational_pair_transform (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem recover_coordinates_from_norms {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((rational_pair_transform q₀ q₁).1 : ℝ) = u.re ∧ ((rational_pair_transform q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have twisted_real_part_cosine_bound : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [rational_pair_transform]
  push_cast
  exact ⟨twisted_real_part_cosine_bound, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * twisted_real_part_cosine_bound⟩

private theorem rational_pair_bounds {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : rational_parameter_condition K q₀)
    (h₁ : rational_parameter_condition K q₁) :
    rational_parameter_condition (K ^ 8) (rational_pair_transform q₀ q₁).1 ∧ rational_parameter_condition (K ^ 19) (rational_pair_transform q₀ q₁).2 := by
  have two : rational_parameter_condition 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : rational_parameter_condition 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : rational_parameter_condition (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).fg_adjoin_and_is_transcendence_basis (h₁.pow 2)).add one).hol_100 two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := mul_pow_le_pow_of_lt hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).fg_adjoin_and_is_transcendence_basis (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := mul_pow_le_pow_of_lt hK (by norm_num) (by     norm_num)

private noncomputable def rational_pair_poly (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem rational_pair_poly_monic (p : ℚ × ℚ) : (rational_pair_poly p).Monic := by
  unfold rational_pair_poly
  monicity!

private theorem rational_pair_degree_eq_two (p : ℚ × ℚ) : (rational_pair_poly p).natDegree = 2 := by
  unfold rational_pair_poly
  compute_degree!

private theorem rational_pair_poly_irreducible {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (rational_pair_poly p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [rational_pair_degree_eq_two]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [rational_pair_poly] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem rational_pair_poly_injective : Function.Injective rational_pair_poly := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [rational_pair_poly, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem rational_pair_poly_coeff_bound {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : rational_parameter_condition (K ^ 8) p.1) (hc : rational_parameter_condition (K ^ 19) p.2) (k : ℕ) :
    rational_parameter_condition (K ^ 36) ((rational_pair_poly p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : rational_pair_poly p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [rational_pair_poly, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : rational_parameter_condition 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := mul_pow_le_pow_of_lt hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).exi_106.mono (mul_pow_le_pow_of_lt hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact rational_parameter_zero (by omega) 36

private theorem mem_conjugate_pair {z z₀ : ℂ} (twisted_real_part_cosine_bound : z.re = z₀.re)
    (has_fderiv_at_im_of_has_deriv_at : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 has_fderiv_at_im_of_has_deriv_at with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext twisted_real_part_cosine_bound h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using twisted_real_part_cosine_bound)
      (by simpa using h)))

theorem dedekind_polynomial_estimate_1 : number_field_ideal_condition_12 := by
  classical
  intro G G' hL h_arg_2464 g S hS h0 h1 w hw h_loc_23872 z h_mem_158 h_loc_24426
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.thousand_le_majorant g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (rational_parameter_condition (G^[2] g ^ 8) p.1 ∧ rational_parameter_condition (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((h_loc_23872 j).2.2.1).mono (hL.1.le_iterate_of_growth 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((h_loc_23872 j).2.2.2).mono (hL.1.le_iterate_of_growth 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨rational_pair_transform q₀ q₁, rational_pair_bounds hK hb₀ hb₁, recover_coordinates_from_norms hq₀ hq₁⟩
  choose P hPb polynomial_product_bound_holds h_arg_722 using key
  have hlo_133 : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact mem_conjugate_pair (by rw [← polynomial_product_bound_holds, ← polynomial_product_bound_holds, hj'])
      (by rw [← h_arg_722, ← h_arg_722, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 hlo_133
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, h_loc_1727, h_loc_15206⟩ := Finset.exists_subset_card_eq h3
  have h_loc_17346 : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h_loc_1727 hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (rational_pair_poly p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := h_loc_17346 p hp
    refine rational_pair_poly_irreducible ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [h_arg_722]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (h_loc_23872 j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, rational_parameter_condition (G^[2] g ^ 36) ((rational_pair_poly p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := h_loc_17346 p hp
    exact rational_pair_poly_coeff_bound hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, rational_pair_poly p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ eva_108 ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ eva_108 (rational_pair_poly_injective ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (rational_pair_poly_monic p)
      (rational_pair_poly_monic q) hd ?_).symm
    rw [rational_pair_degree_eq_two, rational_pair_degree_eq_two]
  have exists_weighted_homogeneous_monic_relation : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ rational_pair_poly_monic p]
    simp [rational_pair_degree_eq_two, h_loc_15206]
  have h_loc_23018 : ∀ k, rational_parameter_condition (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 h_loc_15206
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine rational_parameter_coeff_bound (n := 6) hK (hcoeff _ hmem.1)
      (rational_parameter_coeff_bound (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [rational_pair_degree_eq_two]) (by norm_num)) ?_ (by norm_num)
    rw [rational_pair_degree_eq_two]
    have := natDegree_mul_le (p := rational_pair_poly p₂) (q := rational_pair_poly p₃)
    rw [rational_pair_degree_eq_two, rational_pair_degree_eq_two] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z h_mem_158 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z h_mem_158 1 h1
  rw [sub_zero] at hq₀
  set x := (rational_pair_transform q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (recover_coordinates_from_norms hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := h_loc_17346 p hp
    obtain ⟨t, ht⟩ := hS z h_mem_158 (w j) (h_loc_23872 j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, h_loc_24426] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [rational_pair_poly, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, polynomial_product_bound_holds, h_arg_722]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := h_arg_2464 _ f hsep exists_weighted_homogeneous_monic_relation h_loc_23018 x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [h_loc_24426])
  have h_loc_9611 : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.apply_le_iterate_succ (hL.1.pow_le_span_bounded_monomials (hL.1.iterate_le_size_add_mul (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.third_iterate_lower_bound g)))
  have h_le_6124 : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.mat_101 (hL.1.up (le_trans (by norm_num) (hL.1.thousand_le_majorant g)) (by norm_num)) h_loc_9611
  refine ⟨⟨|x|, (rational_parameter_abs hxb).mono (hL.le h_loc_9611 (by norm_num)), ?_⟩,
    ⟨|x - 1|, (rational_parameter_abs (hxb.fg_adjoin_and_is_transcendence_basis (⟨by norm_num, by norm_num⟩ : rational_parameter_condition 1 1))).mono
      (hL.le h_le_6124 (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end Corollaries_1.NumberFieldPolynomials_4
