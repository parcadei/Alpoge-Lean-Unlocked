import P.WittPolynomialWitness_M39600
import P.HeightZero_M20233

noncomputable section

namespace ExplicitBounds_1.Curves_1

open Polynomial Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2

section
variable {K : Type} [Field K]

theorem ext_of_eval_ne_zero_coordinate [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem eval_weighted_homogeneous_1 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_weighted_homogenization_1 {a e : ℕ} {u : K[X][X]} (hu : iterated_polynomial_condition_1 a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (transform_at_variable a e u) =
      ξ (0, 0) ^ e * bivariate_eval u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [bivariate_eval, eval_eq_sum (p := u), sum_def, eval_finsetSum, transform_at_variable, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem polynomial_block_weighted_homogeneous {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : iterated_polynomial_condition_1 a e u) :
    (transform_at_variable a e u).IsWeightedHomogeneous (exponent_table_1 a p) e := by
  rw [transform_at_variable, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (exponent_table_1 a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (exponent_table_1 a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [exponent_table_1, ternary_exponent]
  simp
  have := Nat.mul_comm i a
  omega

theorem var_pow_dvd_block_data {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : iterated_polynomial_condition_1 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : polynomial_algebra K) ^ m ∣ transform_at_variable a e u := by
  rw [transform_at_variable, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem eval_ternary_to_bivariate (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    bivariate_eval (ternary_to_bivariate F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [ternary_to_bivariate, bivariate_eval]
  | add f g hf hg => simp only [ternary_to_bivariate, map_add, bivariate_eval, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [ternary_to_bivariate, map_mul, bivariate_eval, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem eval_dehomogenization (c : OrthogonalTripotentDecomposition K) (t0 : K) :
    (tripotent_polynomial c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [tripotent_polynomial]
  | add f g hf hg => simp only [tripotent_polynomial, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [tripotent_polynomial, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem to_polynomial_pderiv (c : OrthogonalTripotentDecomposition K) : tripotent_polynomial (MvPolynomial.pderiv 1 c) = derivative
    (tripotent_polynomial c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [tripotent_polynomial]
  | add f g hf hg => simp only [tripotent_polynomial, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [tripotent_polynomial, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem coeff_coefficient_derivative (u : K[X][X]) (n : ℕ) : (differentiate_coefficients u).coeff n = derivative (u.coeff n) := by
  rw [differentiate_coefficients, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeff_eq_pderiv_coeff (i : Fin 2) (G : (OrthogonalTripotentDecomposition K)[X]) (n : ℕ) :
    (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [w_arith.D.exists_monic_division_degree_bound, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem atlas_map_coefficient_derivative (G : (OrthogonalTripotentDecomposition K)[X]) : Curves_1.atlas_endomorphism (exists_monic_division_degree_bound 1 G) = differentiate_coefficients (Curves_1.atlas_endomorphism G) := by
  ext1 n
  rw [coeff_coefficient_derivative, Curves_1.atlas_endomorphism, Curves_1.atlas_endomorphism, coeff_map, coeff_map,
      coeff_eq_pderiv_coeff]
  exact to_polynomial_pderiv _

theorem atlas_map_derivative (G : (OrthogonalTripotentDecomposition K)[X]) : Curves_1.atlas_endomorphism (derivative G) = derivative
    (Curves_1.atlas_endomorphism G) :=
  (derivative_map G _).symm

private theorem is_weighted_homogeneous_rename {a d : ℕ} {c : OrthogonalTripotentDecomposition K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (ternary_exponent a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • ternary_exponent a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [ternary_exponent]

def weighted_homogeneous_coefficients (a w : ℕ) (H : (OrthogonalTripotentDecomposition K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem weighted_homogeneous_coefficients.exponent_le_of_total_degree {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem trivariate_weighted_homogeneous {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) :
    (flatten_trivariate H).IsWeightedHomogeneous (ternary_exponent a) w := by
  rw [flatten_trivariate, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.exponent_le_of_total_degree hi
  convert (is_weighted_homogeneous_rename (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (ternary_exponent a) (1 : Fin 3)).pow i) using 1
  simp [ternary_exponent]
  have := Nat.mul_comm i a
  omega

theorem eval_homogeneous_chart {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (constant_degree_atlas K (flatten_trivariate H)) =
      ξ (0, 0) ^ w * bivariate_eval (Curves_1.atlas_endomorphism H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [constant_degree_atlas, MvPolynomial.eval_rename, flatten_trivariate, hom_eval₂, eval₂_eq_sum, sum_def,
      bivariate_eval, Curves_1.atlas_endomorphism,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.exponent_le_of_total_degree hi
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have aev_102 := eval_weighted_homogeneous_1 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at aev_102
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := eval_dehomogenization (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [tripotent_polynomial] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, aev_102, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem weighted_homogeneous_coefficients.derivative_coeff_bound {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) :
    weighted_homogeneous_coefficients a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem weighted_homogeneous_coefficients.degree_bound_pred {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) :
    weighted_homogeneous_coefficients a (w - 1) (exists_monic_division_degree_bound 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_eq_pderiv_coeff, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [coeff_eq_pderiv_coeff]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem trivariate_conversion_add (G H : (OrthogonalTripotentDecomposition K)[X]) : flatten_trivariate (G + H) = flatten_trivariate G +
    flatten_trivariate H :=
  eval₂_add _ _

theorem trivariate_pderiv_middle (H : (OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (flatten_trivariate H) = flatten_trivariate (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, trivariate_conversion_add, trivariate_conversion_add, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [flatten_trivariate, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem trivariate_pderiv_last (H : (OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (flatten_trivariate H) = flatten_trivariate (exists_monic_division_degree_bound 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have log_height_add_le_of_finrank_le : exists_monic_division_degree_bound 1 (p + q) = exists_monic_division_degree_bound 1 p + exists_monic_division_degree_bound 1 q := by
      ext1 n
      simp only [coeff_eq_pderiv_coeff, coeff_add, map_add]
    rw [log_height_add_le_of_finrank_le, trivariate_conversion_add, trivariate_conversion_add, map_add, hp, hq]
  | monomial n c =>
    have h_monic_17 : exists_monic_division_degree_bound 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [coeff_eq_pderiv_coeff, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [h_monic_17]
    simp only [flatten_trivariate, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem trivariate_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (flatten_trivariate G) = flatten_trivariate (G.map (MvPolynomial.map f)) := by
  rw [flatten_trivariate, flatten_trivariate, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem block_matrix_derivative_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (ternary_exponent a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, constant_degree_atlas K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + constant_degree_atlas K C0) -
      constant_degree_atlas K (MvPolynomial.pderiv 1 W) ^ p * weighted_power_minor p a - constant_degree_atlas K (MvPolynomial.pderiv 2
          W) ^ p * polynomial_algebra_element p -
      MvPolynomial.X (0, 0) ^ p * constant_degree_atlas K C0 = (e : polynomial_algebra K) * MvPolynomial.X (0, 1) *
          constant_degree_atlas K W ^ p := by
  have log_height_nat_cast_le_finrank_mul (n : ℕ) : (n : polynomial_algebra K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (constant_degree_atlas K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, ternary_exponent, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, constant_degree_atlas, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, log_height_nat_cast_le_finrank_mul] at hP
  simp only [map_pow, Fin.sum_univ_three, weighted_power_minor, polynomial_algebra_element, constant_degree_atlas]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem eval_nested_polynomial_sub (u v : K[X][X]) (t0 s0 : K) :
    bivariate_eval (u - v) t0 s0 = bivariate_eval u t0 s0 - bivariate_eval v t0 s0 := by
  simp [bivariate_eval]

theorem laurent_eval_mul (u v : K[X][X]) (t0 s0 : K) :
    bivariate_eval (u * v) t0 s0 = bivariate_eval u t0 s0 * bivariate_eval v t0 s0 := by
  simp [bivariate_eval]

theorem eval_nested_pow (u : K[X][X]) (n : ℕ) (t0 s0 : K) : bivariate_eval (u ^ n) t0 s0 = bivariate_eval u t0 s0 ^
    n := by
  simp [bivariate_eval]

theorem eval_rat_func_const (h : K[X]) (t0 s0 : K) : bivariate_eval (C h) t0 s0 = h.eval t0 := by
  simp [bivariate_eval]

theorem eval_homogeneous_ternary {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (ternary_exponent a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (constant_degree_atlas K F) =
      ξ (0, 0) ^ e * bivariate_eval (ternary_to_bivariate F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ ternary_exponent a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [ternary_exponent, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [eval_ternary_to_bivariate, constant_degree_atlas, MvPolynomial.eval_rename, exists_ad_nilpotent_eigenvector_of_row_pairings, eval_weighted_homogeneous_1 hF]

theorem eval_renamed_binary {d : ℕ} {r : OrthogonalTripotentDecomposition K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (tripotent_polynomial r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [constant_degree_atlas, MvPolynomial.eval_rename, MvPolynomial.eval_rename, eval_dehomogenization, exists_ad_nilpotent_eigenvector_of_row_pairings,
      eval_weighted_homogeneous_1 hr]

end

end ExplicitBounds_1.Curves_1
