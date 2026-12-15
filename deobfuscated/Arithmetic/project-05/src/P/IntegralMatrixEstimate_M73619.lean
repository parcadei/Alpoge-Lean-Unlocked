module
public import P.IntegralPolynomialHeightMulLe_M91701

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField w_arith MvPolynomial NumberFieldCoordinates

section Field
variable {F : Type} [Field F] [NumberField F]

private def witt_matrix_image {d q : ℕ} (num : InfinitePlace F → Fin d) (h_loc_6440 : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  h_loc_6440 (Function.invFun num ρ)

open Classical in
private def infinite_place_coefficient {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem witt_matrix_image_apply {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (h_loc_6440 : InfinitePlace F → Fin q) (w : InfinitePlace F) : witt_matrix_image num h_loc_6440 (num w) = h_loc_6440 w := by
  unfold witt_matrix_image
  rw [Function.leftInverse_invFun hnum w]

private theorem extend_weights_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : infinite_place_coefficient num c (num w) i = c w i := by
  unfold infinite_place_coefficient
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem extend_weights_eq_zero {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : infinite_place_coefficient num c ρ i = 0 := by
  unfold infinite_place_coefficient
  rw [if_neg hρ]

private theorem extend_weights_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (nor_101 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ infinite_place_coefficient num c ρ i ∧ infinite_place_coefficient num c ρ i ≤ 1 := by
  unfold infinite_place_coefficient
  split_ifs
  · exact ⟨nor_101 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def integral_matrix_specialization {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eva_110 : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F)
    (y' : fin_prod_bounded_multiindex N q (kappa5_1 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : polynomial_index_family_1 N q d (kappa5_1 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_loc_13883 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => eva_110 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g,
      a, cc, gg, s₀, t₀] k

private theorem eval_indexed_coordinate_poly {N q d r₁ : ℕ} (z : polynomial_index_family_1 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (indexed_coordinate_poly (𝓞 F) j) = eval_auxiliary_family (fun b i => z (polynomial_index_family_1.y b i)) j := by
  unfold indexed_coordinate_poly eval_auxiliary_family
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem integral_coordinate_comparison {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eva_110 : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F)
    (y' : fin_prod_bounded_multiindex N q (kappa5_1 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ kappa5_1 N t * ∑ j, B g.1 i j * y b j = eva_110 g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, eva_110 g' ^ packing_index_count N q t g' = (M : 𝓞 F) ^ kappa15_1 N q t)
    (h₁ : (M₀ : 𝓞 F) * eval_auxiliary_family y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (eval_auxiliary_family y j₂ + (sec_103 : 𝓞 F) * eval_auxiliary_family y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : polynomial_entry_index N q d (kappa5_1 N t)) :
    eval (integral_matrix_specialization B h_loc_13883 y ε θ eva_110 y' A a cc gg s₀ t₀) (matrix_entry_polynomial_1 N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, indexed_auxiliary_polynomial_2, integral_matrix_specialization]
  · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, integral_matrix_specialization]
  · fin_cases k
    · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, integral_matrix_specialization]
    · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, integral_matrix_specialization]
  · simp only [matrix_entry_polynomial_1, matrix_constraint_polynomials, indexed_auxiliary_polynomial_2, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, integral_matrix_specialization]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [matrix_entry_polynomial_1, matrix_constraint_polynomials, indexed_mv_polynomial, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, integral_matrix_specialization]
      exact sub_eq_zero.2 hA
    · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, integral_matrix_specialization, eval_indexed_coordinate_poly, h₁]
    · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, integral_matrix_specialization, eval_indexed_coordinate_poly, h₂]
    · simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, integral_matrix_specialization, hb]

end Field

private theorem reciprocal_kappa_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (kappa13_1 N q d t : ℝ)) ∧ 1 / (2 * (kappa13_1 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (kappa13_1 N q d t : ℝ)) * kappa13_1 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (kappa13_1 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ kappa13_1 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem dimension_mul_index_bound_le {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8_1 N q ≤ kappa11_1 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8_1 N q ≤ 2 * d * N ^ 2 * kappa8_1 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11_1 N q d t := Nat.le_succ _

private theorem quadratic_degree_term_le (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9_1 N q t ≤ kappa11_1 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem twice_degree_mul_dimension_le {N q d t : ℕ} : 2 * d * N ≤ kappa11_1 N q d t := by
  have hs : 1 ≤ kappa9_1 N q t + kappa8_1 N q := by unfold kappa8_1; omega
  have h1 : N ≤ N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9_1 N q t + kappa8_1 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := by ring
    _ ≤ kappa11_1 N q d t := Nat.le_succ _

private theorem linear_degree_term_le {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ kappa21_1 N q d t := by
  have hA : 2 * d * N ≤ kappa11_1 N q d t := twice_degree_mul_dimension_le
  unfold kappa21_1
  nlinarith [Nat.zero_le (kappa11_1 N q d t * kappa13_1 N q d t),
    Nat.zero_le (kappa15_1 N q t * kappa20_1 N q t * (8 * d * N + 8))]

private theorem packing_index_count_le {N q t : ℕ} (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) : packing_index_count N q t g ≤ kappa15_1 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5_1 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5_1 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * kappa5_1 N t := by simp
  unfold packing_index_count kappa15_1
  calc kappa9_1 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8_1 N q ≤ kappa9_1 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ kappa9_1 N q t * (N * kappa5_1 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = kappa9_1 N q t * N * kappa5_1 N t := by ring

private theorem coordinate_count_le {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6_1 N q + N * kappa5_1 N t ≤ kappa15_1 N q t := by
  have hs : kappa6_1 N q + 4 ≤ kappa8_1 N q := by unfold kappa8_1; omega
  have hr : 0 < kappa5_1 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < kappa8_1 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8_1 N q * kappa5_1 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6_1 N q ≤ N * N * (kappa8_1 N q * kappa5_1 N t) :=
    le_trans (by omega : kappa6_1 N q ≤ kappa8_1 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have spe_100 : N * kappa5_1 N t ≤ N * N * (kappa8_1 N q * kappa5_1 N t) :=
    calc N * kappa5_1 N t ≤ N * kappa5_1 N t * (N * kappa8_1 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8_1 N q * kappa5_1 N t) := by ring
  unfold kappa15_1 kappa9_1
  calc N * N + kappa6_1 N q + N * kappa5_1 N t ≤ 3 * (N * N * (kappa8_1 N q * kappa5_1 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8_1 N q * kappa5_1 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * kappa8_1 N q * (t + 1) * N * kappa5_1 N t := by ring

private theorem coordinate_field_height_estimate (pre_100 cN coordinate_field_const : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (h_le_3732 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ coordinate_field_const N q d t u * hh) :
    1 + (N : ℝ) * N + ((kappa13_1 N q d t + 1 : ℕ) : ℝ) * d + (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5_1 N t) + L +
      ((kappa5_1 N t + kappa15_1 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u * hh := by
  have hg := coordinate_count_le (q := q) (t := t) hN
  have log_height_nat_cast_le_finrank_mul : N * N + (kappa13_1 N q d t + 1) * d + kappa6_1 N q + N * kappa5_1 N t + 1 +
      (kappa5_1 N t + kappa15_1 N q t) * cN N q d t u + coordinate_field_const N q d t u ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u := by
    unfold kappa23_1
    nlinarith [Nat.zero_le (kappa13_1 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((kappa15_1 N q t + kappa5_1 N t + kappa13_1 N q d t * d + d) * coordinate_field_const N q d t u),
      Nat.zero_le ((kappa15_1 N q t + kappa5_1 N t + kappa13_1 N q d t * d + d + 4) * pre_100 N q d t u)]
  have h_loc_14127 : ((N * N + (kappa13_1 N q d t + 1) * d + kappa6_1 N q + N * kappa5_1 N t + 1 +
      (kappa5_1 N t + kappa15_1 N q t) * cN N q d t u + coordinate_field_const N q d t u : ℕ) : ℝ) ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u := by
    exact_mod_cast log_height_nat_cast_le_finrank_mul
  push_cast at h_loc_14127 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((kappa13_1 N q d t : ℝ) + 1) * d + kappa6_1 N q + N * kappa5_1 N t := by positivity
  have shifted_commutator_sandwich_eq_zero := le_mul_of_one_le_right hC h_le_3732
  have mul_106 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (kappa5_1 N t : ℝ) + kappa15_1 N q t)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_right h_loc_14127 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorial_le_exp_sq (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem coordinate_scale_estimate_1 {N q d t : ℕ} (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {coordinate_scale_bound : ℝ} (h_loc_19003 : (N : ℝ) ≤ coordinate_scale_bound) (h_le_1577 : (kappa11_1 N q d t : ℝ) ≤ coordinate_scale_bound) (heR : (kappa13_1 N q d t : ℝ) ≤ coordinate_scale_bound)
    (h_loc_11357 : (kappa21_1 N q d t : ℝ) ≤ coordinate_scale_bound) (h_arg_12374 : 10 ≤ coordinate_scale_bound) (l : polynomial_index_family_1 N q d (kappa5_1 N t)) :
    polynomial_index_weight N q d t c' h' l ≤ 5 * coordinate_scale_bound ^ 2 := by
  have h_ne_zero_861 : (0 : ℝ) ≤ kappa11_1 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ kappa13_1 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := reciprocal_kappa_bounds N q d t
  have h_loc_20091 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have tan_101 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h_loc_4851 : (kappa11_1 N q d t : ℝ) * kappa13_1 N q d t ≤ coordinate_scale_bound ^ 2 := by
    rw [sq]; exact mul_le_mul h_le_1577 heR he0 (by linarith)
  have h_le_3586 : coordinate_scale_bound ≤ coordinate_scale_bound ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11_1 N q d t : ℝ) + 1 / (2 * kappa13_1 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11_1 N q d t : ℝ) + c' ρ i + 1 / (2 * kappa13_1 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11_1 N q d t : ℝ) - (kappa9_1 N q t * ∑ i, c' ρ i + N * kappa8_1 N q) + 1 / (2 * kappa13_1 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9_1 N q t := Nat.cast_nonneg _
    have h_loc_10252 : ((2 * d * N ^ 2 * kappa9_1 N q t : ℕ) : ℝ) ≤ kappa11_1 N q d t := by exact_mod_cast quadratic_degree_term_le N q d t
    push_cast at h_loc_10252
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left hs hl
    have h_mem_1729 : (0 : ℝ) ≤ (N : ℝ) * kappa8_1 N q := by positivity
    nlinarith
  · show (kappa21_1 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21_1 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21_1 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11_1 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11_1 N q d t : ℝ) + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N q d t ≤ _
      nlinarith
    · show (kappa21_1 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (kappa21_1 N q d t : ℝ) ≤ _
      nlinarith
    · show (kappa21_1 N q d t : ℝ) ≤ _
      nlinarith

private theorem polynomial_index_weight_bound {N q d t u : ℕ} (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : polynomial_index_family_1 N q d (kappa5_1 N t)) : polynomial_index_weight N q d t c' h' l ≤ kappa22_1 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, hlo_156⟩ := auxiliary_degree_lower_bounds N q d t u
  have submodule_independence : 5 * auxiliary_polynomial_degree_bound_1 N q d t u ^ 2 ≤ 20 * auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 := by
    have : auxiliary_polynomial_degree_bound_1 N q d t u ^ 2 ≤ auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_loc_23798 : 5 * (auxiliary_polynomial_degree_bound_1 N q d t u : ℝ) ^ 2 ≤ kappa22_1 N q d t u := by
    exact_mod_cast submodule_independence.trans (auxiliary_degree_pow_le_kappa N q d t u)
  exact (coordinate_scale_estimate_1 hN exists_normalized_moment_derivative hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast hlo_156) l).trans h_loc_23798

private theorem parameter_sum_le_quartic {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (hlo_156 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_mem_2364 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_loc_15306 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem combined_degree_bound_le (N q d t u : ℕ) :
    d * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 1 + 2 * kappa11_1 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      kappa22_1 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, hlo_156⟩ := auxiliary_degree_lower_bounds N q d t u
  exact (parameter_sum_le_quartic hN hq hd hA he hlo_156).trans (auxiliary_degree_pow_le_kappa N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem auxiliary_factor_bound {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (blo_104 : 0 ≤ J) {ψ : 𝓞 F} {eva_110 : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F}
    (hψ : translated_modular_norm.lie_hom_of_commutator ψ ≤ ((2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N q d t) * J)
    (hu : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ (8 * d * N + 8) * J) :
    translated_modular_norm.lie_hom_of_commutator (ψ * ∏ g, eva_110 g ^ packing_index_count N q t g) ≤ (kappa21_1 N q d t : ℝ) * J := by
  have hsum : ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g ^ packing_index_count N q t g) ≤
      (kappa20_1 N q t : ℝ) * kappa15_1 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g ^ packing_index_count N q t g)
        ≤ ∑ _g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (kappa15_1 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (height_pow_le_mul _ _).trans (mul_le_mul (by exact_mod_cast packing_index_count_le g)
            (hu g) (integer_invariant_nonneg _) (Nat.cast_nonneg _))
      _ = (kappa20_1 N q t : ℝ) * kappa15_1 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [fin_prod_bounded_multiindex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, kappa20_1]
          push_cast
          ring
  have hle := (modular_size_mul_le ψ _).trans (add_le_add hψ ((lie_hom_sum _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := reciprocal_kappa_bounds N q d t
  have hw : ((2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N q d t : ℝ) +
      (kappa20_1 N q t : ℝ) * kappa15_1 N q t * (8 * d * N + 8) ≤ kappa21_1 N q d t := by
    unfold kappa21_1
    push_cast
    have h_ne_zero_861 : (0 : ℝ) ≤ kappa11_1 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ kappa13_1 N q d t := Nat.cast_nonneg _
    have h_loc_4851 : (0 : ℝ) ≤ kappa11_1 N q d t * kappa13_1 N q d t := mul_nonneg h_ne_zero_861 he0
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc translated_modular_norm.lie_hom_of_commutator (ψ * ∏ g, eva_110 g ^ packing_index_count N q t g)
      ≤ ((2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N q d t) * J +
        (kappa20_1 N q t : ℝ) * kappa15_1 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N q d t : ℝ) +
        (kappa20_1 N q t : ℝ) * kappa15_1 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (kappa21_1 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw blo_104

private theorem archimedean_coordinate_bound {N q d t u : ℕ} (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_loc_6440 : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (blo_104 : 0 ≤ J) (hI : ArchimedeanMatrixParameters N q d t B h_loc_6440 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {eva_110 : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F}
    {y' : fin_prod_bounded_multiindex N q (kappa5_1 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : fin_prod_bounded_multiindex N q (kappa5_1 N t) → 𝓞 F} {M : ℤ}
    (hF : FinitePlaceMatrixParameters N q d t B T a y o J eva_110 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {sec_103 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : DistinctIndexHeightBounds N q d t u y o' J j₁ j₂ sec_103 M₀ a' cc gg s₀ t₀ h') (l : polynomial_index_family_1 N q d (kappa5_1 N t)) :
    translated_modular_norm.lie_hom_of_commutator (integral_matrix_specialization B (witt_matrix_image num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ l) ≤
      polynomial_index_weight N q d t (infinite_place_coefficient num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_14296 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ kappa21_1 N q d t := by exact_mod_cast linear_degree_term_le (q := q) (t := t) (by omega)
  push_cast at h_loc_14296
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show translated_modular_norm.lie_hom_of_commutator (y b i) ≤ 2 * J
    have h_loc_9582 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.coordinate_norm_le b i]
  · exact hI.epsilon_norm_le ρ
  · show translated_modular_norm.lie_hom_of_commutator (ε ρ * ∑ j, B (witt_matrix_image num h_loc_6440 ρ) i j * y b j) ≤
      (2 * kappa11_1 N q d t + infinite_place_coefficient num c ρ i + 1 / (2 * kappa13_1 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [witt_matrix_image_apply hI.inj, extend_weights_apply hI.inj]
      exact hI.epsilon_mul_sum_norm_le w i b
    · rw [hI.zero ρ hρ, zero_mul, lie_hom_map_zero, extend_weights_eq_zero c hρ, add_zero]
      exact mul_nonneg (by positivity) blo_104
  · show translated_modular_norm.lie_hom_of_commutator (ε ρ * θ) ≤
      (3 * kappa11_1 N q d t - (kappa9_1 N q t * ∑ i, infinite_place_coefficient num c ρ i + N * kappa8_1 N q) + 1 / (2 * kappa13_1 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [extend_weights_apply hI.inj]
      exact hI.epsilon_mul_theta_norm_le w
    · rw [hI.zero ρ hρ, zero_mul, lie_hom_map_zero]
      simp only [extend_weights_eq_zero c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8_1 N q : ℕ) : ℝ) ≤ kappa11_1 N q d t := by exact_mod_cast dimension_mul_index_bound_le (t := t) exists_normalized_moment_derivative
      push_cast at hA
      have t0 := (reciprocal_kappa_bounds N q d t).1
      have h_ne_zero_861 : (0 : ℝ) ≤ kappa11_1 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) blo_104
  · show translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ (kappa21_1 N q d t : ℝ) * J
    exact (hF.upper_bound_eq g).trans (mul_le_mul_of_nonneg_right h_loc_14296 blo_104)
  · exact hF.restricted_bound_eq x
  · exact hF.local_data_eq g
  · fin_cases k
    · exact hI.theta_norm_le
    · exact hI.scaled_sum_norm_le
    · exact auxiliary_factor_bound (by omega) blo_104 hI.scaled_sum_norm_le hF.upper_bound_eq
    · exact hP.size_bound_eq
    · exact hP.size_bound
    · exact hP.integer_ring_witness_eq
    · exact hP.left_bound_eq
    · exact hP.right_bound_eq

private theorem integral_matrix_estimate_1 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    translated_modular_norm.lie_hom_of_commutator (B f).det ≤ (N : ℝ) * N + N * Real.log (integral_matrix_family_height B) := by
  have h_ne_zero_173 : 0 < integral_matrix_family_height B := lt_of_lt_of_le one_pos (one_le_matrix_family_height B)
  have exh_100 : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (one_le_matrix_family_height B)
  refine generator_bound_of_house_le _ (by positivity) ?_
  have h := house_det_le (B f) (fun i j => entry_house_le_matrix_height B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (integral_matrix_family_height B)) N, Real.exp_log h_ne_zero_173]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_sq N) (pow_nonneg h_ne_zero_173.le _)

end Field

theorem number_field_independence_bound : packing_degree_condition := by
  intro pre_100 cN coordinate_field_const finite_point_modification filtered_interpolant h_loc_6447 h_arg_14099 h_arg_3328 h_loc_1383 N q d t u hN F _ _ hd B dif_105 T h_loc_6440 arithmetic_parameter_bound_3 y hli c a J hc1 nor_101
    height_bihomogeneous_le polynomial_relation_iff h_le_7598 h_loc_11950 hinf hfin hvol blo_104 ξ hξ h_arg_11728 h_arg_4997
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (one_le_matrix_family_height B)
  have h_le_3732 : 1 ≤ packing_matrix_height B := by unfold packing_matrix_height; linarith
  have h_le_1965 : Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B - 1 := by unfold packing_matrix_height; linarith
  have hY : pre_100 N q d t u + cN N q d t u + coordinate_field_const N q d t u + 1 ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u := by
    unfold kappa23_1; exact Nat.le_mul_of_pos_left _ (by positivity)
  have submodule_norm_bounds : 4 ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u := by
    unfold kappa23_1
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u → (k : ℝ) * packing_matrix_height B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) blo_104
  have differential_compatibility_5 : 4 ≤ J := by
    have h_loc_6363 : (4 : ℝ) ≤ kappa23_1 pre_100 cN coordinate_field_const N q d t u := by exact_mod_cast submodule_norm_bounds
    nlinarith
  have h_loc_16021 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := finite_point_modification N q d t u hN F hd B dif_105 h_loc_6440 y hli c J hc1 nor_101 hinf (hcF _ (by omega))
  obtain ⟨eva_110, y', A, M, hF⟩ :=
    filtered_interpolant N q d t u hN F hd B dif_105 T arithmetic_parameter_bound_3 y hli a J height_bihomogeneous_le polynomial_relation_iff h_le_7598 h_loc_11950 hfin hI.coordinate_norm_le (hcF _ (by omega))
  obtain ⟨j₁, j₂, sec_103, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_loc_6447 N q d t u hN F hd B y hli J hI.coordinate_norm_le (hcF _ (by omega)) ξ hξ h_arg_11728 h_arg_4997
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have matrix_comparison_of_local_data : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_le_2022 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos matrix_comparison_of_local_data.le hneg.le
    linarith [hP.h_pos]
  have hle_103 : derivation_finset_prod M ≤ J := hF.lower_bound_eq_1.trans (hcF _ (by omega))
  have h_loc_21733 : derivation_finset_prod M₀ ≤ J := hP.integrality_witness_eq.trans (hcF _ (by omega))
  have hsize := archimedean_coordinate_bound hN exists_normalized_moment_derivative h_loc_16021 hI hF hP
  refine ⟨integral_matrix_specialization B (witt_matrix_image num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀, witt_matrix_image num h_loc_6440, M, M₀, sec_103, j₁, j₂,
    infinite_place_coefficient num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      valuation_det_le_of_span := extend_weights_bounds num hc1 nor_101
      hb := h_le_2022
      valuation_automorphy_factor_le := hP.valuation_automorphy_factor_le
      derivation_criterion_of_generators := hP.derivation_criterion_of_generators
      height_data_reindex := ?_
      ne := ?_
      small := ?_ }
  · exact integral_coordinate_comparison B (witt_matrix_image num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ M M₀ sec_103 j₁ j₂ hF.local_family_eq hF.dedekind_identity
      hP.exists_compatible_ring_extension hP.primitive_extension_bound hP.pow_mem_span_of_homogeneous
  · intro x m
    refine generator_bound_of_house_le _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_height_2 _ m).trans ((matrix_entry_polynomial_height_le hN B (witt_matrix_image num h_loc_6440) M M₀ sec_103 hP.valuation_automorphy_factor_le j₁ j₂ x).trans
      ((polynomial_index_degree_estimate (by omega) B M M₀).trans (Real.exp_le_exp.2
        (coordinate_field_height_estimate pre_100 cN coordinate_field_const (by omega) h_le_3732 h_le_1965 hF.lower_bound_eq_1 hP.integrality_witness_eq))))
  · exact polynomial_index_weight_bound hN exists_normalized_moment_derivative (extend_weights_bounds num hc1 nor_101) h_le_2022 hP.h_le
  · have h_loc_23798 : ∀ n : ℕ, n ≤ kappa22_1 N q d t u → (n : ℝ) * J ≤ kappa22_1 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_loc_16021
    obtain ⟨hNB, -, h_loc_15222, -, -, hwB, hlo_156⟩ := auxiliary_degree_lower_bounds N q d t u
    have h_loc_24226 : d * kappa21_1 N q d t ≤ kappa22_1 N q d t u := by
      have := auxiliary_degree_pow_le_kappa N q d t u
      have h2 : d * kappa21_1 N q d t ≤ auxiliary_polynomial_degree_bound_1 N q d t u * auxiliary_polynomial_degree_bound_1 N q d t u := Nat.mul_le_mul h_loc_15222 hwB
      have h3 : auxiliary_polynomial_degree_bound_1 N q d t u * auxiliary_polynomial_degree_bound_1 N q d t u ≤ auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h_le_4383 : 2 * d * N ≤ kappa22_1 N q d t u := by
      have := auxiliary_degree_pow_le_kappa N q d t u
      have h2 : d * N ≤ auxiliary_polynomial_degree_bound_1 N q d t u * auxiliary_polynomial_degree_bound_1 N q d t u := Nat.mul_le_mul h_loc_15222 hNB
      have h3 : auxiliary_polynomial_degree_bound_1 N q d t u * auxiliary_polynomial_degree_bound_1 N q d t u ≤ auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : integral_matrix_specialization B (witt_matrix_image num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ (polynomial_index_sequence 0) =
          (∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g := rfl
      rw [hz]
      have hφ : translated_modular_norm.lie_hom_of_commutator ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g) ≤ (kappa21_1 N q d t : ℝ) * J :=
        hsize (polynomial_index_family_1.exists_scaled_comparison_maps)
      have h_ne_zero_999 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.exists_weighted_pullback_1
      have hu0 : ∀ g, Algebra.norm ℤ (eva_110 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.window_unit_ne_zero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (eva_110 g) : ℤ) : ℝ) ^ packing_index_count N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) : ℝ)| +
          ∑ g, (packing_index_count N q t g : ℝ) * Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)| ≤
          derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_int_le _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h_ne_zero_999)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_arg_14099 N q d t u _ _ _ _ _ J hN exists_normalized_moment_derivative (by linarith) hvol hI.kappa_inequality hF.local_exponent_sum_sub_correction hsum⟩
      calc derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g))
          ≤ d * translated_modular_norm.lie_hom_of_commutator ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ * ∏ g, eva_110 g ^ packing_index_count N q t g) := (h_loc_1383 d F hd _).1
        _ ≤ d * ((kappa21_1 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * kappa21_1 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_loc_23798 _ h_loc_24226
    | succ j =>
      have hz : integral_matrix_specialization B (witt_matrix_image num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ (polynomial_index_sequence (j + 1)) = cc := rfl
      rw [hz]
      have h_loc_16871 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.coefficient_condition_eq
      refine ⟨?_, h_arg_3328 N q d t u h' _ J hN exists_normalized_moment_derivative (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_int_le _)) (j + 1) (by omega) hj⟩
      have h_loc_20091 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_loc_16021
      calc derivation_finset_prod (Algebra.norm ℤ cc) ≤ d * translated_modular_norm.lie_hom_of_commutator cc := (h_loc_1383 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.size_bound.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_loc_23798 _ h_le_4383
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.modulus_ne_zero_1) hP.integer_ring_data_eq) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.exists_weighted_pullback_1
    · exact Algebra.norm_ne_zero_iff.2 hP.g_ne_zero
    · exact Algebra.norm_ne_zero_iff.2 hP.coefficient_condition_eq
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (dif_105 f)
  · show derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ kappa22_1 N q d t u * J
    have h1 := integer_height_mul_le (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := integer_height_mul_le (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := integer_height_mul_le (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := integer_height_mul_le (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := integer_height_mul_le (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ)) (Algebra.norm ℤ gg)
    have abv_100 := product_complexity_le_sum Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h_loc_20091 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
    obtain ⟨-, -, t2⟩ := reciprocal_kappa_bounds N q d t
    have evr_100 : derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13_1 N q d t * θ)) ≤
        d * ((2 * kappa11_1 N q d t * kappa13_1 N q d t + 1 + 2 * kappa11_1 N q d t) * J) := by
      refine (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.scaled_sum_norm_le.trans ?_) has_matrix_derivative_at_ratio)
      refine mul_le_mul_of_nonneg_right ?_ h_loc_16021
      nlinarith
    have blm_100 : derivation_finset_prod (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.integer_ring_witness_eq has_matrix_derivative_at_ratio)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have def_100 : derivation_finset_prod (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.size_bound.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_loc_16021)) has_matrix_derivative_at_ratio)
    have h_loc_1625 : Real.log (integral_matrix_family_height B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have polynomial_matrix_data_1 : ∑ f, derivation_finset_prod (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, derivation_finset_prod (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((integral_matrix_estimate_1 B f).trans (by
                have := mul_le_mul_of_nonneg_left h_loc_1625 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) has_matrix_derivative_at_ratio)
        _ = _ := by simp
    have h_loc_5254 : (d : ℝ) * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 1 + 2 * kappa11_1 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ kappa22_1 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (combined_degree_bound_le N q d t u)
      have e : ((d * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 1 + 2 * kappa11_1 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 1 + 2 * kappa11_1 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right h_loc_5254 h_loc_16021
    linarith only [h1, h2, h3, h4, h5, abv_100, evr_100, blm_100, def_100, polynomial_matrix_data_1, hle_103, h_loc_21733, e1, e2]

end w_arith.Roth_1.Subspace_1
