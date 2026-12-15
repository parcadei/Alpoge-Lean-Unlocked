module
public import P.ExistsScalarPreimage_M00352

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open Matrix Complex w_arith.AbelianHeights_1 w_arith.AnalyticHypotheses

variable {g : ℕ}

abbrev level_matrix_index (g M : ℕ) : Type :=
  Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M

abbrev matrix_index (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

private theorem exists_nat_pow_root_of_unity {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def integral_four_matrix : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem real_four_matrix_apply (k m : Fin 4) : real_four_matrix k m = 1 / 2 - (integral_four_matrix k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [real_four_matrix, integral_four_matrix]

private theorem four_coordinate_sum_identity {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (integral_four_matrix k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (integral_four_matrix k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem derivation_rank_family_bound {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → Der_100 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * theta_phase (fun i j => (a i j : ℝ) / M) β *
            theta_multiset_expression S τ (transform_four_rows (fun i j => (a i j : ℝ) / M) α)
              (binary_coordinate_transform (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, theta_partial_derivative (S k) M τ (fun j => ∑ i, (real_four_matrix k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have h_ne_zero_173 : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose uniform_bound_self_adjoint_integral_matrix hsa using ha'
  choose exists_subst_hom_preserving_constant qua_113 using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = uniform_bound_self_adjoint_integral_matrix j - ∑ m, integral_four_matrix k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = exists_subst_hom_preserving_constant j - ∑ m, integral_four_matrix k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have h_loc_10644 : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : Der_100 g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        theta_multiderivative_term s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * theta_partial_derivative s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := theta_congruence_and_derivatives hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using h_loc_10644
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have h_loc_10337 : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have h_loc_2273 : (H : ℝ) ≠ 0 := by exact_mod_cast h_ne_zero_173
  have h_loc_1738 : (H : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_173
  have hshift : ∀ α, transform_four_rows (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := four_coordinate_sum_identity k real_four_matrix real_four_matrix_apply h_loc_2273 hMr (fun m => (a m j : ℝ)) (uniform_bound_self_adjoint_integral_matrix j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [transform_four_rows]
    rw [h, ha']
    push_cast
    ring
  have h_loc_9650 : ∀ (z : Fin 4 → Fin g → ℂ) β, binary_coordinate_transform (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (real_four_matrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (real_four_matrix k m : ℂ) = 1 / 2 - (integral_four_matrix k m : ℂ) := fun k m => by
      rw [real_four_matrix_apply]
      push_cast
      ring
    have h := four_coordinate_sum_identity k (fun k m => (real_four_matrix k m : ℂ)) ht h_loc_1738 h_loc_10337 (fun m => (b m j : ℂ)) (exists_subst_hom_preserving_constant j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast qua_113 j)
    simp only [binary_coordinate_transform, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_pow_root_of_unity hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have height_bound_prod : ∏ k, theta_multiderivative_term (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (real_four_matrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, theta_partial_derivative (S k) M τ (fun j => ∑ i, (real_four_matrix k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, h_loc_9650]
  simp only [theta_multiset_expression, theta_phase]
  rw [height_bound_prod, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem exists_theta_indices_of_even_sums {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → Der_100 g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → Der_100 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (real_four_matrix k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, theta_partial_derivative 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, theta_partial_derivative 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, theta_partial_derivative ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (real_four_matrix i k : ℂ) *
              ∏ m, theta_partial_derivative ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have exi_115 : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := derivation_rank_family_bound hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => exi_115 _ (he j).1) (fun j => exi_115 _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, theta_partial_derivative (S i) M τ (z i) (e i) = theta_multiset_expression S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [theta_multiset_expression, theta_partial_derivative, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, theta_partial_derivative 0 M τ (z i) (e i) = theta_multiset_expression 0 τ _ _ from hP 0 τ z, theta_four_row_transformation hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, theta_singleton_expansion hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (real_four_matrix i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem theta_partial_derivative_neg {M : ℕ} (hM : 0 < M) (c : Der_100 g M) :
    ∃ (c' : Der_100 g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        theta_partial_derivative S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * theta_partial_derivative S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := theta_congruence_and_derivatives hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← theta_multiderivative_term_neg]
  unfold theta_partial_derivative
  congr 1 <;> funext j <;> simp <;> ring

private theorem exists_theta_derivative_expansion {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Der_100 g M}
    (h : rank_quadruple_relation a b c d) :
    ∃ (q : matrix_index g → level_matrix_index g M) (n : matrix_index g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d *
            (theta_partial_derivative 0 M τ z b * theta_partial_derivative {j} M τ z a - theta_partial_derivative 0 M τ z a * theta_partial_derivative {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * theta_partial_derivative 0 M τ z (q p).1 * theta_partial_derivative 0 M τ z (q p).2.1 *
            theta_partial_derivative 0 M τ 0 (q p).2.2.1 * theta_partial_derivative {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := exists_theta_indices_of_even_sums hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (real_four_matrix k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [real_four_matrix, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : level_matrix_index g M → ℂ,
      ∀ x, F x = theta_partial_derivative 0 M τ z x.1 * theta_partial_derivative 0 M τ z x.2.1 * theta_partial_derivative 0 M τ 0 x.2.2.1 *
        theta_partial_derivative {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, theta_partial_derivative ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, theta_partial_derivative ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, real_four_matrix, hF]
        ring
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem period_algebra_map_eq_1 (F : polynomial_index_space_1 g) :
    period_algebra_map g F = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g F) := rfl

private theorem period_derivative_relation (M : ℕ) (j : Fin g) (a : Der_100 g M) :
    period_coord_derivation j (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (theta_period_value M a)) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (standard_matrix_index g * rank_condition_matrix_data {j} M 1 a) := by
  rw [period_derivation_base_scalar, theta_period_value, Derivation.leibniz,
    coordinate_derivation_period_matrix, coordinate_derivation_cons, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem holomorphic_ext {f f' : matrix_index_family_3 g} (h : ∀ x, holomorphic_subalgebra.value_1 x f = holomorphic_subalgebra.value_1 x f') :
    f = f' := Subtype.ext (funext h)

private theorem matrix_scaling_relation (x : period_domain_open g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : Der_100 g M) : holomorphic_subalgebra.value_1 x (rank_condition_matrix_data s M r c) =
      theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem value_right_coordinate (x : period_domain_open g) : holomorphic_subalgebra.value_1 x (standard_matrix_index g) = x.1 (.inr none) := rfl

private theorem value_left_coordinate (x : period_domain_open g) :
    holomorphic_subalgebra.value_1 x (polynomial_algebra_map g (distinguished_polynomial_index g)) = x.1 (.inl none) := rfl

private theorem theta_partial_at_zero (x : period_domain_open g) (s : Multiset (Fin g)) (M : ℕ)
    (c : Der_100 g M) : holomorphic_subalgebra.value_1 x (polynomial_algebra_map g (polynomial_index_of_multiset s M c)) =
      theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 (.inl t)) 0 c := rfl

theorem theta_derivative_product_formula {ι : Type} [Fintype ι] {M : ℕ} {a b c d : Der_100 g M} (q : ι → level_matrix_index g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d *
          (theta_partial_derivative 0 M τ z b * theta_partial_derivative {j} M τ z a - theta_partial_derivative 0 M τ z a * theta_partial_derivative {j} M τ z b) =
        ∑ x : ι, l x * theta_partial_derivative 0 M τ z (q x).1 * theta_partial_derivative 0 M τ z (q x).2.1 *
          theta_partial_derivative 0 M τ 0 (q x).2.2.1 * theta_partial_derivative {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
        (period_scalar_of_rank_data_1 M b * period_coord_derivation j (period_scalar_of_rank_data_1 M a) -
          period_scalar_of_rank_data_1 M a * period_coord_derivation j (period_scalar_of_rank_data_1 M b)) =
      ∑ x : ι, algebraMap ℂ (period_scalar_algebra g) (l x) * period_scalar_of_rank_data_1 M (q x).1 * period_scalar_of_rank_data_1 M (q x).2.1 *
        period_algebra_map g (theta_constant M (q x).2.2.1) * period_generator M (q x).2.2.2 j := by
  have hA :
      (2 : matrix_index_family_3 g) ^ g * polynomial_algebra_map g (theta_constant M c) * polynomial_algebra_map g (theta_constant M d) *
          (theta_period_value M b * (standard_matrix_index g * rank_condition_matrix_data {j} M 1 a) -
            theta_period_value M a * (standard_matrix_index g * rank_condition_matrix_data {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (matrix_index_family_3 g) (l x) * theta_period_value M (q x).1 * theta_period_value M (q x).2.1 *
          polynomial_algebra_map g (theta_constant M (q x).2.2.1) * polynomial_algebra_map g (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M (q x).2.2.2) := by
    refine holomorphic_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      theta_period_value, theta_constant, matrix_scaling_relation, value_right_coordinate, value_left_coordinate,
      theta_partial_at_zero, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (matrix_index_family_3 g) (period_scalar_algebra g)] at h
  simp only [period_scalar_of_rank_data_1, period_derivative_relation, period_generator, period_algebra_map_eq_1, map_mul]
  linear_combination h

theorem period_theta_product_formula {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Der_100 g M}
    (h : rank_quadruple_relation a b c d) :
    ∃ (q : matrix_index g → level_matrix_index g M) (n : matrix_index g → ℕ), ∀ j : Fin g,
      (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
          (period_scalar_of_rank_data_1 M b * period_coord_derivation j (period_scalar_of_rank_data_1 M a) -
            period_scalar_of_rank_data_1 M a * period_coord_derivation j (period_scalar_of_rank_data_1 M b)) =
        ∑ p, algebraMap ℂ (period_scalar_algebra g) (exp (2 * Real.pi * I / M) ^ n p) * period_scalar_of_rank_data_1 M (q p).1 *
          period_scalar_of_rank_data_1 M (q p).2.1 * period_algebra_map g (theta_constant M (q p).2.2.1) * period_generator M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := exists_theta_derivative_expansion hM h2 h
  exact ⟨q, n, theta_derivative_product_formula q _ hrel⟩

theorem period_determinant_identity {M : ℕ} (c : ℕ) (E : Fin g → Der_100 g M) :
    period_scalar_1 g c * (Matrix.of fun i j => period_generator M (E i) j).det = c * period_algebra_map g (rank_index_polynomial M E) := by
  symm
  have hm : (Matrix.of fun i j => period_generator M (E i) j) =
      (period_algebra_map g).mapMatrix (distinguished_polynomial_index g • Matrix.of fun i j => polynomial_index_of_multiset {j} M (E i)) := by
    ext i j
    rfl
  rw [period_scalar_1, rank_index_polynomial, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end w_arith.AbelianHeights_1.PolynomialRelations_11
