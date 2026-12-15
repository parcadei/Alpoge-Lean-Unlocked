module
public import P.Positivity_M36938
public import P.FourTupleEntries_M52658
public import P.RealFourMatrixApply_M04883
public import P.ThetaValueEqZeroShift_M24649
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial Matrix Complex w_arith.V.EffectiveForm_1

variable {g : ℕ}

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

private theorem even_signed_sum (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem even_sum_first_characteristics {M : ℕ} {a b c d : Der_100 g M} (h : rank_quadruple_relation a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → Der_100 g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem even_sum_second_characteristics {M : ℕ} {a b c d : Der_100 g M} (h : rank_quadruple_relation a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → Der_100 g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem theta_signed_translation {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    theta_multiderivative_term s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * theta_partial_derivative s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [theta_partial_derivative]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, theta_multiderivative_term_neg, theta_partial_derivative, Int.cast_neg, Int.cast_one]

private theorem theta_signed_transform {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → Der_100 g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    theta_multiset_expression S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * theta_partial_derivative (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => theta_signed_translation (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem exists_characteristic_of_even_sums {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → Der_100 g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → Der_100 g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, ∃ m : ℕ, l p = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, theta_partial_derivative 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, theta_partial_derivative 0 M τ (fun t => ∑ r, (real_four_matrix k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                theta_partial_derivative ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (real_four_matrix i k : ℂ) * (real_four_matrix i' k' : ℂ) *
                ∏ m, theta_partial_derivative ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (real_four_matrix m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := derivation_rank_family_bound hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => even_signed_sum ε _ hε (hχ₁ t))
    (fun t => even_signed_sum ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := theta_signed_transform 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, theta_four_row_transformation hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← theta_signed_transform _ τ χ ε hε z, theta_double_derivative_sum hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (real_four_matrix i k : ℂ) * (real_four_matrix i' k' : ℂ) * e

private theorem four_matrix_double_sum (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (real_four_matrix i k : ℂ) * (real_four_matrix i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, real_four_matrix]
  ring


private theorem four_tuple_entries {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem sum_four_indices_commute {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def pair_index_vector (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem pair_index_eq_sign (e : Fin 2 × Fin 2) (i : Fin 4) : pair_index_vector e i = 1 ∨ pair_index_vector e i = -1 := by
  fin_cases i <;> simp [pair_index_vector, neg_one_pow_eq_or]

private theorem multiset_derivative_product (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((pair_index_vector e 0 * pair_index_vector e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((pair_index_vector e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, pair_index_vector,
    four_tuple_entries, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem multiset_derivative_power_factor (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((pair_index_vector e 0 * pair_index_vector e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((pair_index_vector e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← multiset_derivative_product, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem rank_pair_relation {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    {a b c d : Der_100 g M} (h : rank_quadruple_relation a b c d) :
    ∃ (q : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) →
        Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M)
      (u : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℤ)
      (n : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℕ),
      (∀ p, u p = 1 ∨ u p = -1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * theta_partial_derivative 0 M τ 0 (q p).1 *
          theta_partial_derivative 0 M τ 0 (q p).2.1 * theta_partial_derivative 0 M τ 0 (q p).2.2.1 * theta_partial_derivative 0 M τ 0 (q p).2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d *
            (theta_partial_derivative {j} M τ 0 a * theta_partial_derivative {k} M τ 0 b + theta_partial_derivative {k} M τ 0 a * theta_partial_derivative {j} M τ 0 b) =
          ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * theta_partial_derivative 0 M τ 0 (q p).1 *
            theta_partial_derivative 0 M τ 0 (q p).2.1 * theta_partial_derivative 0 M τ 0 (q p).2.2.1 *
            theta_partial_derivative {j, k} M τ 0 (q p).2.2.2 := by
  classical
  choose q l hl H using fun e => exists_characteristic_of_even_sums hM h2 ![a, b, c, d] (pair_index_vector e) (pair_index_eq_sign e)
    (even_sum_first_characteristics h) (even_sum_second_characteristics h)
  choose n hn using hl
  have hu : ∀ p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2),
      pair_index_vector p.1 0 * pair_index_vector p.1 1 = 1 ∨ pair_index_vector p.1 0 * pair_index_vector p.1 1 = -1 := fun p => by
    rcases pair_index_eq_sign p.1 0 with h0 | h0 <;> rcases pair_index_eq_sign p.1 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨fun p => (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0),
    fun p => pair_index_vector p.1 0 * pair_index_vector p.1 1, fun p => n p.1 p.2, hu, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((pair_index_vector e 0 * pair_index_vector e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      four_tuple_entries] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, pair_index_vector]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((pair_index_vector e 0 * pair_index_vector e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sum_four_indices_commute (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, four_matrix_double_sum,
      Pi.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, hz] at key
    rw [multiset_derivative_power_factor (fun s m => theta_partial_derivative s M τ 0 (![a, b, c, d] m))] at key
    simp only [four_tuple_entries] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

private theorem bounded_mono {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : s ≤ t) (hP : Bounded_1 s P) :
    Bounded_1 t P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s t P 0).1 h hP

private theorem variable_bounded_by_one {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0
  exact h i

private theorem bounded_const_of_nat_abs_le_one {σ : Type} {m : ℤ} (hm : m.natAbs ≤ 1) : Bounded_1 0 (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0
  exact h m (by simpa using hm)

private theorem bounded_mul_of_bounded_factors {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (hQ : Bounded_1 t Q) :
    Bounded_1 (s + t) (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ s t P Q
  exact h hP hQ

private theorem bounded_pow_6 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (k : ℕ) :
    Bounded_1 (k * s) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ s s P P
  exact h hP k

private theorem bounded_sum {σ ι : Type} {s : ℕ} (S : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, Bounded_1 s (f i)) : Bounded_1 (s + S.card) (∑ i ∈ S, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ ι s s 0 0
  exact (h S f hf).1

private theorem matrix_relation_self {M : ℕ} (a : Der_100 g M) (e e' : rank_condition_space g M) :
    rank_quadruple_relation e.1 e'.1 a a := fun j =>
  ⟨by rw [add_assoc]; exact ((e.2 j).1.add (e'.2 j).1).add ⟨_, rfl⟩,
    by rw [add_assoc]; exact ((e.2 j).2.add (e'.2 j).2).add ⟨_, rfl⟩⟩

private theorem exp_eq_residue_character_pow {M : ℕ} (hM : 0 < M) (m : ℕ) :
    exp (2 * Real.pi * I / M) ^ m = residue_character_component M ^ (8 * M * (m % M)) := by
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_loc_9582 : residue_character_component M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
    rw [residue_character_component, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h1 : exp (2 * Real.pi * I / M) ^ M = 1 := by
    rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [pow_mul, h_loc_9582]
  conv_lhs => rw [← Nat.mod_add_div m M, pow_add, pow_mul, h1, one_pow, mul_one]

private theorem degree_bound_le_growth {G G' : ℕ → ℕ} (hG : Lift G G') (g M : ℕ) :
    8 * M * M + 3 + 2 * 2 * (2 ^ g * 2 ^ g) ≤ G' (g + M) := by
  have h := hG.1
  have hM1 : M ≤ G^[1] (g + M) := (Nat.le_add_left M g).trans (h.le_iterate_of_growth 1 _)
  have hg1 : g ≤ G^[1] (g + M) := (Nat.le_add_right g M).trans (h.le_iterate_of_growth 1 _)
  have hk : ∀ k ≤ 1000, k ≤ G^[2] (g + M) := fun k hk => hk.trans (h.thousand_le_majorant _)
  have h_le_3113 : 8 * M ≤ G^[3] (g + M) := h.mat_101 (hk 8 (by norm_num)) (h.up hM1 (by norm_num))
  have h_le_5409 : 8 * M * M ≤ G^[4] (g + M) := h.mat_101 h_le_3113 (h.up hM1 (by norm_num))
  have h2g : 2 ^ g ≤ G^[2] (g + M) := h.two_pow_succ_le_of_scale_separation hg1
  have h_le_1744 : 2 ^ g * 2 ^ g ≤ G^[3] (g + M) := h.mat_101 h2g h2g
  have h_lt_382 : 2 * 2 * (2 ^ g * 2 ^ g) ≤ G^[4] (g + M) := h.mat_101 (h.up (hk 4 (by norm_num)) (by norm_num)) h_le_1744
  have hA : 8 * M * M + 3 ≤ G^[5] (g + M) := h.lev_100 h_le_5409 (h.up (hk 3 (by norm_num)) (by norm_num))
  exact hG.le (h.lev_100 hA (h.up h_lt_382 (by norm_num))) (by norm_num)

private theorem aeval_character_monomial {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u : ℤ) (m : ℕ)
    (x y z : Der_100 g M) :
    aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) (theta_value_at_level M τ))
        (C u * X none ^ (8 * M * (m % M)) * X (some x) * X (some y) * X (some z)) =
      (u : ℂ) * exp (2 * Real.pi * I / M) ^ m * theta_partial_derivative 0 M τ 0 x * theta_partial_derivative 0 M τ 0 y *
        theta_partial_derivative 0 M τ 0 z := by
  simp only [map_mul, map_pow, aeval_C, aeval_X, Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, map_intCast,
    theta_value_at_level, theta_value_eq_zero_shift, exp_eq_residue_character_pow hM]

private theorem sum_fibers_mul {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → κ) (f : ι → ℂ)
    (F : κ → ℂ) : ∑ c, (∑ p ∈ Finset.univ.filter (fun p => t p = c), f p) * F c = ∑ p, f p * F (t p) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ t (fun p => f p * F (t p))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

public theorem number_field_polynomial_criterion_24 : positivity_polynomial_height_condition := by
  classical
  intro G G' hG g M hM h2
  choose q u n hu H using fun (a : Der_100 g M) (e e' : rank_condition_space g M) =>
    rank_pair_relation hM h2 (matrix_relation_self a e e')
  refine ⟨fun a e e' c => ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c),
    C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) *
      X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1), fun a e e' => ⟨fun c => ⟨?_, ?_⟩, fun τ hτ => ?_⟩⟩
  · have h_loc_5629 : ∀ p, Bounded_1 (8 * M * M + 3) (C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) *
        X (some (q a e e' p).1) * X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1) :
          MvPolynomial (Option (Der_100 g M)) ℤ) := fun p => by
      have hC : Bounded_1 0 (C (u a e e' p) : MvPolynomial (Option (Der_100 g M)) ℤ) :=
        bounded_const_of_nat_abs_le_one (by rcases hu a e e' p with h | h <;> simp [h])
      have hk : 8 * M * (n a e e' p % M) ≤ 8 * M * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM).le
      refine bounded_mono ?_ (bounded_mul_of_bounded_factors (bounded_mul_of_bounded_factors (bounded_mul_of_bounded_factors (bounded_mul_of_bounded_factors hC
        (bounded_pow_6 (variable_bounded_by_one none) _)) (variable_bounded_by_one _)) (variable_bounded_by_one _)) (variable_bounded_by_one _))
      simp only [mul_one, zero_add]
      linarith
    have hcard : (Finset.univ.filter fun p => (q a e e' p).2.2.2 = c).card ≤ 2 * 2 * (2 ^ g * 2 ^ g) :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun])
    exact bounded_mono ((Nat.add_le_add_left hcard _).trans (degree_bound_le_growth hG g M))
      (bounded_sum _ _ fun p _ => h_loc_5629 p)
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun p _ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_)
    have := ((((isWeightedHomogeneous_C (fun o : Option (Der_100 g M) => o.elim 0 fun _ => (1 : ℕ))
      (u a e e' p)).mul ((isWeightedHomogeneous_X ℤ _ none).pow (8 * M * (n a e e' p % M)))).mul
        (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).1))).mul
          (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.1))).mul
            (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.2.1))
    simpa using this
  · dsimp only
    have hθ : ∀ c, theta_value_at_level M τ c = theta_partial_derivative 0 M τ 0 c := fun c => theta_value_eq_zero_shift M τ 0 c
    have wed_100 : ∀ c, aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) (theta_value_at_level M τ))
        (∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), C (u a e e' p) *
          X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) * X (some (q a e e' p).2.1) *
            X (some (q a e e' p).2.2.1)) =
        ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), (u a e e' p : ℂ) *
          exp (2 * Real.pi * I / M) ^ n a e e' p * theta_partial_derivative 0 M τ 0 (q a e e' p).1 *
            theta_partial_derivative 0 M τ 0 (q a e e' p).2.1 * theta_partial_derivative 0 M τ 0 (q a e e' p).2.2.1 := fun c => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => aeval_character_monomial hM τ _ _ _ _ _
    refine ⟨?_, fun j k => ?_⟩
    · simp only [wed_100, hθ]
      rw [sum_fibers_mul (fun p => (q a e e' p).2.2.2)]
      exact (H a e e' τ hτ).1
    · simp only [wed_100, hθ, period_polynomial_coordinate]
      rw [sum_fibers_mul (fun p => (q a e e' p).2.2.2), ← (H a e e' τ hτ).2 j k]
      ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion
