module
public import P.HasDerivAtThetaLine_M92538
public import P.ExistsSurjectiveResidueMap_M44222

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def level_coefficient_ring (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * Real.pi * I / M)}

def rank_quadruple_relation {M : ℕ} (a b c d : Der_100 g M) : Prop :=
  ∀ j, Even ((a.1 j : ℕ) + b.1 j + c.1 j + d.1 j) ∧ Even ((a.2 j : ℕ) + b.2 j + c.2 j + d.2 j)

private theorem exp_two_pi_div_mem (M : ℕ) : exp (2 * Real.pi * I / M) ∈ level_coefficient_ring M :=
  Algebra.subset_adjoin (Set.mem_singleton _)

private theorem exp_root_pow_mem (M n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n ∈ level_coefficient_ring M :=
  pow_mem (exp_two_pi_div_mem M) n

private theorem exp_two_pi_int_mul_div_mem {M : ℕ} (hM : 0 < M) (m : ℤ) :
    exp (2 * Real.pi * I * m / M) ∈ level_coefficient_ring M := by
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
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact exp_root_pow_mem M _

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

theorem theta_index_relation {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → Der_100 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ level_coefficient_ring M) ∧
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
  · refine mul_mem ?_ (prod_mem fun k _ => exp_root_pow_mem M _)
    convert exp_two_pi_int_mul_div_mem hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j) using 2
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

private theorem exists_algebraic_linear_representation {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] {M : ℕ}
    (l : ι → κ → ℂ) (q : ι → κ → X) (hl : ∀ α β, l α β ∈ level_coefficient_ring M) :
    ∃ L : X → ℂ, (∀ x, L x ∈ level_coefficient_ring M) ∧
      ∀ F : X → ℂ, ∑ α, ∑ β, l α β * F (q α β) = ∑ x, L x * F x := by
  refine ⟨fun x => ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2,
    fun x => sum_mem fun p _ => hl p.1 p.2, fun F => ?_⟩
  calc ∑ α, ∑ β, l α β * F (q α β) = ∑ p : ι × κ, l p.1 p.2 * F (q p.1 p.2) :=
        (Fintype.sum_prod_type' fun α β => l α β * F (q α β)).symm
    _ = ∑ x, ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2 * F (q p.1 p.2) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]

private theorem derivation_rank_expansion {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → Der_100 g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → Der_100 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ level_coefficient_ring M) ∧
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
  obtain ⟨q, l, hl, h⟩ := theta_index_relation hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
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

theorem exists_theta_product_coefficients {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Der_100 g M}
    (h : rank_quadruple_relation a b c d) :
    ∃ l : Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M → ℂ,
      (∀ x, l x ∈ level_coefficient_ring M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d *
            (theta_partial_derivative 0 M τ z b * theta_partial_derivative {j} M τ z a - theta_partial_derivative 0 M τ z a * theta_partial_derivative {j} M τ z b) =
          ∑ x, l x * theta_partial_derivative 0 M τ z x.1 * theta_partial_derivative 0 M τ z x.2.1 * theta_partial_derivative 0 M τ 0 x.2.2.1 *
            theta_partial_derivative {j} M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := derivation_rank_expansion hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  obtain ⟨L₁, hL₁, h_arg_12685⟩ := exists_algebraic_linear_representation l (fun α β => (q α β 0, q α β 1, q α β 3, q α β 2)) hl
  obtain ⟨L₂, hL₂, h_arg_9622⟩ := exists_algebraic_linear_representation l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (real_four_matrix k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [real_four_matrix, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M → ℂ,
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
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination h_arg_12685 F + h_arg_9622 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem exists_theta_duplication_coefficients {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {e b c d : Der_100 g M}
    (h : rank_quadruple_relation e b c d) :
    ∃ l : Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M → ℂ,
      (∀ x, l x ∈ level_coefficient_ring M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ (g + 1) * theta_partial_derivative {j} M τ 0 e * theta_partial_derivative 0 M τ ((2 : ℂ) • z) b *
            theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d =
          ∑ x, l x * theta_partial_derivative 0 M τ z x.1 * theta_partial_derivative 0 M τ z x.2.1 *
            (theta_partial_derivative 0 M τ z x.2.2.2 * theta_partial_derivative {j} M τ z x.2.2.1 -
              theta_partial_derivative 0 M τ z x.2.2.1 * theta_partial_derivative {j} M τ z x.2.2.2) := by
  obtain ⟨q, l, hl, hR⟩ := derivation_rank_expansion hM h2 ![e, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose not_countable_image_ball nn hneg using fun x : Der_100 g M => theta_partial_derivative_neg hM x
  have hm : ∀ α β, l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) ∈
      level_coefficient_ring M := fun α β => mul_mem (hl α β)
    (mul_mem (exp_root_pow_mem M _) (exp_root_pow_mem M _))
  obtain ⟨L₁, hL₁, h_arg_12685⟩ := exists_algebraic_linear_representation _ (fun α β => (q α β 1, not_countable_image_ball (q α β 3), q α β 0, not_countable_image_ball (q α β 2))) hm
  obtain ⟨L₂, hL₂, h_arg_9622⟩ := exists_algebraic_linear_representation _ (fun α β => (q α β 0, not_countable_image_ball (q α β 2), q α β 1, not_countable_image_ball (q α β 3))) hm
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, -z, -z] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (real_four_matrix k m : ℂ) * (![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [real_four_matrix, Fin.sum_univ_four]
  have h1 := (hR τ hτ ![0, (2 : ℂ) • z, 0, 0] ![z, z, -z, -z] hw).2 0 j
  obtain ⟨F, hF⟩ : ∃ F : Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M → ℂ,
      ∀ x, F x = theta_partial_derivative 0 M τ z x.1 * theta_partial_derivative 0 M τ z x.2.1 *
        (theta_partial_derivative 0 M τ z x.2.2.2 * theta_partial_derivative {j} M τ z x.2.2.1 -
          theta_partial_derivative 0 M τ z x.2.2.1 * theta_partial_derivative {j} M τ z x.2.2.2) := ⟨_, fun _ => rfl⟩
  calc _ = 2 * ((2 : ℂ) ^ g * ∏ m, theta_partial_derivative ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![e, b, c, d] m)) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 1, not_countable_image_ball (q α β 3), q α β 0, not_countable_image_ball (q α β 2)) +
          l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 0, not_countable_image_ball (q α β 2), q α β 1, not_countable_image_ball (q α β 3))) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, real_four_matrix, hF, hneg]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination h_arg_12685 F + h_arg_9622 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem exists_theta_expansion_1 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (c : Der_100 g M) :
    ∃ l : Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M → ℂ,
      (∀ x, l x ∈ level_coefficient_ring M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * theta_partial_derivative 0 M τ z c ^ 4 =
          ∑ x, l x * theta_partial_derivative 0 M τ ((2 : ℂ) • z) x.1 * theta_partial_derivative 0 M τ 0 x.2.1 *
            theta_partial_derivative 0 M τ 0 x.2.2.1 * theta_partial_derivative 0 M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := derivation_rank_expansion hM h2 (fun _ => c) fun j =>
    ⟨⟨(c.1 j : ℕ) + c.1 j, by simp only [Fin.sum_univ_four]; ring⟩,
      ⟨(c.2 j : ℕ) + c.2 j, by simp only [Fin.sum_univ_four]; ring⟩⟩
  obtain ⟨L, hL, h_le_8086⟩ := exists_algebraic_linear_representation l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hw : ∀ k, (![(2 : ℂ) • z, 0, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (real_four_matrix k m : ℂ) * (fun _ => z : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [real_four_matrix, Fin.sum_univ_four]
    ring
  have h0 := (hR τ hτ (fun _ => z) ![(2 : ℂ) • z, 0, 0, 0] hw).1
  obtain ⟨F, hF⟩ : ∃ F : Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M → ℂ,
      ∀ x, F x = theta_partial_derivative 0 M τ ((2 : ℂ) • z) x.1 * theta_partial_derivative 0 M τ 0 x.2.1 *
        theta_partial_derivative 0 M τ 0 x.2.2.1 * theta_partial_derivative 0 M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ i : Fin 4, theta_partial_derivative 0 M τ ((fun _ => z : Fin 4 → Fin g → ℂ) i)
          ((fun _ => c : Fin 4 → Der_100 g M) i) := by
        simp
    _ = ∑ α, ∑ β, l α β * F (q α β 0, q α β 1, q α β 2, q α β 3) := by
        rw [h0]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.prod_univ_four, hF]
    _ = ∑ x, L x * F x := h_le_8086 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

end w_arith.AbelianHeights_1
