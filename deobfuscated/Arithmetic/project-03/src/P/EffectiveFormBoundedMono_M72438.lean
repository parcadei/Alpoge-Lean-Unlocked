module
public import P.RealFourMatrixApply_M04883
public import P.AlgOfSizeMono_M77159

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem residue_character_pow_eq_exp {M : ℕ} (hM : 0 < M) : residue_character_component M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [residue_character_component, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem exp_div_pow_eq_pow_mod {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem coordinate_root_eq_residue_character (T : FramedConeData g M) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk T.root) =
      algebraMap ℂ (period_scalar_algebra g) (residue_character_component M) := by
  rw [FramedConeData.map_coordinate_eq_period_fraction, T.map_root_1,
    show algebraMap ℂ (relative_polynomial g) (residue_character_component M) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) from rfl,
    period_fraction_map_algebra_map, AlgHom.commutes]

theorem FramedConeData.coordinate_root_pow_mod (T : FramedConeData g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (period_scalar_algebra g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.root ^ (8 * M * (n % M)))) := by
  rw [exp_div_pow_eq_pow_mod hM, ← residue_character_pow_eq_exp hM, ← pow_mul]
  simp only [map_pow, coordinate_root_eq_residue_character]

theorem FramedConeData.coordinate_rank_polynomial_eq (T : FramedConeData g M) (E : Fin g → Der_100 g M) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.D E)) = T.c * period_algebra_map g (rank_index_polynomial M E) := by
  rw [FramedConeData.map_coordinate_eq_period_fraction, T.map_matrix_element, period_map_smul]

theorem period_scalar_of_generating_point (T : FramedConeData g M) {N : ℕ} {k : Fin T.r}
    (P : GeneratingPointData (T.polynomial_level_index_type N k) (Der_100 g M) g (period_scalar_of_rank_data_1 (g := g) M))
    (hPc : P.index_eq = period_generator M) (h_mem_1051 : P.volume = period_scalar_1 g T.c) (E : Fin g → Der_100 g M)
    (j : Fin g) (e : Der_100 g M) :
    ∑ l, P.polynomial_list_entry E j l * period_generator M e l =
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.D (Function.update E j e))) := by
  have h := P.minor_update_expansion E j e
  rw [hPc] at h
  rw [h, P.matrix_strict_bound, h_mem_1051, hPc, period_determinant_identity, FramedConeData.coordinate_rank_polynomial_eq]

theorem period_scalar_cone_relation (T : FramedConeData g M) {N : ℕ} {k : Fin T.r}
    (P : GeneratingPointData (T.polynomial_level_index_type N k) (Der_100 g M) g (period_scalar_of_rank_data_1 (g := g) M))
    (h_loc_13041 : ∀ j f, P.deriv j f = period_coord_derivation j f) (E : Fin g → Der_100 g M) (j : Fin g)
    (a b : Der_100 g M) :
    period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) - period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b) =
      ∑ l, P.polynomial_list_entry E j l * (period_scalar_of_rank_data_1 M b * period_coord_derivation l (period_scalar_of_rank_data_1 M a) -
        period_scalar_of_rank_data_1 M a * period_coord_derivation l (period_scalar_of_rank_data_1 M b)) := by
  simp [GeneratingPointData.field, Finset.mul_sum, ← Finset.sum_sub_distrib, h_loc_13041]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem period_scalar_of_even_level (T : FramedConeData g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : GeneratingPointData (T.polynomial_level_index_type N k) (Der_100 g M) g (period_scalar_of_rank_data_1 (g := g) M))
    (h_loc_13041 : ∀ j f, P.deriv j f = period_coord_derivation j f) (hPc : P.index_eq = period_generator M)
    (h_mem_1051 : P.volume = period_scalar_1 g T.c) (E : Fin g → Der_100 g M) (j : Fin g) {a b c d : Der_100 g M}
    (h : rank_quadruple_relation a b c d) :
    ∃ (q : matrix_index g → level_matrix_index g M) (n : matrix_index g → ℕ),
      (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
          (period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) -
            period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b)) =
        ∑ p, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.index_equiv_3.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            period_scalar_of_rank_data_1 M (q p).1 * period_scalar_of_rank_data_1 M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := period_theta_product_formula hM h2 h
  refine ⟨q, n, ?_⟩
  rw [period_scalar_cone_relation T P h_loc_13041, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
      (P.polynomial_list_entry E j l * (period_scalar_of_rank_data_1 M b * period_coord_derivation l (period_scalar_of_rank_data_1 M a) -
        period_scalar_of_rank_data_1 M a * period_coord_derivation l (period_scalar_of_rank_data_1 M b))) =
      P.polynomial_list_entry E j l * ((2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
        (period_scalar_of_rank_data_1 M b * period_coord_derivation l (period_scalar_of_rank_data_1 M a) -
          period_scalar_of_rank_data_1 M a * period_coord_derivation l (period_scalar_of_rank_data_1 M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := period_scalar_of_generating_point T P hPc h_mem_1051 E j (q p).2.2.2
  simp only [map_mul, FramedConeData.period_map_inverse_index_theta, ← FramedConeData.coordinate_root_pow_mod T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem effective_form_bounded_mono_1 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded_1 a P) : Bounded_1 b P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P P).1 hab h

private theorem bounded_mul_of_bounded_1 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_bounded_pow {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (e : ℕ) : Bounded_1 (e * a) (P ^ e) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem variable_bounded_1 (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem bounded_constant_nat_cast (m : ℕ) : Bounded_1 m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem bounded_finset_sum_1 {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded_1 a (f i)) :
    Bounded_1 (a + Fintype.card ι) (∑ i, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem bounded_ite_zero {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : Bounded_1 a P) :
    Bounded_1 a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (bombieri_lang_height_conjecture_holds_1 σ σ a a P P).2.1

end Bounds

theorem FramedConeSizeBound.card_derivation_rank_conditions_le {T : FramedConeData g M} {s : ℕ} (hs : FramedConeSizeBound T s) :
    card (Der_100 g M) ≤ s := by
  obtain ⟨τ, _, y, hy, extended_function_family⟩ := hs.sized
  have h := extended_function_family.2.1
  have hc : card (Der_100 g M) = card T.cone.θ := (Fintype.card_congr T.index_equiv_3).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem sum_group_by_projection {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_le_7084 : A →+* B) (h_le_7728 : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, h_le_7728 (h_le_7084 (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then h_le_7728 (h_le_7084 (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite h_le_7084, apply_ite h_le_7728, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem period_scalar_bound_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ} {T : FramedConeData g M}
    (hL : polynomial_level_condition g M) (hs : FramedConeSizeBound T s) {N : ℕ} (k : Fin T.r)
    (P : GeneratingPointData (T.polynomial_level_index_type N k) (Der_100 g M) g (period_scalar_of_rank_data_1 (g := g) M))
    (h_loc_13041 : ∀ j f, P.deriv j f = period_coord_derivation j f) (hPc : P.index_eq = period_generator M)
    (h_mem_1051 : P.volume = period_scalar_1 g T.c) (E : Fin g → Der_100 g M) (j : Fin g) (a b : Der_100 g M) :
    ∃ Q : Der_100 g M × Der_100 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, Bounded_1 (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : period_scalar_algebra g) *
          algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) ^ 2 *
          (period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) -
            period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b)) =
        ∑ p, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (Q p)) * period_scalar_of_rank_data_1 M p.1 *
          period_scalar_of_rank_data_1 M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : Der_100 g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, rank_data_compatible c a → rank_data_compatible d r₂ → rank_quadruple_relation a b c d := by
    intro c d hc hd i
    obtain ⟨h1, h_loc_21736⟩ := hc i
    obtain ⟨h3, h_loc_24669⟩ := hd i
    obtain ⟨h4, h_loc_2751⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have hlo_102 : ∀ c d, ∃ (q : matrix_index g → level_matrix_index g M) (n : matrix_index g → ℕ),
      rank_data_compatible c a → rank_data_compatible d r₂ →
      (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
          (period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) -
            period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b)) =
        ∑ p, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.index_equiv_3.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            period_scalar_of_rank_data_1 M (q p).1 * period_scalar_of_rank_data_1 M (q p).2.1 := by
    intro c d
    by_cases hcd : rank_data_compatible c a ∧ rank_data_compatible d r₂
    · obtain ⟨q, n, h⟩ := period_scalar_of_even_level T hM h2 P h_loc_13041 hPc h_mem_1051 E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using hlo_102
  obtain ⟨N₁, U₁, hN₁, h_arg_6135, hU₁, hch₁⟩ := exists_bounded_rank_polynomials hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, h_loc_24790, hU₂, hch₂⟩ := exists_bounded_rank_polynomials hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ h_arg_6135
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ h_loc_24790
  set term : Der_100 g M × Der_100 g M × matrix_index g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.index_equiv_3.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with h_loc_5629
  refine ⟨fun p => ∑ x, if (rank_data_compatible x.1 a ∧ rank_data_compatible x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.card_derivation_rank_conditions_le
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => Num_100.iterate_le_size_add_mul hG hi le_rfl
    have h_loc_21473 : 1000 ≤ G^[2] s := Num_100.thousand_le_majorant hG s
    have polynomial_data_16 : (G^[2] s)! ≤ G^[3] s := Num_100.factorial_mul_exp_pow_le hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have val_151 : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have valuation_condition_of_analytic_hypotheses : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul val_151 valuation_condition_of_analytic_hypotheses).trans ((Num_100.mat_101 hG polynomial_data_16 polynomial_data_16).trans (h5 4 (by norm_num)))
    have h_loc_9582 : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := Num_100.mat_101 hG (by omega) (Num_100.le_iterate_of_growth hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := Num_100.mat_101 hG a1 (Num_100.le_iterate_of_growth hG 3 s)
      exact Num_100.mat_101 hG a2 (Num_100.le_iterate_of_growth hG 4 s)
    have h_le_6222 : s ≤ G^[5] s := Num_100.le_iterate_of_growth hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have abv_100 : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ abv_100).trans (Num_100.mat_101 hG le_rfl le_rfl)
    have h_loc_15046 : ∀ x, Bounded_1 (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have h_le_6398 : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ h_loc_9582
        gcongr
      have hb := bounded_mul_of_bounded_1 (bounded_mul_of_bounded_1 (bounded_mul_of_bounded_1 (bounded_constant_nat_cast (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (bounded_mul_of_bounded_1 (bounded_mul_of_bounded_1 (mv_polynomial_bounded_pow hs.filtered_piece_le_homogeneous_image.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (variable_bounded_1 (Sum.inl (T.index_equiv_3.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.filtered_piece_le_homogeneous_image.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine effective_form_bounded_mono_1 ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (Der_100 g M × Der_100 g M × matrix_index g) ≤ G^[6] s := by
      have h_loc_8932 : card (matrix_index g) = 2 * (2 ^ g * 2 ^ g) := by simp [matrix_index]
      rw [Fintype.card_prod (Der_100 g M), Fintype.card_prod (Der_100 g M) (matrix_index g), h_loc_8932]
      have evr_100 : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (Num_100.two_pow_succ_le_of_scale_separation hG le_rfl)
      have blm_100 : 2 ^ g * 2 ^ g ≤ G^[2] s := Num_100.mat_101 hG evr_100 evr_100
      have def_100 : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := Num_100.mat_101 hG (by omega) blm_100
      have par_102 : card (Der_100 g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        Num_100.mat_101 hG (hcc.trans (Num_100.le_iterate_of_growth hG 3 s)) def_100
      have auxiliary_height_bound : card (Der_100 g M) * (card (Der_100 g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        Num_100.mat_101 hG (hcc.trans (Num_100.le_iterate_of_growth hG 4 s)) par_102
      exact auxiliary_height_bound.trans (Num_100.iterate_le_size_add_mul hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact effective_form_bounded_mono_1 (Num_100.lev_100 hG le_rfl hcard) (bounded_finset_sum_1 _ fun x => bounded_ite_zero _ (h_loc_15046 x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : period_scalar_algebra g) = ((K₁ * K₂ : ℕ) : period_scalar_algebra g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : period_scalar_algebra g) *
        (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (U₁ c)) *
          (if rank_data_compatible c a then period_algebra_map g (theta_constant M c) else 0)) *
        (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (U₂ d)) *
          (if rank_data_compatible d r₂ then period_algebra_map g (theta_constant M d) else 0)) *
        ((2 : period_scalar_algebra g) ^ g * (period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) -
            period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b))) =
        ∑ i, if rank_data_compatible c a ∧ rank_data_compatible d r₂ then
          algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (term (c, d, i))) *
            period_scalar_of_rank_data_1 M (q c d i).1 * period_scalar_of_rank_data_1 M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : rank_data_compatible c a
      · by_cases hd : rank_data_compatible d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : period_scalar_algebra g) *
                algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (U₁ c)) *
                algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (U₂ d)) *
                ((2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
                  (period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) -
                    period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [h_loc_5629, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : period_scalar_algebra g) *
          ((N₁ : period_scalar_algebra g) * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k))) *
          ((N₂ : period_scalar_algebra g) * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k))) *
          ((2 : period_scalar_algebra g) ^ g * (period_scalar_of_rank_data_1 M b * P.field E j (period_scalar_of_rank_data_1 M a) -
            period_scalar_of_rank_data_1 M a * P.field E j (period_scalar_of_rank_data_1 M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if rank_data_compatible c a ∧ rank_data_compatible d r₂ then
          algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (term (c, d, i))) *
            period_scalar_of_rank_data_1 M (q c d i).1 * period_scalar_of_rank_data_1 M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : period_scalar_algebra g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := sum_group_by_projection (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g))
            (fun x : Der_100 g M × Der_100 g M × matrix_index g =>
              rank_data_compatible x.1 a ∧ rank_data_compatible x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => period_scalar_of_rank_data_1 M p.1 * period_scalar_of_rank_data_1 M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end w_arith.AbelianHeights_1.PolynomialRelations_11
