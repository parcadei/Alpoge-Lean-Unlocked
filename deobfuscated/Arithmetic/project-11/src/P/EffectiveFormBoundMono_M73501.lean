import P.SublatticeShiftAndTailConditions_M88220
import P.Jump_M41329
import P.ValuationLeOneOfIsIntegral_M28886

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
namespace archimedean_place_bound
open _root_.NumberField MvPolynomial w_arith.V.EffectiveForm_1

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem aeval_rat_cast {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem directional_map_cast {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    map_of_equiv_add_smul (fun i => (e i : F)) (fun i => (v i : F)) f = ((map_of_equiv_add_smul e v f : ℚ) : F) := by
  simp only [map_of_equiv_add_smul, aeval_rat_cast, Rat.cast_sum, Rat.cast_mul]

theorem padic_norm_directional_eval_bound (w : AbsoluteValue F ℝ) {p n : ℕ}
    (com_102 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (map_of_equiv_add_smul e v f) ≤ padicNorm p (aeval e f) * c) :
    w (map_of_equiv_add_smul (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [directional_map_cast, aeval_rat_cast, com_102, com_102, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem directional_map_variable {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : map_of_equiv_add_smul y u
    (X a) = u a := by
  classical
  simp [map_of_equiv_add_smul, pderiv_X, Pi.single_apply]

theorem differential_variable_sub {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    map_of_equiv_add_smul y u (X a - X b) = u a - u b := by
  rw [← directional_map_variable y u a, ← directional_map_variable y u b]
  simp only [map_of_equiv_add_smul, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem directional_map_one_add_var {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    map_of_equiv_add_smul y u (C 1 + X i) = u i := by
  rw [← directional_map_variable y u i]
  simp only [map_of_equiv_add_smul, map_add, pderiv_C, zero_add]

theorem effective_form_bound_mono (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (exists_bihomogeneous_coordinates σ σ g g' P P).1 h hP

theorem degree_coeff_bound_variable (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (exists_bihomogeneous_coordinates σ σ 0 0 0 0).2.2.1 i

theorem bounded_sub_variables (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) {σ : Type} (i j : σ) : Bounded_1 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (exists_bihomogeneous_coordinates σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (degree_coeff_bound_variable exists_bihomogeneous_coordinates i)
      ((exists_bihomogeneous_coordinates σ σ 1 1 (X j) 0).2.2.2.2.1 (degree_coeff_bound_variable exists_bihomogeneous_coordinates j))

theorem one_add_var_bounded (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) {σ : Type} (i : σ) : Bounded_1 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (exists_bihomogeneous_coordinates σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((exists_bihomogeneous_coordinates σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (degree_coeff_bound_variable exists_bihomogeneous_coordinates i)

theorem large_degree_power_bounds {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.add_two_le_majorant_1 g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.apply_le_iterate_succ h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.mat_101 h2 h2) (by norm_num)⟩

theorem factorial_pow_dvd_factorial_mul (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (factorial_pow_dvd_factorial_mul B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem generator_coordinate_is_integral {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (PolynomialNorms.exists_sum_mul_of_mem_gen z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [PolynomialNorms.exists_sum_mul_of_mem_gen, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open _root_.NumberField MvPolynomial w_arith.V.EffectiveForm_1
    ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound

theorem archimedean_bound_9 : PolynomialNorms.archimedean_place_bound := by
  intro exists_bihomogeneous_coordinates exists_finsupp_finite_place_exponents radical inertia_action_of_finite_order strict G G' hG speed g d m F _ _ τ z R e v a con_105 hinj hint
      h_loc_1568 he wed_100 h_loc_4218
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at wed_100
  have h_mem_1336 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h_mem_1336]
  obtain ⟨h_loc_22652, h_loc_20404⟩ := large_degree_power_bounds hG g
  have finsupp_identity : g + 2 + 2 ≤ G (g + 2) := hG.1.add_two_le_majorant_1 _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨h_le_4971, nhds_within_eq_of_generation_bounds, hw, -⟩ := exists_finsupp_finite_place_exponents F
  apply NumberFieldIdeals_1.polynomial_valuation_bound.integral_of_finite_places_le_one_2
  intro w
  obtain ⟨hn, com_102, -, -⟩ := hw w
  obtain ⟨p, hlo_148⟩ : ∃ p, h_le_4971 w = p := ⟨_, rfl⟩
  rw [hlo_148] at com_102
  have := Fact.mk p.2
  have h_le_6503 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using NumberFieldIdeals_1.polynomial_valuation_bound.abs_rat_le_one_of_not_dvd_den (F := F) com_102 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (inertia_action_of_finite_order _ hB0).2 F w.1 hw1
    have h_loc_14555 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w := com_102
    have hΛ : ∀ f, Bounded_1 (G (g + 2)) f →
        w.1 (map_of_equiv_add_smul (PolynomialNorms.exists_sum_mul_of_mem_gen z) (PolynomialNorms.coordinate_factor z β) f) ≤ ((1 : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w * w.1
            (aeval (PolynomialNorms.exists_sum_mul_of_mem_gen z) f) := by
      intro f hf
      rw [he, wed_100]
      have h := h_loc_4218 f (effective_form_bound_mono exists_bihomogeneous_coordinates h_loc_22652 hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact padic_norm_directional_eval_bound w.1 h_loc_14555 e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (effective_form_bound_mono exists_bihomogeneous_coordinates (by omega) (degree_coeff_bound_variable exists_bihomogeneous_coordinates a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    NumberFieldIdeals_1.polynomial_valuation_bound.valuation_le_one_of_is_integral (hint a) w)
    rw [one_mul, directional_map_variable, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (factorial_pow_dvd_factorial_mul (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial h_loc_20404)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_le_6503 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have projection_intertwines_matrix : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_loc_6042 : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using NumberFieldIdeals_1.polynomial_valuation_bound.place_lt_one_of_padic_norm_lt_one (F := F) com_102 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have szp_100 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h_mem_1336]
    obtain ⟨hn', h_loc_15598, -, -⟩ := hw w'
    have hq' : h_le_4971 w' = p := by
      by_contra eva_108
      have := Fact.mk (h_le_4971 w').2
      have h1 := h_loc_15598 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => eva_108 (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h_loc_15598
    have form_nonneg_of_mem : nhds_within_eq_of_generation_bounds w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w' := h_loc_15598
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h_loc_11524 : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_loc_6042 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk h_loc_21313 =>
      h_loc_11524 k (Nat.dvd_factorial hk h_loc_21313)
    have pol_110 : PolynomialNorms.SublatticeShiftAndTailConditions w'.1 (G (g + 2)) 1 := by
      have hT := (inertia_action_of_finite_order _ hB0).2 F w'.1 hw1
      rwa [h_loc_11524 _ (Nat.factorial_dvd_factorial h_loc_22652)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w' with h_arg_9361
    have h_le_3902 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, Bounded_1 (G (g + 2)) f →
        w'.1 (map_of_equiv_add_smul (PolynomialNorms.exists_sum_mul_of_mem_gen z) (PolynomialNorms.coordinate_factor z β) f) ≤ Λ * w'.1 (aeval (PolynomialNorms.exists_sum_mul_of_mem_gen z) f) := by
      intro f hf
      rw [he, wed_100]
      have h := h_loc_4218 f (effective_form_bound_mono exists_bihomogeneous_coordinates h_loc_22652 hf) p p.2
      refine padic_norm_directional_eval_bound w'.1 hv' e v f (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (effective_form_bound_mono exists_bihomogeneous_coordinates (by omega) (bounded_sub_variables exists_bihomogeneous_coordinates a₁ b₁)) pol_110 hinj h_le_3902.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, differential_variable_sub, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := generator_coordinate_is_integral z hint i
        rwa [he] at h
      have h := NumberFieldIdeals_1.polynomial_valuation_bound.valuation_le_one_of_is_integral hc w'
      rw [h_loc_15598] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) form_nonneg_of_mem).1 h
    have h_loc_21795 : ∀ i, w'.1 (PolynomialNorms.coordinate_factor z β i) ≤ 1 := by
      intro i
      rw [wed_100]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h_loc_18471 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := h_loc_4218 (X i) (effective_form_bound_mono exists_bihomogeneous_coordinates (by omega) (degree_coeff_bound_variable exists_bihomogeneous_coordinates i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [directional_map_variable, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have h_loc_7839 : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := h_loc_4218 (C 1 + X i)
              (effective_form_bound_mono exists_bihomogeneous_coordinates (by omega) (one_add_var_bounded exists_bihomogeneous_coordinates i)) p p.2
          have exi_115 : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [exi_115, if_pos (Or.inr h_loc_7839), h_loc_7839, directional_map_one_add_var] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_loc_18471)
    have tangent_size_one_of_height_axioms : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) form_nonneg_of_mem
    have hlt := strict F w'.1 d Λ z β hw1 tangent_size_one_of_height_axioms (fun k hk entry_bound_and_exists_pullback => hunit k hk (by omega))
      (fun b => NumberFieldIdeals_1.polynomial_valuation_bound.valuation_le_one_of_is_integral (hint b) w') h_loc_21795 hdiff a
    have h_loc_9804 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h_loc_15598 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h_arg_9361]
      simpa using h
    rw [map_mul, h_loc_9804]
    exact (inv_mul_lt_iff₀ h_le_3902).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R h_loc_1568 p.2 projection_intertwines_matrix szp_100 w hwp
  rw [← h_mem_1336] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h_le_6503 _)).trans hle

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
