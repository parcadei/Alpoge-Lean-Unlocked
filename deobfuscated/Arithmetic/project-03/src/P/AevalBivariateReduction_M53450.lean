module
public import P.LocalPresentationMonic_M16532

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {σ : ValuativeRankOneBounds} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.FilteredRationalSection → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace ValuativeRankOneBounds

private theorem aeval_aeval_eq_zero_of_dvd {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem aeval_aeval_eq_of_dvd_sub {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact aeval_aeval_eq_zero_of_dvd h0 h)

theorem aeval_bivariate_reduction (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (wed_100 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : bivariate_total_degree_le_1 d q) :
    aevalAeval X₀ Y₀ (σ.polynomial_coordinate_value N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [polynomial_coordinate_value, map_polynomial_of_coefficients_1, ← hu, ← wed_100, hq.eval_homogenization_mul]

theorem eval_eq_of_unit_denominator (h0 : aevalAeval X₀ Y₀ (G σ.subfield_degree_condition_holds_1) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (wed_100 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.bivariate_polynomial_1 G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.eight_times_genus_sub_one + 2) *
          aevalAeval X₀ Y₀ (σ.bivariate_polynomial_1 G N c) ^ σ.eight_times_genus_sub_one) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.eight_times_genus_sub_one ^ 2 * (aevalAeval X₀ Y₀ (σ.bivariate_relation_1 G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.subfield_degree_condition_holds_1)) ^ (σ.eight_times_genus_sub_one - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), bivariate_total_degree_le_1 (k * σ.eight_times_genus_sub_one ^ 2) q' → σ.AffineChartSections G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.eight_times_genus_sub_one + 2) *
      aevalAeval X₀ Y₀ (σ.bivariate_polynomial_1 G N c) ^ σ.eight_times_genus_sub_one) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.eight_times_genus_sub_one ^ 2 * (aevalAeval X₀ Y₀ (σ.bivariate_relation_1 G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.subfield_degree_condition_holds_1)) ^ (σ.eight_times_genus_sub_one - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.eight_times_genus_sub_one + 2) * aevalAeval X₀ Y₀ (σ.bivariate_polynomial_1 G N c) ^ σ.eight_times_genus_sub_one),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := aeval_aeval_eq_of_dvd_sub h0 hT
  simp only [map_mul, map_pow] at h
  rw [aeval_bivariate_reduction hu wed_100 hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.section_coordinate_relation {x : σ.ChartCoefficientIndex → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (padic_auxiliary_polynomial_1 x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (section_polynomial x (σ.s c 0)) = aevalAeval X₀ Y₀ (section_polynomial x (σ.s c 1)))
    (wed_100 : v * aevalAeval X₀ Y₀ (section_polynomial x (σ.s c 0)) = aevalAeval X₀ Y₀ (section_polynomial x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (section_polynomial x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c))) :
    aevalAeval u v (exists_local_hypersurface_presentation x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (exists_local_hypersurface_presentation x c))) ∧
      aevalAeval u v (auxiliary_variable_polynomial_transform x c (σ.s c 0)) * aevalAeval u v (chart_bivariate_polynomial x c) =
        aevalAeval u v (derivative (exists_local_hypersurface_presentation x c)) ^ (4 * σ.eight_times_genus_sub_one + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (section_polynomial x s) = aevalAeval u v (auxiliary_variable_polynomial_transform x c s) * κ ^ σ.wt s := by
  have hq := (local_presentation_degree_condition x c).derivative_coeff_bound
  have heq : aevalAeval u v (exists_local_hypersurface_presentation x c) = 0 := by
    have h1 := aeval_aeval_eq_zero_of_dvd h0 (h.eqn c)
    rw [aeval_bivariate_reduction hu wed_100 (local_presentation_degree_condition x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [bivariate_polynomial_1, aeval_bivariate_reduction hu wed_100 hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := aeval_aeval_eq_of_dvd_sub (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := eval_eq_of_unit_denominator (G := exists_local_hypersurface_presentation x) (N := section_polynomial x) h0 hu wed_100 hd hp
    have ht := fun s => hκ (σ.wt s) (section_polynomial x s) (auxiliary_variable_polynomial_transform x c s) (auxiliary_transform_degree_bound x c s) (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.weight_eq_four c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
