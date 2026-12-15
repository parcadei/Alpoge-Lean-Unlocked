import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace prime_polynomial_of_matrix

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem coordinate_dichotomy_eq_of_same_class {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem coordinate_derivative_of_simple_root {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : AbsoluteValueExtensionPoint L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : AbsoluteValueExtensionPoint L t, 0 ≤ m * ψ b + eta_100 (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : AbsoluteValueExtensionPoint L t, 0 ≤ ψ b + eta_100 (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, matrix_bounds_of_pow] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + eta_100 (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end prime_polynomial_of_matrix

theorem prime_polynomial_of_matrix : valuation_level_of_normal_level_subgroup := by
  intro k L Ω _ _ _ t h ψ hψ h_loc_21451
  classical
  have hM := k.valuation_matrix_of_block_normal_form h
  obtain ⟨⟨N, hN⟩, period_pairing_add_left_1⟩ := hψ
  obtain ⟨hme_108, π, h_surj_33, h_loc_15697, h_mem_1340, h_arg_2415, -⟩ := hM.exists_finsupp_finite_place_exponents N
  obtain ⟨s, hs⟩ := hM.finite N _ period_pairing_add_left_1
  set S := s.image π with hS
  let transform_root_certificate : Place_1 L N.1 → AbsoluteValueExtensionPoint L t := fun P => (h_surj_33 P).choose
  have h_le_4639 : ∀ P, π (transform_root_certificate P) = P := fun P => (h_surj_33 P).choose_spec
  let c : Place_1 L N.1 → ℝ := fun P => ψ (transform_root_certificate P) / (transform_root_certificate P).exists_adjoin_coeffs_of_valuation_cover N
  have h_loc_9247 : ∀ b, ψ b = c (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro b
    have hs' : AbsoluteValueExtensionPoint.SamePowerClasses N (transform_root_certificate (π b)) b := (h_loc_15697 _ _).1 (h_le_4639 _)
    have hu : (transform_root_certificate (π b)).exists_adjoin_coeffs_of_valuation_cover N = b.exists_adjoin_coeffs_of_valuation_cover N := prime_polynomial_of_matrix.coordinate_dichotomy_eq_of_same_class hs'
    have hpos := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
    have h_loc_7902 : ψ (transform_root_certificate (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, h_loc_7902]
    field_simp
  have h_mem_621 : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (transform_root_certificate P) with h0 | ⟨b', hb', h_loc_19963⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← h_le_4639 P]
      exact (h_loc_15697 _ _).2 fun a ha => (h_loc_19963 a ha).symm
  let cf : Place_1 L N.1 →₀ ℝ := Finsupp.onFinset S c h_mem_621
  have h_loc_9668 : mul_volume_ball_le_lintegral_of_circle_average ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := funext fun b => by
      rw [h_loc_9247 b]
      rfl
    rw [e, (h_arg_2415 cf).2, Finsupp.onFinset_sum h_mem_621 (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← h_loc_9668] at h1
    exact absurd h_loc_21451 (not_lt.2 h1)
  have : IsCurveFunctionField L N.1 := hme_108
  obtain ⟨X⟩ := k.linear_independent_of_local_matrix (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((prime_matrix_condition_of_siegel_geometry L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have h_loc_12456 : (prime_matrix_condition_of_siegel_geometry L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (prime_matrix_condition_of_siegel_geometry L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at h_loc_12456
    linarith
  let D : CartierDivisor L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have exists_weighted_homogeneous_monic_relation : (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) < D.finrank_adjoin_le_card_of_galois_labels := by
    have e : D.finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) : ℝ) < (D.finrank_adjoin_le_card_of_galois_labels : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have h_loc_4634 := k.has_100.chart_compatibility L N.1 X D
  have hpos : 0 < finrank L (galois_double_theta_translate L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (galois_double_theta_translate L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (galois_double_theta_translate L D) := by linarith
    exact_mod_cast h1
  have eva_108 : galois_double_theta_translate L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  have h_le_2234 := (k.has_100.algebraic_extension_condition_1 L N.1 D f).1 hf
  have h_loc_4076 : (f : Ω) ≠ 0 := by exact_mod_cast eq_zero_of_rat_mul_integral
  refine prime_polynomial_of_matrix.coordinate_derivative_of_simple_root hm0 h.closed ψ (f : Ω) h_loc_4076 fun b => ?_
  rw [h_mem_1340 b f, h_loc_9247 b]
  have hu := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
  rcases h_le_2234 (π b) with h0 | hle
  · exact absurd h0 eq_zero_of_rat_mul_integral
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) + ((π b).valuation_pow_degree_le_of_total_degree_le f : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N =
        ((m : ℝ) * c (π b) + (π b).valuation_pow_degree_le_of_total_degree_le f) * b.exists_adjoin_coeffs_of_valuation_cover N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (h_mem_621 _ h')
      have h4 : (0 : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
