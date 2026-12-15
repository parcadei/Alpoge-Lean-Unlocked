module
public import P.TransformedParameterCompatibility_M22726
public import P.ExistsChartForParameterFiber_M04861
public import P.CoordinateHeightNonneg_M26918
public import P.AevalSmulOfIsHomogeneous_M32628
public import P.NormalLevelIterationBound_M76497

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

namespace compatibility_condition_2

theorem effective_form_bound_mono {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : w_arith.V.EffectiveForm_1.Bounded_1 g q) (hg : g ≤ g') :
    w_arith.V.EffectiveForm_1.Bounded_1 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem effective_coset_condition_mono {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} (h : effective_coset_condition_1 g θ ρ ω) (hg : g ≤ g') :
    effective_coset_condition_1 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  refine ⟨h1, ⟨μ, hμ, effective_form_bound_mono h_loc_15469 hg, h_arg_11062⟩, h3.trans hg, h4.trans hg, h5.trans hg, abv_100.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, effective_form_bound_mono hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := h_loc_9582 a b l
    exact ⟨q, effective_form_bound_mono hq hg, e⟩

theorem self_le_dimension_degree_bound (g : ℕ) : g ≤ dimension_degree_bound g := by
  unfold dimension_degree_bound
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem le_dimension_degree_bound {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ dimension_degree_bound g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold dimension_degree_bound
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem dimension_degree_estimate {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ dimension_degree_bound g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ dimension_degree_bound g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold dimension_degree_bound
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem bounded_variable_height_estimate [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → bounded_variable_type r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (bounded_variable_type r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (homogeneous_polynomial_of_coeffs (w p.1 p.2)).support,
        logHeight₁ ((homogeneous_polynomial_of_coeffs (w p.1 p.2)).coeff α) ≤
      (dimension_degree_bound g : ℝ) ^ 4 * t + (dimension_degree_bound g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := dimension_degree_estimate hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (bounded_variable_type r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_bounded_variables_le r d).trans (Nat.pow_le_pow_left (by omega) _)
  have h_loc_18014 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← h_loc_22791] at hN h_loc_18014 hK1 hK2
  obtain ⟨pri_104, h_arg_604⟩ : ∃ pri_104 : ℝ, pri_104 = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← h_arg_604] at hw ⊢
  have h_loc_10630 : 0 ≤ pri_104 := by
    rw [h_arg_604]
    exact Nat.cast_nonneg _
  obtain ⟨Y, h_loc_21456⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * pri_104 := ⟨_, rfl⟩
  rw [← h_loc_21456] at hw
  have hY : 0 ≤ Y := by
    rw [h_loc_21456]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) h_loc_10630)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (homogeneous_polynomial_of_coeffs (w p.1 p.2)).support, logHeight₁ ((homogeneous_polynomial_of_coeffs (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * pri_104) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have hle_103 : (Fintype.card (bounded_variable_type r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * pri_104 ≤ N * Y + N ^ 2 * pri_104 :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) h_loc_10630)
    calc ∑ α ∈ (homogeneous_polynomial_of_coeffs (w d i)).support, logHeight₁ ((homogeneous_polynomial_of_coeffs (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := log_height_coeff_le_sum _
      _ ≤ ∑ _e : bounded_variable_type r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * pri_104) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (bounded_variable_type r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * pri_104) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * pri_104) := mul_le_mul hle_103 hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_loc_10630)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast h_loc_18014
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * pri_104) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * pri_104)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * pri_104)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_loc_10630)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * pri_104 := by
        rw [h_loc_21456]
        ring
    _ ≤ (dimension_degree_bound g : ℝ) ^ 4 * t + (dimension_degree_bound g : ℝ) ^ 5 * pri_104 :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) h_loc_10630)

theorem kernel_bound_le_quartic {a c S t δ pri_104 q mem_span_bounded_kernel_vectors has_normalized_inverse_data : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h_loc_10630 : 0 ≤ pri_104) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * pri_104) (h : mem_span_bounded_kernel_vectors ≤ a * (c + S) + has_normalized_inverse_data * δ) :
    mem_span_bounded_kernel_vectors ≤ a * q ^ 4 * (c + t) + (has_normalized_inverse_data + a * q ^ 5 * pri_104) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * pri_104 ≤ q ^ 5 * pri_104 * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) h_loc_10630) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * pri_104 * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end compatibility_condition_2

open compatibility_condition_2 HomogeneousCoefficientSystem in
theorem base_condition_of_degree_bounds : compatibility_condition_2 := by
  intro A B h_arg_10383 g k _ _ θ r ι ι' _ _ ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hD h_loc_11455 σ h_le_7544 hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.local_factor_congruence (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have h_loc_8682 : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.BaseChangeCompatibility fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, h_loc_15469, h_arg_11062⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs house_zero_2 h_loc_19600 using fun d : Fin (g ^ 2 + 1) =>
    normal_level_iteration_bound hμ h_loc_15469 h_arg_11062 hσ h_loc_11455 F F' E y' b h_loc_8682 (d : ℕ)
  have h_loc_16429 : Homogeneous_1 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => homogeneous_polynomial_of_coeffs (w p.1 p.2) :=
    fun p => ⟨_, is_homogeneous_of_coeffs _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (bounded_variable_type r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_bounded_variables_le r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ dimension_degree_bound g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (le_dimension_degree_bound hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have exists_weighted_homogeneous_monic_relation : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (homogeneous_polynomial_of_coeffs (w p.1 p.2)).totalDegree ≤ dimension_degree_bound g :=
    fun p => (is_homogeneous_of_coeffs _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ dimension_degree_bound g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (le_dimension_degree_bound hr))
      omega)
  have finite_point_modification : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have h_mem_1067 : P.power_series_evaluation_condition fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => homogeneous_polynomial_of_coeffs (w p.1 p.2) := by
    rw [FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility h_loc_16429 hP]
    rintro ⟨d, i⟩
    rw [aeval_homogeneous_polynomial_of_coeffs]
    refine (house_zero_2 d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', h_arg_11818, hPQ'⟩ := fixed_coordinates_of_difference_condition hρ G h_le_7544 ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := aeval_homogeneous_component_eq_zero_1 hρ G h_le_7544 hP h_arg_11818 hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases h_arg_10383 (dimension_degree_bound g) k θ r ι _ ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently (effective_coset_condition_mono hD (self_le_dimension_degree_bound g)) F E _ h_loc_16429 hcard
    exists_weighted_homogeneous_monic_relation z P hP h_mem_1067 with ⟨H, hH, h_arg_4092⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := h_arg_4092 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := FieldValuedPoint.base_change_compatible_rep (P + c)
    rw [FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility h_loc_16429 hx] at hon
    refine difference_condition_of_coordinate_equalities hρ G h_le_7544 hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (specialize_second_block (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (house_zero_2 ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← aeval_homogeneous_polynomial_of_coeffs]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (specialize_second_block (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := bounded_algebraic_family (hσ i) (h_loc_11455 j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := bounded_variable_height_estimate hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := h_loc_19600 d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ dimension_degree_bound g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold dimension_degree_bound; positivity)
    have := kernel_bound_le_quartic (Nat.cast_nonneg _) (ω.coordinate_height_nonneg z) (Nat.cast_nonneg _) tangent_size_one_of_height_axioms hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end Corollaries_1.LogCotangent_1
