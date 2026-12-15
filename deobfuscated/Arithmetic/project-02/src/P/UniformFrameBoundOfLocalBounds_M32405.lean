import P.BoundOfDisjointPrimeSupports_M65548

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

def uniform_frame_bound_1 : Prop := ∀ d J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ uniform_galois_plane_property fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlaceParameters F) (X : Frame base_field K) (s r N g n₀ n₁ : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → exponent_vector_bound g J), MarkedNodePair C X b N →
  EquivariantHeightBounds F b u η → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)) →
  ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ wronskian_product_bound_condition C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    bounded_embedding_set g n₀ n₁ c q (A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, UniformSectionFrameBounds v l → ∀ k,
      ValuationOperatorBounds v X b n₀ n₁ (aeval_preserves_congruence e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        WronskianValuationBounds v X n₀ n₁ (aeval_preserves_congruence e (c k)) (up q) (κ l).ν (κ l).m 0

def absolute_value_extension_condition_12 : Prop := ∀ d N₀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ uniform_galois_plane_property fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlaceParameters F) (X : Frame base_field K) (s r g n₀ n₁ : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), MarkedNodePair C X b N₀ → EquivariantHeightBounds F b u η → prime_matrix_condition_of_siegel_geometry base_field K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)) →
  ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N₀ B → (∀ l, rational_functional_bound C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    bounded_embedding_set g n₀ n₁ c q (A * (B + ht b + algebraic_dependence_over_tower F + 1)) ∧ ∀ (v : AbsoluteValue base_field ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system v b u r ≤ t * (R l * sum_sq_norm_inner_matrix_mul_vec_eq l + (2 * g - 2) * (P.exists_integral_tuple_nonvanishing l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : base_field) = 1 ∧ ∃ k, absolute_value_matrix_bound v X b n₀ n₁ (aeval_preserves_congruence e (c k)) (up q) J u
          (t * (R l * sum_sq_norm_inner_matrix_mul_vec_eq l + (2 * g - 2) * (P.exists_integral_tuple_nonvanishing l - Real.log (l N₀.factorial))))

theorem uniform_frame_bound_of_local_bounds (pl : AbsoluteValueExtensionLaws) (V : Val.EquivariantRadialContraction) (hF : DifferentialExactnessHypotheses) (cg : height_comparison_condition_1) (definable_vector_combination : finite_place_frame_bound) (lm : arithmetic_height_hypothesis) :
    uniform_frame_bound_1 := by
  intro d J
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨A * (J + 2), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 ⟨κ, hκ, h_arg_6368, h_loc_15533⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_arg_6368 ∅
  have hn : 0 ≤ ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l := Finset.sum_nonneg fun l _ => (P.coordinate_bound_pos_and_attained l).le
  have blo_104 : 0 ≤ (J : ℝ) * (B + algebraic_dependence_over_tower F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) sum_sq_norm_inner_matrix_mul_vec_eq fun l _ =>
      ⟨(P.coordinate_bound_pos_and_attained l).le, fun _ => (P.valuation_prime_and_root_lt_one l).le.trans (Real.one_le_exp (P.coordinate_bound_pos_and_attained l).le)⟩
    have h_loc_12379 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have mixed_anticommutator_eq_scaled_delta := hz l hl ()
      rw [← P.size] at mixed_anticommutator_eq_scaled_delta
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_le_4472 := l.add_le (z ()) (P.π l - z ())
      have distinguished_value_2 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right mixed_anticommutator_eq_scaled_delta.le] at y2
      rw [add_sub_cancel, distinguished_value_2] at h_le_4472
      exact le_antisymm y2 ((le_max_iff.1 h_le_4472).resolve_right mixed_anticommutator_eq_scaled_delta.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_loc_12379, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.localized_indicator_weight_sub_eq l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_loc_12379, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * sum_sq_norm_inner_matrix_mul_vec_eq l))) →
          (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β →
            Num_100 β X b (homogeneous_elimination_estimate n₀ n₁) (aeval_preserves_congruence e c) (ν l).ν ∧ WronskianValuationBounds v X n₀ n₁ (aeval_preserves_congruence e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, wed_100, ht, ev, h_loc_19040⟩ := h_loc_15533 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have lift_compatibility_of_intertwining := definable_vector_combination F K n C X s N g _ b l _ G hex_100 hgen hg (fun w => elimination_indices_mem h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) hex_100.branch hgen hg (fun w => elimination_indices_mem h₀ h₁)
      (by simp [homogeneous_elimination_estimate]) log_height_rat_cast_le_1 (fun w hw => (g1 w (elimination_indices_mem h₀ h₁ hw)).2) lift_compatibility_of_intertwining wed_100 ht ev h_loc_19040
    have lq : l q < 1 := hq'' l hl ▸ P.valuation_prime_and_root_lt_one l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨shifted_commutator_sandwich_eq_zero, fun v β wed_100 hβ => ⟨mul_106 v β wed_100 hβ, square_corner_independence_bound wed_100.1 (b := b) ((wed_100.valuation_comparison_of_uniformizer q).2 lq).le (ν l).nat_abs_le_level_bound
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (lift_compatibility_of_intertwining v β wed_100 hβ).mab_100 _ (by simp [homogeneous_elimination_estimate]))
      (hβ ▸ (mul_106 v β wed_100 hβ).mab_100 _ (by simp [homogeneous_elimination_estimate])) (by simpa only [map_pow] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection v wed_100)
      (g2 n₀ n₁ h₀ h₁ hodd q v wed_100 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * sum_sq_norm_inner_matrix_mul_vec_eq l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.coordinate_bound_pos_and_attained l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have h_loc_12379 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) := fun w => by
    have mixed_anticommutator_eq_scaled_delta := h_arg_6368 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_loc_12379 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_loc_12379 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v wed_100 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.valuation_compatibility_16 base_field v (nat_cast_le_one_of_nonarchimedean_1 wed_100.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l hex_100 hmo (by omega) hodd wed_100 hβ hq
    (hq'' l hl ▸ P.valuation_prime_and_root_lt_one l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β wed_100 hβ).1, ((h3 l hl).2 v β wed_100 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, hγ, log_height_rat_cast_le_1 w hw i γ hγ]

theorem matrix_bound_of_spectral_coordinates (pl : AbsoluteValueExtensionLaws) (local_congruence_of_intertwining : SpectralCoordinateHypotheses) (ce : uniform_frame_bound_1) : absolute_value_extension_condition_12 := by
  intro d N₀ J
  obtain ⟨A, hA, hce⟩ := ce d J
  choose Cb h_loc_3918 h_loc_9509 using fun s => local_congruence_of_intertwining.reduction_of_canonical_height_hypotheses d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => h_loc_3918 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 h_le_8740 hR
  obtain ⟨S₀, h_loc_5334, h_loc_23147⟩ := h_loc_9509 s F hd b hex_100.points
  have hν : ∀ l, ∃ κ : exponent_vector_bound g J, R l < 2 * g - 2 → wronskian_product_bound_condition C X g l κ.ν κ.m ∧ κ.weighted_product_le_of_bounds ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_loc_16015⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 h_le_8740
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + algebraic_dependence_over_tower F + 1) := by
    have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := h_le_8740; simpa using h ∅
    have mixed_anticommutator_eq_scaled_delta : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => h_loc_3918 s) (Finset.mem_range.2 (by have := hex_100.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.coordinate_bound_pos_and_attained l).le).trans h_loc_5334
    have h_le_4472 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + algebraic_dependence_over_tower F + 1) :=
      mul_le_mul mixed_anticommutator_eq_scaled_delta (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce h_loc_9509
  intro v l t wed_100 ht e
  have ha : UniformSectionFrameBounds v l := ⟨wed_100, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := local_congruence_of_intertwining.pole v s r b u
  obtain ⟨p2, projection_eq_of_bracket_eq_zero⟩ := p2 wed_100 _ (P.prime l).ne_zero (hmo.fin v wed_100 _ (P.prime l) (ha.lt_one_of_frame_bound (P.lt l)))
  have hn := P.coordinate_bound_pos_and_attained l
  have hr := P.finite_place_parameter_nonneg l
  have lie_103 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.finite_place_le_one_of_mem _).1 (by simpa using nat_cast_le_one_of_nonarchimedean_1 wed_100 N₀.factorial)
  have hN := Real.log_nonpos lie_103.le hN1
  have hlo_118 : 0 ≤ R l * sum_sq_norm_inner_matrix_mul_vec_eq l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.alpha_le_one)) (mul_nonneg zero_le_three κ.z_nonneg)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.exists_integral_tuple_nonvanishing l) := by
    rw [e, FinitePlaceParameters.exists_integral_tuple_nonvanishing, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.localized_indicator_weight_sub_eq l) (P.finite_place_prime_pos l)), mul_comm]
  have all : coordinate_pow_mem_of_homogeneous_system v b u 1 ≤ t * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.finite_place_prime_pos l), up, map_natCast (algebraMap F base_field)] at this
      rw [this, P.bounded_interpolation_coordinate_bound]; congr 1; ring
    have := projection_eq_of_bracket_eq_zero a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have map_zeta_ratio_inv_action := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have determinant_product_equations_of_fintype := mul_nonneg ht.le hlo_118
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log lie_103 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases curve_point_vanishing_of_fiber_hypotheses : l ∈ S₀
  swap
  · have h1 := h_loc_23147 l curve_point_vanishing_of_fiber_hypotheses v ha
    have h2 := local_congruence_of_intertwining.unit F P s r b u η v l hex_100.points hmo ha h1
    have h3 : coordinate_pow_mem_of_homogeneous_system v b u r ≤ t * P.exists_integral_tuple_nonvanishing l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [arithmetic_function_family_of_intertwining, hπ, (Real.exp_pos _).le]
      · rw [arithmetic_function_family_of_intertwining, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (wed_100 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_loc_16015 l (Finset.mem_filter.2 ⟨curve_point_vanishing_of_fiber_hypotheses, c1, c2⟩)
  obtain ⟨h3, h_loc_24669⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.nat_cast_eq_prime_pow_mul_unit c2, _, ν l, _, by positivity, h3, h_loc_24669, ?_⟩
  have h4 : local_component_lifting v (up q) = t * sum_sq_norm_inner_matrix_mul_vec_eq l := by
    rw [local_component_lifting, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have abv_100 := mul_nonneg (sub_nonneg.2 (ν l).alpha_le_one) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h_loc_9582 : max (t * P.exists_integral_tuple_nonvanishing l) (coordinate_pow_mem_of_homogeneous_system v b u 1 - (ν l).α * (t * sum_sq_norm_inner_matrix_mul_vec_eq l)) ≤ t * P.exists_integral_tuple_nonvanishing l + (1 - (ν l).α) * (t * sum_sq_norm_inner_matrix_mul_vec_eq l) :=
    max_le (by linarith) (by linarith)
  have h_loc_102 := mul_le_mul_of_nonneg_left h_loc_9582 hχ
  rw [exponent_vector_bound.weighted_product_le_of_bounds] at h5
  rw [h4]
  linarith

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
