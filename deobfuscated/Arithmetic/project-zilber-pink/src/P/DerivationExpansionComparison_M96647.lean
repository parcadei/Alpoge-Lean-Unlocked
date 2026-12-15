module
public import P.ExistsAlgClosedValuationExtension_M54298

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

private theorem exists_nonneg_rational_between {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, h_loc_14388⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, h_loc_14388, q, rfl⟩

private theorem derivation_expansion_comparison {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α residue_mass theta_sign_exponent γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : residue_mass < α + ρ) (hb : theta_sign_exponent < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((residue_mass + theta_sign_exponent) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_102 : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ h_le_3902.le
  have h_loc_17569 := mul_le_mul_of_nonneg_left hρ h_le_3902.le
  have hτ : (residue_mass + theta_sign_exponent) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) h_le_3902
  have key : (residue_mass + theta_sign_exponent) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((residue_mass + theta_sign_exponent) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem full_smul_of_valuation_multiple {X : determinant_product_equations} {D : prime_residue_space} (hA : prime_residue_condition_12 D) (hD : determinant_residue_condition X D) (hL : determinant_product_condition_2 X) : radical_bound_condition := by
  by_contra eva_108
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := exists_half_plane_bounded_factor eva_108
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have h_lt_1276 : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h_lt_1276.ne'))
  set ρ : ℝ := 1 / r₀
  have h_lt_505 : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ h_lt_1276 (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.finite_valuation_depth_eq (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (PadicComplexValuation.fin a).depth R₀
  obtain ⟨residue_mass, h_loc_878, h_arg_8711, skew_adjoint_of_hermitian_contraction, hqa⟩ := exists_nonneg_rational_between hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨theta_sign_exponent, h_loc_21296, h_arg_2994, rational_matrix_bound_of_similitude, hqb⟩ := exists_nonneg_rational_between (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have h_le_6667 : residue_mass ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have h_le_7186 : theta_sign_exponent ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have h_lt_172 : 1 / 2 < theta_sign_exponent := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact h_loc_21296
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, residue_matrix_finset_property, hn, hT, hΛ, hθ, hph, hg, h_loc_14981, h_arg_5964, h_loc_22332, h_arg_8596, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) residue_mass theta_sign_exponent hr1 h_le_6667 h_lt_172.le h_le_7186
  subst hr hka residue_matrix_finset_property
  have hk : k.WeightParameterBounds := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt h_loc_878)),
      h_le_6667.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨h_lt_172, h_le_7186.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, h_loc_14981, h_loc_22332, h_arg_8596⟩
  let R := truncate_ultrascale R₀ k.n
  have h : CoprimeTripleSequence R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (PadicComplexValuation.fin a).depth R < k.residue_mass := h_loc_878
  obtain ⟨F, dimension_eq, dimension_eq_1⟩ := h.ramification_depth_sum_lower_bound hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.residue_mass ∧ k.residue_mass < 2 ∧ ∃ q : ℚ, (k.residue_mass : ℝ) = q := ⟨hk.residue_mass.1, h_le_6667.trans_lt two, skew_adjoint_of_hermitian_contraction, hqa⟩
    have hB : 0 < k.theta_sign_exponent ∧ k.theta_sign_exponent < 2 ∧ ∃ q : ℚ, (k.theta_sign_exponent : ℝ) = q :=
      ⟨lt_trans (by norm_num) h_lt_172, h_le_7186.trans_lt two, rational_matrix_bound_of_similitude, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (PadicComplexValuation.fin (F.u f)).depth R * k.g (F.e f) :=
    derivation_expansion_comparison (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ dimension_eq (by rw [mul_one_div]; exact dimension_eq_1) hρ
      (lt_min_iff.1 h_arg_8711).1 (lt_min_iff.1 h_arg_2994).1 hΛ h_arg_5964
  obtain ⟨C₁, h_le_1863, hC₁⟩ := lattice_valuation_relation_of_depth_bound h hk ha F hn W hγ
  obtain ⟨C₂, h_le_5613, hC₂⟩ := evaluation_relation_of_linear_bound h hk ha F hn W h_le_1863
  set η := k.normalized_coordinate_ratio / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : SmallRangeSequence R k.τ 0 := by
    convert small_range_of_coordinate_lift R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (exists_affine_small_boxes h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.cartan_matrix_a_pos_def
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.prime_scale_filter, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.eventually_prime_not_dvd _ (h.finite_valuation_depth_eq fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [algebraic_relation_of_cofinite_specializations, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, h_loc_15676, h_loc_18716, hb, hc⟩ := (hs.and <| ((W.exi_138.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (parabolic_lie_automorphism_exp_of_nilpotent_ad hbc fun i => (hpos i).2.1).and
    (parabolic_lie_automorphism_exp_of_nilpotent_ad (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans h_loc_15676)
  have h_lt_359 : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) h_loc_18716
  have h_irred_35 : k.WittCoordinateRelations D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans h_loc_15676)).trans h_lt_359)
      ((le_max_left _ _).trans h_loc_15676) h_loc_18716
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have h_le_1890 : ∀ q ∈ k.encard_bounded_polynomial_pairs_le F, Con_101.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [residue_distance_zero_on_pairs h hk F h_irred_35 p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr h_le_1890 (hC₁ s _ hr h_le_1890)
  have has_independent_restrictions := normalized_ratio_le_residue_distance h h_irred_35 p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have h_loc_5939 : 2 * (1 + C₂) * η = k.normalized_coordinate_ratio := mul_div_cancel₀ _ (by positivity)
  have h_lt_433 : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left has_independent_restrictions hℓ.le, congrArg (· * ℓ) h_loc_5939, mul_nonneg h_le_5613 h_lt_433.le]

end Ari_102.Pri_101
