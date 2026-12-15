module
public import P.OrderAndFixedFieldOfPrimeDegree_M39867
public import P.GramFormNeg_M56751
public import P.RightEqOneOfMulEqOne_M49733
public import P.ValuationChooseLe_M99153

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace Lift
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

theorem nat_cast_le_one_of_nonarchimedean_2 {K : Type} [Field K] (w : Valuation K ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem valuation_bound_of_primitive_root {E F : Type} [Field E] [Field F] [Algebra E F] {v : Valuation F ℝ≥0} {y : F}
    {P : E[X]} (hP : P.Monic) (exists_weighted_homogeneous_monic_relation : P.natDegree = finrank E F) (hpos : 0 < finrank E F) (hy : E⟮y⟯ = ⊤)
    (scaled_root_bound : aeval y P = 0) (co_mul_vec_eq_map_of_real_mul_vec : ∀ i, v (algebraMap E F (P.coeff i)) ≤ 1)
    (has_deriv_at_radial_eval : v (aeval y (derivative P)) = 1) : OpenFlagRestriction E v y := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral E y := .of_finite E y
  have stable_subspace_of_commuting_span : P = minpoly E y := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd E y scaled_root_bound) ?_
    rw [exists_weighted_homogeneous_monic_relation, ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  subst stable_subspace_of_commuting_span
  exact ⟨hint, hy, co_mul_vec_eq_map_of_real_mul_vec, has_deriv_at_radial_eval⟩

theorem valuation_extension_of_local_scaling {E F : Type} [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] [Algebra E F]
    [IsScalarTower base_field E F] {s : AbsoluteValueExtensionPoint} {u : Valuation E ℝ≥0} (hu : LocallyScaledValuation s u) {w : Valuation F ℝ≥0}
    (hw : w.comap (algebraMap E F) = u) (c : base_field) : w (algebraMap base_field F c) = s.v c := by
  rw [IsScalarTower.algebraMap_apply base_field E F, ← hu.const, ← hw, Valuation.comap_apply]

theorem valuation_algebra_map_of_comap {E F : Type} [Field E] [Field F] [Algebra E F] {u : Valuation E ℝ≥0}
    {w : Valuation F ℝ≥0} (hw : w.comap (algebraMap E F) = u) (e : E) : w (algebraMap E F e) = u e := by
  rw [← hw, Valuation.comap_apply]

theorem gram_form_neg {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    gram_form_eq_quadratic_of_sum L (-φ) x = -gram_form_eq_quadratic_of_sum L φ x := by
  simp [gram_form_eq_quadratic_of_sum, neg_smul]

theorem base_change_of_compatible_maps (hM : gram_sum_zero_base_change) {E F : Type} [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] [Algebra E F]
    [IsScalarTower base_field E F] {g : ℕ} {φ ψ : E} {x T : Fin g → E} (h : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ T) :
    gram_form_eq_quadratic_of_sum base_field (algebraMap E F φ) (algebraMap E F ∘ x) = gram_form_eq_quadratic_of_sum base_field (algebraMap E F ψ) (algebraMap E F ∘ T) := by
  have hc : (algebraMap E F).comp (algebraMap base_field E) = (algebraMap base_field F).comp (RingHom.id base_field) :=
    RingHom.ext fun c => (IsScalarTower.algebraMap_apply base_field E F c).symm
  have h0 : ∑ j, gram_form_eq_quadratic_of_sum base_field (![φ, -ψ] j) (![x, T] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [gram_form_neg, h, add_neg_cancel]
  have h1 := (hM base_field E base_field F (RingHom.id base_field) (algebraMap E F) g 2 ![φ, -ψ] ![x, T] hc).1 h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  rw [gram_form_neg, add_neg_eq_zero] at h1
  exact h1

theorem finite_extension_valuation_comparison (hM : gram_sum_zero_base_change) (hV : is_valuation_extension) (hP : bounded_rational_representation_1) (hF : lifted_basis_of_integral_valuation_presentation) {E F : Type}
    [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] [Algebra E F] [IsScalarTower base_field E F]
    [FiniteDimensional E F] {s : AbsoluteValueExtensionPoint} {v' : Valuation E ℝ≥0} {g : ℕ} {T x : Fin g → E} {φ ψ : E} {y : F}
    (hv' : LocallyScaledValuation s v') (hT : IntegralDifferentialBasis v' T) (hω : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ T)
    (hy : ∀ v : Valuation F ℝ≥0, v.comap (algebraMap E F) = v' → OpenFlagRestriction E v y) :
    ∃ v : Valuation F ℝ≥0, top_form_bound s v (gram_form_eq_quadratic_of_sum base_field (algebraMap E F φ) (algebraMap E F ∘ x)) (v' ψ) := by
  obtain ⟨v, wed_100⟩ := hV E F v'
  have hc : v.comap (algebraMap E F) = v' := Valuation.ext wed_100
  have he := hy v hc
  have mat_106 := (hP E F s v y (hc ▸ hv') he).1
  have hfr := hF.1 E F s v y g T (hc ▸ hv') he (hc ▸ hT)
  exact ⟨v, mat_106, algebraMap E F ∘ T, algebraMap E F ψ, hfr, base_change_of_compatible_maps hM hω, wed_100 ψ⟩

theorem exists_normalizing_scalar_power {E : Type} [Field E] [Algebra base_field E] {s : AbsoluteValueExtensionPoint} {v : Valuation E ℝ≥0}
    (wed_100 : LocallyScaledValuation s v) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ k : base_field, k ≠ 0 ∧ v (f * (algebraMap base_field E k ^ n)⁻¹) = 1 := by
  obtain ⟨K, π, hS, -, hπ, -, com_102⟩ := wed_100.level {f}
  obtain ⟨m, hm⟩ := com_102 f (hS (Finset.mem_coe.2 (Finset.mem_singleton_self f))) hf
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ m) hn
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m hπ (by rw [← hk]; exact zero_pow hn.ne')
  refine ⟨k, matrix_comparison_of_local_data, ?_⟩
  rw [map_mul, map_inv₀, map_pow, wed_100.const, ← map_pow, hk, map_zpow₀, hm,
    mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ))]

theorem primitive_eigenvector_mul_scalar {E F : Type} [Field E] [Field F] [Algebra E F] {σ : F ≃ₐ[E] F} {z c : F} {a : E}
    (ha : a ≠ 0) (hσ : σ z = c * z) (hz : E⟮z⟯ = ⊤) :
    σ (z * algebraMap E F a) = c * (z * algebraMap E F a) ∧ E⟮z * algebraMap E F a⟯ = ⊤ := by
  refine ⟨by rw [map_mul, AlgEquiv.commutes, hσ, mul_assoc], ?_⟩
  rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
  have h1 : z * algebraMap E F a * algebraMap E F a⁻¹ = z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  have h2 := mul_mem (mem_adjoin_simple_self E (z * algebraMap E F a))
    (IntermediateField.algebraMap_mem E⟮z * algebraMap E F a⟯ a⁻¹)
  rwa [h1] at h2

theorem exists_valuation_power_between (hC : weighted_extension_compatibility) (s : AbsoluteValueExtensionPoint) {r : ℝ≥0} (hr : r < 1) (g : ℕ) :
    ∃ c : base_field, c ≠ 0 ∧ s.v c < 1 ∧ r < s.v c ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 0 zero_lt_one
    exact ⟨c, (Valuation.ne_zero_iff _).1 h0.ne', h1, by simpa using hr⟩
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 (r ^ ((g : ℝ)⁻¹)) (NNReal.rpow_lt_one hr (by positivity))
    refine ⟨c, (Valuation.ne_zero_iff _).1 (lt_of_le_of_lt zero_le h0).ne', h1, ?_⟩
    calc r = (r ^ ((g : ℝ)⁻¹)) ^ g := (NNReal.rpow_inv_natCast_pow r hg.ne').symm
      _ < s.v c ^ g := pow_lt_pow_left₀ h0 zero_le hg.ne'

theorem admissible_of_restricted_valuation (hK : valuation_extension_condition_23) (hW : valuation_extension_with_displacement_bound) (hN : valuation_extension_with_power_approximation) (hE : restricted_valuation_condition_2) :
    lift_of_valuation_and_nonresonance := by
  unfold lift_of_valuation_and_nonresonance Lift forall_field_towers
  intro hB hM hV hC hP hF hX hS hD h_loc_22416 h_loc_8291 E F _ _ _ _ _ _ s l g φ x σ t hl exists_weighted_homogeneous_monic_relation hσ ht
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (exists_weighted_homogeneous_monic_relation ▸ hl.pos)
  obtain ⟨v, t₀, hn, h_loc_16547⟩ : ∃ (v : Valuation E ℝ≥0) (t₀ : ℝ≥0), top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t₀ ∧ t < t₀ := by
    simp only [weighted_local_height, lt_iSup_iff] at ht
    obtain ⟨v, t₀, hn, h⟩ := ht
    exact ⟨v, t₀, hn, ENNReal.coe_lt_coe.1 h⟩
  obtain ⟨T, ψ, hT, hω, hψ⟩ := ((hX E s v g).2 _ _ hn).1
  have wed_100 := hT.place
  have ht₀ : 0 < t₀ := lt_of_le_of_lt zero_le h_loc_16547
  obtain ⟨ζ, z₀, hζ, hz₀, h_arg_3840, ⟨f₀, hf₀⟩, h_arg_12296⟩ := hK E F l σ hl exists_weighted_homogeneous_monic_relation hσ
  have h_ne_zero_318 : f₀ ≠ 0 := by
    rintro rfl
    exact hz₀ ((pow_eq_zero_iff hl.ne_zero).1 (by rw [← hf₀, map_zero]))
  obtain ⟨k, matrix_comparison_of_local_data, hf1⟩ := exists_normalizing_scalar_power wed_100 h_ne_zero_318 hl.pos
  obtain ⟨h_loc_10208, hgen⟩ := primitive_eigenvector_mul_scalar (σ := σ) (inv_ne_zero ((map_ne_zero (algebraMap base_field E)).2 matrix_comparison_of_local_data)) h_arg_3840 h_arg_12296
  set z := z₀ * algebraMap E F (algebraMap base_field E k)⁻¹ with h_arg_1171
  set f := f₀ * (algebraMap base_field E k ^ l)⁻¹ with h_arg_5757
  have hzf : z ^ l = algebraMap E F f := by
    rw [h_arg_1171, h_arg_5757, mul_pow, ← hf₀, ← map_pow, ← map_mul, inv_pow]
  by_cases mul_map_div_of_fixed : l = s.p
  swap
  ·
    have level_ne_one : s.v l = 1 := ((hC s).2.2.2 l ζ hl hζ).2 mul_map_div_of_fixed
    have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v → OpenFlagRestriction E w z := by
      intro w hw
      have hwz : w z = 1 := by
        have h : w z ^ l = 1 := by rw [← map_pow, hzf, valuation_algebra_map_of_comap hw, hf1]
        exact (pow_eq_one_iff_of_nonneg zero_le hl.ne_zero).1 h
      have hwl : w (l : F) = 1 := by
        rw [← map_natCast (algebraMap base_field F), valuation_extension_of_local_scaling wed_100 hw, level_ne_one]
      refine valuation_bound_of_primitive_root (monic_X_pow_sub_C f hl.ne_zero) (by rw [natDegree_X_pow_sub_C, exists_weighted_homogeneous_monic_relation])
        (exists_weighted_homogeneous_monic_relation ▸ hl.pos) hgen (by simp [hzf]) (fun i => ?_) ?_
      · rw [valuation_algebra_map_of_comap hw, coeff_sub, coeff_X_pow, coeff_C]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hf1]
      · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow,
          aeval_X, map_natCast, hwl, hwz, one_pow, mul_one]
    obtain ⟨w, hw⟩ := finite_extension_valuation_comparison hM hV hP hF wed_100 hT.frame hω het
    refine ⟨w, v ψ, 1, hw, ?_, ?_, Or.inl rfl⟩
    · rw [one_pow, mul_one, hψ]; exact h_loc_16547.le
    · rw [one_pow]; exact nat_cast_le_one_of_nonarchimedean_2 s.v l
  ·
    subst mul_map_div_of_fixed
    set e := s.v (ζ - 1)
    have hep : e ^ (s.p - 1) = s.v s.p := ((hC s).2.2.2 s.p ζ hl hζ).1
    have h_lt_901 : s.v s.p < 1 := s.lt
    have he0 : 0 < e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hl.one_lt)))
    have h_lt_475 : 0 < e ^ (s.p - 1) := pow_pos he0 _
    have he1 : e < 1 := by
      by_contra h
      exact absurd h_lt_901 (not_lt.2 (hep ▸ one_le_pow₀ (not_lt.1 h)))
    have hpp : e ^ s.p = e ^ (s.p - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le]
    obtain ⟨c, hc0, hc1, hcg⟩ := exists_valuation_power_between hC s ((div_lt_one ht₀).2 h_loc_16547) g
    have hcpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    set R := min (e ^ s.p / s.v c) (e ^ (s.p - 1))
    have hR : e ^ s.p < R := lt_min ((lt_div_iff₀ hcpos).2 (mul_lt_of_lt_one_right (pow_pos he0 _) hc1))
      (by rw [hpp]; exact mul_lt_of_lt_one_right h_lt_475 he1)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (hep ▸ h_lt_901)
    have h_le_7125 : R * s.v c ≤ e ^ s.p := (le_div_iff₀ hcpos).1 (min_le_left _ _)
    obtain ⟨h, h_le_3732, h_mem_2233⟩ := hD E s v g T f ζ R wed_100 hT.valuation_growth_of_transcendental hf1 hζ hR
    have log_height_linear_family : h ≠ 0 := by rintro rfl; simp at h_le_3732
    obtain ⟨h_arg_11328, h_arg_2541⟩ := primitive_eigenvector_mul_scalar (σ := σ) (inv_ne_zero log_height_linear_family) h_loc_10208 hgen
    have hz₂ : (z * algebraMap E F h⁻¹) ^ s.p = algebraMap E F (f / h ^ s.p) := by
      rw [mul_pow, hzf, ← map_pow, ← map_mul, inv_pow, div_eq_mul_inv]
    have h_loc_19594 : v (f / h ^ s.p) = 1 := by rw [map_div₀, map_pow, hf1, h_le_3732, one_pow, div_one]
    rcases h_mem_2233 with h_loc_8553 | ⟨c', u, h1, h2, hu, hfu, hnp⟩
    ·
      have h_ne_zero_999 : ψ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hψ
        exact (not_lt_zero' (hψ ▸ h_loc_16547))
      obtain ⟨v', T', k', hv', hT', h_loc_10146, hψ', hk', h_loc_19040⟩ :=
        hN hB hC hS E s v g T ψ (f / h ^ s.p) c R hT h_ne_zero_999 h_loc_8553 hR1 hc0 hc1
      obtain ⟨-, h_arg_10832⟩ := primitive_eigenvector_mul_scalar (σ := σ)
        (inv_ne_zero ((map_ne_zero (algebraMap base_field E)).2 hk')) h_arg_11328 h_arg_2541
      have h_loc_12964 : (z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap base_field E k')⁻¹) ^ s.p =
          algebraMap E F (f / h ^ s.p / algebraMap base_field E k' ^ s.p) := by
        rw [mul_pow, hz₂, ← map_pow, ← map_mul, inv_pow, ← div_eq_mul_inv]
      have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v' →
          OpenFlagRestriction E w ((z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap base_field E k')⁻¹ - 1) /
            algebraMap base_field F (ζ - 1)) := by
        intro w hw
        refine hE hC E F s w ζ _ _ exists_weighted_homogeneous_monic_relation (valuation_extension_of_local_scaling hv' hw) hζ h_arg_10832 h_loc_12964 ?_
        rw [← map_one (algebraMap E F), ← map_sub, valuation_algebra_map_of_comap hw]
        exact h_loc_19040.trans h_le_7125
      obtain ⟨w, hw⟩ := finite_extension_valuation_comparison hM hV hP hF hv' hT' (hω.trans h_loc_10146) het
      refine ⟨w, _, 1, hw, ?_, ?_, Or.inl rfl⟩
      · rw [one_pow, mul_one, map_mul, map_pow, hv'.const, hψ', hψ]
        have := (div_lt_iff₀ ht₀).1 hcg
        rw [mul_comm]; exact this.le
      · rw [one_pow]; exact h_lt_901.le
    ·
      obtain ⟨w, hw, h_loc_17423⟩ := hW hB hM hC hV hX h_loc_22416 h_loc_8291 E F s g v T x φ ψ (f / h ^ s.p) u σ _ ζ c' exists_weighted_homogeneous_monic_relation hT hω hζ
        h1 h2 hu hnp h_loc_19594 hfu hz₂ h_arg_11328
      have h_ne_zero_1184 : 0 < s.v c' := lt_of_le_of_lt zero_le h1
      refine ⟨w, _, e / s.v c', hw, ?_, ?_, Or.inr ⟨(div_lt_one h_ne_zero_1184).2 h1, fun y => ?_⟩⟩
      · rw [hψ]; exact mul_le_mul_of_nonneg_right h_loc_16547.le zero_le
      · rw [← hep]
        exact pow_le_pow_left₀ zero_le ((le_div_iff₀ h_ne_zero_1184).2 (mul_le_of_le_one_right zero_le h2)) _
      · rw [div_mul_eq_mul_div, le_div_iff₀ h_ne_zero_1184]
        exact h_loc_17423 y

end Lift

public theorem to_affine_spec : lift_of_valuation_and_nonresonance :=
  Lift.admissible_of_restricted_valuation Lift.valuation_extension_5 Lift.finite_valuation_matrix_condition Lift.valuation_matrix_bound_3 Lift.restricted_valuation_property

end w_arith.AbelianHeights_1.Dual
