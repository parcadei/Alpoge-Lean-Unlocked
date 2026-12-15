import P.PrimeRadiusPos_M94277
import P.ArithmeticAction_M96474

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PrimeContinuity
open Matrix IsUltrametricDist finite_scale_index.E.comm_ring_condition finite_scale_index.L

theorem inv_mem_and_lie_automorphism {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem level_presentation_criterion {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := inv_mem_and_lie_automorphism Λ
  obtain ⟨Q, q⟩ := inv_mem_and_lie_automorphism Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, exi_122, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem norm_add_le_of_ultrametric_1 {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem exi_200 {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact norm_add_le_of_ultrametric_1 (norm_add_le_of_ultrametric_1 p q) ((norm_mul_le _ _).trans ((mul_le_mul (norm_add_le_of_ultrametric_1 (p.trans l) p') (norm_add_le_of_ultrametric_1 (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : IntegralLieBracket n} {T : transform_compatible n ℚ_[l]}
theorem exists_homogeneous_of_bounded_polynomial (N : polynomial_base n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] complex_coordinate_condition n ℚ_[l]),
    d < Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ prime_radius l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : polynomial_base n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (aeval_map_subring (l := l) C (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem exp_ad_of_small_fixed_vector (hT : SurjectiveParabolicLieEndomorphism L T) {y : complex_coordinate_condition n ℚ_[l]} (h : ‖y‖ ≤ prime_radius l ^ 2) (f : T *ᵥ y = y) : local_bracket_compatibility L (padic_matrix_transform (ad L _ y)) ∧
    (padic_matrix_transform (ad L _ y))⁻¹ = padic_matrix_transform (-ad L _ y) ∧ padic_matrix_transform (ad L _ y) * padic_matrix_transform (-ad L _ y) = 1 ∧ Commute (padic_matrix_transform (ad L _ y)) T :=
  have k := (norm_ad_le L y).trans h
  have a := padic_transform_inv L k fun x => (ad_mul_vec_eq_commutator y x).symm
  ⟨a.1, a.2, padic_transform_mul_neg k, padic_transform_commute k ((hT y).trans (by rw [f])).symm⟩

theorem countable_ad_cube_eq_neg_ad : valuation_ideal_condition_2 := by
  classical
  intro n L l _ 𝔥 T ⟨J, blo_104⟩ hT _ hh ha
  obtain ⟨d, β, hd, evr_100, blm_100⟩ := exists_homogeneous_of_bounded_polynomial _ (preserves_generator_span L hT hh) ha
  obtain ⟨K, K1, A⟩ := level_presentation_criterion (matrix_to_derivation_polynomial L ℚ_[l] ∘ₗ β.coprod (exists_spanning_field_generators L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      matrix_to_derivation_polynomial L _ ∘ₗ mul_vec_linear_map (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := exists_ad_eq_of_derivation blo_104 (δ := D) (finitary_prime_condition.Adj_101.polynomial_expression_bound_map_of_monomials _ (by simp [ad_zero_2]) (fun x y p q => by
      rw [mulVec_add, ad_add_3, ad_add_3, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := ad_injective_1 blo_104 (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := blm_100 y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (evr_100 t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := prime_radius_pos (l := l)
  have p1 := (prime_radius_lt_one (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = prime_radius l ^ 2 * prime_radius l := ⟨prime_radius l ^ 2 * prime_radius l / K / K, by positivity, by field_simp⟩
  have p2 : prime_radius l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ prime_radius l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have evaluate_at {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ prime_radius l ^ 2 := (evr_100 t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have matrix_estimate_of_smooth_continuity {t t' τ} (h_le_5033 : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖padic_matrix_transform (-ad L _ (β t')) * padic_matrix_transform (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (norm_ad_le L _).trans ((evr_100 (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := padic_remainder_bound (mul_le_of_le_one_right (by positivity) h_le_5033) ((norm_ad_le L _).trans ((evr_100 t').2.trans (by gcongr)))
      ((norm_ad_le L _).trans ((evr_100 t).2.trans (by gcongr)))
    rw [← ad_sub_1, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : SurjectiveParabolicLieEndomorphism L g) (g2 : Commute g T) (lift_compatibility_of_intertwining : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ SurjectiveParabolicLieEndomorphism L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ prime_radius l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = padic_matrix_transform (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using lift_compatibility_of_intertwining, norm_one_le_one, by simp, by simp [ad_zero_2, padic_transform_zero]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < prime_radius l ^ m * δ₀ := by positivity
      have h_le_8259 : K * (prime_radius l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize prime_radius l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, tez_100, twm_100⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, analytic_tensor_entry : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left unit_equation_ratio_height_le (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ prime_radius l ^ 2 * (prime_radius l * δ) := le_of_eq (by linear_combination δ * d1)
      have power_growth_estimate_of_le_pow := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have polynomial_bound_by_sixth_power : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have eight_mul_sq_le_add_three_cube : prime_radius l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := norm_add_le_of_ultrametric_1 t1 (s1.trans h_le_8259)
      have invariant_period_coefficient := analytic_tensor_entry.trans (h_le_8259.trans d2)
      have h_le_6298 := (norm_ad_le L w).trans analytic_tensor_entry
      obtain ⟨x1, -, -, deformed_anticommutator⟩ := exp_ad_of_small_fixed_vector hT.2 (evaluate_at (t1.trans (d2.trans p2))) (evr_100 t).1
      obtain ⟨mixed_anticommutator_eq_scaled_delta, -, h_le_4472, y2⟩ := exp_ad_of_small_fixed_vector hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ evaluate_at (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (evr_100 _).1])
      obtain ⟨u1, -, triple_sub_one_mul_eq_zero, mem_subfield_of_algebraic_sequence⟩ := exp_ad_of_small_fixed_vector hT.2 (y := -w) (norm_neg w ▸ invariant_period_coefficient) (by rw [mulVec_neg]; exact congrArg _ twm_100)
      rw [ad_neg_2] at mixed_anticommutator_eq_scaled_delta y2 h_le_4472 u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
      rw [neg_neg] at h_le_4472 triple_sub_one_mul_eq_zero
      obtain ⟨c1, c2⟩ := matrix_estimate_of_smooth_continuity (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, padic_matrix_transform (-ad L _ (β (t + s))) * padic_matrix_transform (ad L _ (β t)) * z * padic_matrix_transform (-ad L _ w), padic_matrix_transform (ad L _ w) * h, t2,
        ((SurjectiveParabolicLieEndomorphism.mul mixed_anticommutator_eq_scaled_delta.1.2 x1.1.2).mul map_zeta_ratio_inv_action).mul u1.1.2, ((y2.mul_left deformed_anticommutator).mul_left determinant_product_equations_of_fintype).mul_left mem_subfield_of_algebraic_sequence, ?_,
        (padic_value_prime_zpow (padic_transform_norm_le_one (h_le_6298.trans (h_le_8259.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ prime_radius l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ polynomial_bound_by_sixth_power.trans power_growth_estimate_of_le_pow))
        · have := exi_200 eight_mul_sq_le_add_three_cube (polynomial_bound_by_sixth_power.trans power_growth_estimate_of_le_pow) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans power_growth_estimate_of_le_pow)) k (c1.trans s1)
            ((norm_ad_le L _).trans (norm_add_le_of_ultrametric_1 ((evr_100 s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) analytic_tensor_entry))
          rw [← ad_add_3, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using exi_200 eight_mul_sq_le_add_three_cube (polynomial_bound_by_sixth_power.trans power_growth_estimate_of_le_pow) this ((matrix_transform_remainder_le (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ h_le_6298.trans (h_le_8259.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) h_le_6298).trans (polynomial_bound_by_sixth_power.trans n1))) h_le_6298 (norm_neg (ad L _ w) ▸ h_le_6298)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, ad_sub_1, sub_mul z, map_zeta_ratio_inv_action]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((norm_ad_le L _).trans ((padic_norm_mul_vec_le_1 _ _).trans (by simpa [Pi.norm_single] using unit_equation_ratio_height_le)))
            (unit_equation_ratio_height_le.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(determinant_product_equations_of_fintype.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine padic_transform_preserves_subspace (h_le_6298.trans (h_le_8259.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [ad_mul_vec_eq_neg_swap]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 tez_100 v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 h_le_4472, one_mul, mul_assoc _ _ (padic_matrix_transform (ad L _ w)), triple_sub_one_mul_eq_zero, mul_one, e]
  obtain ⟨s₀, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : transform_compatible n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | local_bracket_compatibility L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((padic_inv_norm_le_of_dvd zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * padic_matrix_transform (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, triple_sub_one_mul_eq_zero⟩ := Set.mem_iUnion₂.1 (mul_vec_eq_zero_of_det_ne_zero ⟨g1, g2⟩)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have h_loc_20248 := (padic_inv_norm_le_of_dvd zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, unit_equation_ratio_height_le, h1, h2, e⟩ := I (u⁻¹ * g) ((SurjectiveParabolicLieEndomorphism.exi_104 u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) mem_subfield_of_algebraic_sequence) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (padic_value_prime_zpow h_loc_20248 _).trans (mem_ball_iff_norm.1 triple_sub_one_mul_eq_zero).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace unit_equation_ratio_height_le := unit_equation_ratio_height_le.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ prime_radius l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, prime_zpow_neg_eq_radius_pow (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => padic_norm_nat_cast_le_one _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ prime_radius l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, deformed_anticommutator, -, -⟩ := exp_ad_of_small_fixed_vector hT.2 (evaluate_at a2) (evr_100 _).1
  obtain ⟨c1, c2⟩ := matrix_estimate_of_smooth_continuity le_rfl t1 a2
  have o {y : transform_compatible n ℚ_[l]} (h : ‖y - 1‖ ≤ prime_radius l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ norm_add_le_of_ultrametric_1 (h.trans (pow_le_one₀ p0.le p1)) norm_one_le_one
  have curve_point_vanishing_of_fiber_hypotheses := norm_add_le_of_ultrametric_1 (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at curve_point_vanishing_of_fiber_hypotheses
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, SurjectiveParabolicLieEndomorphism.mul u1.1.2 x1.1.2⟩, (padic_inv_norm_le_of_dvd zero_le_one).1 ((padic_value_prime_zpow ((padic_inv_norm_le_of_dvd zero_le_one).2 u1.2.1) _).trans ((padic_inv_norm_le_of_dvd zero_le_one).2 x1.2.1)),
      (padic_inv_norm_le_of_dvd zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (galois_valuation_estimate h_loc_20248 _).trans ((padic_inv_norm_le_of_dvd zero_le_one).2 x1.2.2)
  · rw [deformed_anticommutator, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact lie_coordinates_mul (o curve_point_vanishing_of_fiber_hypotheses) ((galois_valuation_estimate h1 z).trans (o unit_equation_ratio_height_le)) (lie_coordinates_of_norm_le _ curve_point_vanishing_of_fiber_hypotheses) (lie_coordinates_mul (o unit_equation_ratio_height_le) h1 (lie_coordinates_of_norm_le _ unit_equation_ratio_height_le) (lie_transform_of_invariant_subspace _ _ h2))

theorem lie_102 : intermediate_field_valuation_extension_property := valuation_extension_of_local countable_ad_cube_eq_neg_ad
end finite_scale_index.indexed_polynomial_row.PrimeContinuity
