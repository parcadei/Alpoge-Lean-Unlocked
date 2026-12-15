import P.AdjoinGeneratorComparison_M96606

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem exists_supported_symplectic_reduction {ι : Type} (P : (ι → ℤ) → Prop) (h : ∀ n, P n → ∃ m, P m ∧ ∀ i, n i = 2 * m i) (n : ι → ℤ)
    (hn : P n) (i : ι) : n i = 0 := by
  have k : ∀ k : ℕ, ∀ n, P n → (2 : ℤ) ^ k ∣ n i := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      obtain ⟨m, hm, e⟩ := h n hn
      rw [e, pow_succ']; exact mul_dvd_mul_left 2 (ih m hm)
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (k (n i).natAbs n hn) ?_
  rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self

theorem curve_point_vanishing_of_fiber_hypotheses (finite_matrix_property_holds_1 : polynomial_comparison_principle_1) : vanishing_of_many_curve_points_2 := by
  intro g u cyclotomic_exponents_compatible inv U U' k
  refine ⟨?_, fun h_arg_1029 k' N hN A hA => ?_, fun N hN A hA => ?_⟩
  · let b := Module.finBasis ℚ U
    choose D hD A eA using fun i => den_mul_matrix_eq_one (b i : upper_half_plane_relation g ℚ)
    choose l hl using fun i => LinearMap.exists_extend (b.coord i)
    choose F hF r hr using fun i => scaled_derivation_eq_weighted_sum (l i)
    have residue_comparison_coordinate_transform : 0 < 2 * ∏ i, F i * D i := Nat.mul_pos two_pos (Finset.prod_pos fun i _ => Nat.mul_pos (hF i) (hD i))
    choose B hB coordinate_transform using fun i => k _ residue_comparison_coordinate_transform (A i) (eA i ▸ U.smul_mem _ (b i).2)
    obtain ⟨v, wed_100⟩ := inv _ residue_comparison_coordinate_transform
    have z := exists_supported_symplectic_reduction (fun n => ∑ i, n i • B i = 0) fun n hn => by
      have c : congruent_at_prime (2 * ∏ i, F i * D i) (∑ i, n i • A i) 0 := by
        have e := congruent_iff_eq_add_smul.1 (congruent_one_mul_comm wed_100)
        have e' := congrArg (fun z => pow_100 (2 * ∏ i, F i * D i) (v * (z * u (2 * ∏ i, F i * D i)))) hn
        have e'' := fun i => congruent_iff_eq_add_smul.1 (coordinate_transform i)
        rw [congruent_iff_eq_add_smul]
        simp only [map_mul, map_one, map_sum, map_zsmul, map_zero, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, zero_mul, mul_zero] at e e' e'' ⊢
        simpa only [← e'', ← mul_assoc, e, one_mul] using e'
      obtain ⟨Z, int_109⟩ := exists_smul_of_congruent_zero c
      have ev : ∀ i, ∃ m, n i = 2 * m := fun i => by
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun i => F i * D i) (Finset.mem_univ i)
        have e := congrArg (fun z => l i (exists_derivation_over_algebraic_extension z)) int_109
        have lb : ∀ j, l i (b j : upper_half_plane_relation g ℚ) = if j = i then 1 else 0 := fun j => by
          have := LinearMap.congr_fun (hl i) (b j)
          simpa [Finsupp.single_apply] using this
        simp only [transform_finset_sum, rational_matrix_int_smul, eA, map_sum, map_smul, lb, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ht] at e
        refine ⟨t * ∑ p, r i p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
        rw [Int.cast_mul, Int.cast_mul, ← hr i Z]
        refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hD i).ne') ?_
        rw [e]; push_cast; ring
      choose m hm using ev
      refine ⟨m, ?_, hm⟩
      simp only [hm, mul_smul, ← Finset.smul_sum] at hn
      exact (smul_eq_zero.1 hn).resolve_left two_ne_zero
    have li : LinearIndependent ℚ fun i => (⟨exists_derivation_over_algebraic_extension (B i), hB i⟩ : U') := by
      refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
      obtain ⟨E, hE, n, hn⟩ := exists_common_matrix_denominator c
      have hc' : ∑ i, c i • exists_derivation_over_algebraic_extension (B i) = 0 := by simpa using congrArg Subtype.val hc
      have := z n (integral_matrix_transform_injective (by
        simp only [transform_finset_sum, rational_matrix_int_smul, ← hn, mul_smul, ← Finset.smul_sum, hc', smul_zero]
        ext i j; simp [exists_derivation_over_algebraic_extension])) i
      have e := hn i
      rw [this, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 hE.ne')
    simpa using li.fintype_card_le_finrank
  · have : ∀ K, ∃ v, 0 < K → congruent_at_prime K (u K * v) 1 := fun K => by
      by_cases h : 0 < K
      · exact (inv K h).imp fun _ a _ => a
      · exact ⟨0, fun a => absurd a h⟩
    choose v wed_100 using this
    obtain ⟨D, hD, h⟩ := mab_100 finite_matrix_property_holds_1 {(LinearMap.id, U'), (LinearMap.id, h_arg_1029)} (fun K => u K * A * v K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k K hK A hA; exists_integral_intertwiner (wed_100 K hK) a b⟩
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k' K hK A hA; exists_integral_intertwiner (wed_100 K hK) a b⟩)
    obtain ⟨C, hC, tot_100⟩ := h N hN
    exact ⟨C, ⟨hC _ (Or.inl rfl), hC _ (Or.inr rfl)⟩,
      adjoin_generator_comparison cyclotomic_exponents_compatible (Nat.mul_pos hD hN) (Dvd.intro_left D rfl) (wed_100 _ (Nat.mul_pos hD hN)) tot_100⟩
  · have key : ∀ Y ∈ Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A}, ∃ D : ℕ, 0 < D ∧ ∃ Y₀,
        exists_derivation_over_algebraic_extension Y₀ = (D : ℚ) • Y ∧ ∀ K, 0 < K → ∃ C, exists_derivation_over_algebraic_extension C ∈ Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} ∧
          congruent_at_prime K (u K * Y₀) (C * u K) := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hY
        obtain ⟨D, hD, a₀, complex_linear_part_basis⟩ := den_mul_matrix_eq_one a
        obtain ⟨E, hE, b₀, antilinear_part_eq⟩ := den_mul_matrix_eq_one b
        refine ⟨D * E, Nat.mul_pos hD hE, a₀ * b₀ - b₀ * a₀, ?_, fun K hK => ?_⟩
        · simp only [matrix_extension_sub, germ_value_mul, complex_linear_part_basis, antilinear_part_eq, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, Nat.cast_mul,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', coeff_add_2⟩ := k K hK a₀ (complex_linear_part_basis ▸ U.smul_mem _ ha)
          obtain ⟨b', hb', valuation_det_le_of_span⟩ := k K hK b₀ (antilinear_part_eq ▸ U.smul_mem _ hb)
          refine ⟨a' * b' - b' * a', Submodule.subset_span ⟨_, ha', _, hb', by rw [matrix_extension_sub, germ_value_mul, germ_value_mul]⟩, ?_⟩
          rw [congruent_iff_eq_add_smul] at *
          simp only [map_mul, map_sub, mul_sub, sub_mul] at *
          rw [← mul_assoc, ← mul_assoc, coeff_add_2, valuation_det_le_of_span, mul_assoc, mul_assoc, coeff_add_2, valuation_det_le_of_span, mul_assoc, mul_assoc]
      | zero => exact ⟨1, one_pos, 0, by ext i j; simp [exists_derivation_over_algebraic_extension], fun K _ =>
          ⟨0, by rw [show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 by ext i j; simp [exists_derivation_over_algebraic_extension]]; exact Submodule.zero_mem _, by
            rw [mul_zero, zero_mul]; exact congruent_at_prime_refl _ _⟩⟩
      | add a b _ _ ha hb =>
        obtain ⟨D, hD, a₀, complex_linear_part_basis, ha⟩ := ha
        obtain ⟨E, hE, b₀, antilinear_part_eq, hb⟩ := hb
        refine ⟨D * E, Nat.mul_pos hD hE, (E : ℤ) • a₀ + (D : ℤ) • b₀, ?_, fun K hK => ?_⟩
        · simp only [derivation_extension_subadditive, rational_matrix_int_smul, complex_linear_part_basis, antilinear_part_eq, smul_smul, smul_add, Nat.cast_mul, Int.cast_natCast,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', coeff_add_2⟩ := ha K hK
          obtain ⟨b', hb', valuation_det_le_of_span⟩ := hb K hK
          refine ⟨(E : ℤ) • a' + (D : ℤ) • b', ?_, ?_⟩
          · rw [derivation_extension_subadditive, rational_matrix_int_smul, rational_matrix_int_smul]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ hb')
          · rw [congruent_iff_eq_add_smul] at *
            simp only [map_mul, map_add, map_zsmul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at *
            rw [coeff_add_2, valuation_det_le_of_span]
      | smul q a _ ha =>
        obtain ⟨D, hD, a₀, complex_linear_part_basis, ha⟩ := ha
        refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, q.num • a₀, ?_, fun K hK => ?_⟩
        · rw [rational_matrix_int_smul, complex_linear_part_basis, smul_smul, smul_smul, ← Rat.mul_den_eq_num]; congr 1; push_cast; ring
        · obtain ⟨a', ha', coeff_add_2⟩ := ha K hK
          refine ⟨q.num • a', by rw [rational_matrix_int_smul]; exact Submodule.smul_mem _ _ ha', ?_⟩
          rw [congruent_iff_eq_add_smul] at *
          simp only [map_mul, map_zsmul, mul_smul_comm, smul_mul_assoc] at *
          rw [coeff_add_2]
    obtain ⟨D, hD, Y₀, e, h⟩ := key _ hA
    obtain rfl : Y₀ = (D : ℤ) • A := integral_matrix_transform_injective (by rw [e, rational_matrix_int_smul, Int.cast_natCast])
    have p := Nat.mul_pos hD hN
    obtain ⟨C, hC, tot_100⟩ := h _ p
    obtain ⟨v, wed_100⟩ := inv _ p
    obtain ⟨B, rfl, hB⟩ := exists_polynomial_quotients_and_remainder hD (congruent_of_dvd (Dvd.intro N rfl) wed_100) tot_100
    rw [rational_matrix_int_smul, Int.cast_natCast] at hC
    have c := cyclotomic_exponents_compatible N _ p (Dvd.intro_left D rfl)
    exact ⟨B, mem_of_nat_smul_mem hD hC, congruent_at_prime_trans (congruent_intertwiner_mul c (congruent_at_prime_refl _ _))
      (congruent_at_prime_trans hB (congruent_intertwiner_mul (congruent_at_prime_refl _ _) (congruent_at_prime_symm c)))⟩

theorem determinant_product_equations_add (a b : ℂ) : ex (a + b) = ex a * ex b := by unfold ex; rw [mul_add, Complex.exp_add]
theorem quadratic_exp_invariant_int_shift (n : ℤ) : ex n = 1 := by unfold ex; rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I n

theorem exists_coordinate_translation_1 : mv_polynomial_growth_condition_1 := by
  intro g
  refine ⟨fun τ y m => ?_, fun M M' hM' ⟨k, hk⟩ => ?_⟩
  · unfold exists_rational_intertwiner_of_weight_vanishing
    rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
    refine tsum_congr fun n => ?_
    have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℚ) : ℂ)) =
        fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
      funext j; simp
    simp only []
    rw [e, ← determinant_product_equations_add, ← mul_one (ex (_ + (_ - _))), ← quadratic_exp_invariant_int_shift (∑ j, n j * m (.inl j)), ← determinant_product_equations_add]
    congr 1
    generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
    simp only [dotProduct, Finset.sum_div]
    push_cast
    rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · subst hk
    have com_109 : 0 < k := Nat.pos_of_mul_pos_left hM'
    let e : FiniteRelationWitnesses g M → FiniteRelationWitnesses g (M * k) := fun c i => ⟨c i * k, Nat.mul_lt_mul_of_pos_right (c i).2 com_109⟩
    have he : ∀ τ : WittCoordinateLift g, number_field_evaluation_estimate (M * k) τ ∘ e = number_field_evaluation_estimate M τ := fun τ => by
      funext c
      simp only [Function.comp, number_field_evaluation_estimate, e]
      congr 1; funext i; push_cast
      exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 com_109.ne')
    constructor
    · rintro _ ⟨d, P, hP, -, rfl⟩
      exact ⟨d, rename e P, hP.rename_isHomogeneous, fun _ => trivial, by simp only [eval_rename, he]⟩
    · refine Subgroup.closure_mono fun γ h τ hτ => ?_
      obtain ⟨s, hs, h⟩ := h τ hτ
      exact ⟨s, hs, by rw [← he, ← he, h]; rfl⟩

theorem eval_homogeneous_mul_2 {κ : Type} [Fintype κ] {k : ℕ} {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous k) (f : ℂ →+* ℂ)
    (s : ℂ) (z : κ → ℂ) : eval₂ f (fun i => s * z i) P = s ^ k * eval₂ f z P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    have := hP (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem rational_shift_invariance (t0 : mv_polynomial_growth_condition_1) (τ : WittCoordinateLift g) {M : ℕ} (hM : 0 < M) {w w' : power_series_order_ideal g → ℤ}
    (h : ∀ i, ((2 * M ^ 2 : ℕ) : ℤ) ∣ w' i - w i) : (exists_rational_intertwiner_of_weight_vanishing τ fun i => (w' i : ℚ) / M) = exists_rational_intertwiner_of_weight_vanishing τ fun i => (w i : ℚ) / M := by
  choose k hk using h
  have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have m1 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e : (fun i => (w' i : ℚ) / M) = fun i => (w i : ℚ) / M + ((2 * M * k i : ℤ) : ℚ) := by
    funext i
    rw [eq_add_of_sub_eq' (hk i)]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (w i : ℚ) / M) fun i => 2 * M * k i]
  convert one_mul _
  rw [← quadratic_exp_invariant_int_shift (∑ j, (w (.inl j) * k (.inr j) - w (.inr j) * k (.inl j) + 2 * M ^ 2 * k (.inl j) * k (.inr j)))]
  congr 1
  rw [Finset.sum_div]; push_cast
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem box_divisibility_of_separation (t0 : mv_polynomial_growth_condition_1) (polynomial_bound_of_joint_filtration : polynomial_growth_condition_1) (c0 : uniformized_torsion_subgroup) : exists_dvd_of_box_dimension := by
  have fwd : ∀ g σ (u : ℕ → upper_half_plane_relation g ℤ) (M N : ℕ), 0 < N → 2 * M ^ 2 ∣ N → ∀ f ∈ level_function_space M, ∃ f' ∈ level_function_space M,
      ∀ x x', conjugate_orbit_condition σ u N x x' → (f x = 0 ↔ f' x' = 0) := by
    rintro g σ u M N hN d _ ⟨k, P, hP, -, rfl⟩
    have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at d; omega
    have red : ∀ w : power_series_order_ideal g → ℤ, ∃ (c : FiniteRelationWitnesses g M) (ζ : ℂ), ∀ τ : WittCoordinateLift g, (exists_rational_intertwiner_of_weight_vanishing τ fun i => (w i : ℚ) / M) = ζ * number_field_evaluation_estimate M τ c := by
      intro w
      have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
      have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
      refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
        Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
      congr 1; funext i
      have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
      rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp
    choose π ζ hπ using fun c : FiniteRelationWitnesses g M => red (u N *ᵥ fun i => ((c i : ℕ) : ℤ))
    refine ⟨_, ⟨1 * k, eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P,
      hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _, fun _ => trivial, rfl⟩, ?_⟩
    rintro x x' ⟨v, mv, commuting_span_involution_bound⟩
    obtain ⟨κ, hκ, val⟩ := mv.val
    have e : (σ : ℂ →+* ℂ) ∘ number_field_evaluation_estimate M x = fun c => κ * (ζ c * number_field_evaluation_estimate M x' (π c)) := by
      funext c
      have := val M N hN d fun i => ((c i : ℕ) : ℤ)
      simp only [Int.cast_natCast] at this
      rw [← hπ, ← rational_shift_invariance t0 x' hM (w' := v N *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
      · exact this
      · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (congruent_of_dvd d commuting_span_involution_bound i j).mul_right _
    have e1 : σ (eval (number_field_evaluation_estimate M x) P) = κ ^ k * eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * number_field_evaluation_estimate M x' (π c)) P := by
      rw [← eval_homogeneous_mul_2 hP, ← e]
      exact eval₂_comp_left (σ : ℂ →+* ℂ) (RingHom.id ℂ) (number_field_evaluation_estimate M x) P
    have e2 : eval (number_field_evaluation_estimate M x') (eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P) =
        eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * number_field_evaluation_estimate M x' (π c)) P := by
      rw [eval₂_comp_left]
      congr 1
      · ext r; simp
      · funext c; simp
    simp only []
    rw [e2, ← map_eq_zero_iff σ σ.injective, e1, mul_eq_zero, or_iff_right (pow_ne_zero k hκ)]
  intro g σ τ τ' u M N mk hN d
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  refine ⟨fun a b ⟨_, m, _⟩ => ⟨m.src, m.tgt⟩, polynomial_bound_of_joint_filtration g σ τ τ' u mk N hN, fun b hb => ?_, fwd g σ u M N hN d,
    fun f' hf' => ?_⟩
  · obtain ⟨a, h⟩ := polynomial_bound_of_joint_filtration g σ.symm τ' τ u' mk' N hN b hb
    exact ⟨a, ((hu' N hN).2.2 a b).2 h⟩
  · obtain ⟨f, hf, h⟩ := fwd g σ.symm u' M N hN d f' hf'
    exact ⟨f, hf, fun a b r => (h b a (((hu' N hN).2.2 a b).1 r)).symm⟩

end scaled_corrections_mem_valuation_subring
end SiegelGeometry
