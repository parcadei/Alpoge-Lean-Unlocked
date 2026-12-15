module
public import P.MapAevalInt_M05508
public import P.AbsoluteValueIntCastLe_M00695
public import P.MvPolynomialPropertyHolds_M74357

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Matrix PolynomialRelations_11

theorem lifted_complexity_bound_of_polynomial_bounds (hC : weighted_cubic_eval_log_height_bound) (hK : arithmetic_polynomial_condition_8) : lifted_complexity_bound := by
  intro h_le_822 M₁ M₂ M₃ G G' hL h_le_5518 h_mem_2016 hPos
  unfold valuation_error_control cone_system_principle
  intro g M s T R U hlo_168 h_loc_17504 hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := hlo_168.1
  have hM : 0 < M := hlo_168.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have h_loc_23519 := (h_mem_2016 g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at h_loc_23519
  obtain ⟨E₀, h_loc_16118⟩ := Function.ne_iff.mp h_loc_23519.1
  simp only [Pi.zero_apply] at h_loc_16118
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_loc_18822⟩ := T.dense_rational_place_criterion τ hτ
  have h_ne_zero_517 : derivation_divergence M τ (T.frame_equiv f₀) ≠ 0 := by
    intro h; apply hf₀; rw [h_loc_18822, h, mul_zero]
  have hθ : theta_value_at_level M τ ≠ 0 := by
    intro h0
    apply h_ne_zero_517
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_loc_8506 : infinite_place_bounds_1 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_ne_zero_697, zero_smul])
  have h_loc_6906 : ∀ b, infinite_place_bounds_1⁻¹ * theta_value_at_level M τ b = i (y b) := by
    intro b
    rw [h_ne_zero_697, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ h_loc_8506]
  obtain ⟨definable_exists_of_reindexing, hxI, h_arg_11117, h_loc_13230, hxW, hxD, ⟨α, hα⟩, h_loc_6446⟩ :=
    h_le_822 g M T τ infinite_place_bounds_1⁻¹ hτ (inv_ne_zero h_loc_8506) ⟨_, h_loc_16118⟩
  have h_loc_9026 : definable_exists_of_reindexing ∘ Sum.inl = i ∘ (y ∘ T.index_equiv_3) := by
    funext a
    simp only [Function.comp_apply, h_arg_11117, h_loc_6906]
  obtain ⟨f, hf, -, hq, h_loc_84⟩ := h_loc_17504.exists_curve_derivation_bound
  have h_le_2623 : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm h_loc_18040 h_mem_1694 using hq
  have h_mem_1049 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => h_le_2623 (h_mem_1694 j)
  have h_le_6082 : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, analytic_jet_coordinates, h_loc_7969, -, hι, -⟩ := h_loc_17504.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have h_loc_16179 : (aeval (R := ℤ) definable_exists_of_reindexing).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.index_equiv_3)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval definable_exists_of_reindexing (rename Sum.inl P) = i (aeval (y ∘ T.index_equiv_3) P)
    rw [aeval_rename, map_aeval_int, h_loc_9026]
  have scaled_root_bound : ∀ j, Polynomial.aeval (definable_exists_of_reindexing (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.index_equiv_3)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) definable_exists_of_reindexing).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (h_mem_1049 j)
    rw [Polynomial.hom_eval₂, h_loc_16179] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => definable_exists_of_reindexing (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact scaled_root_bound j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨definable_exists_of_reindexing (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.extend_coordinates (y ∘ T.index_equiv_3) y'
  have exists_ad_nilpotent_eigenvector_of_row_pairings : i' ∘ x = definable_exists_of_reindexing := by
    funext u
    rcases u with a | j
    · exact (congrFun h_loc_9026 a).symm
    · rfl
  have com_102 : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval definable_exists_of_reindexing P := fun P => by
    rw [map_aeval_int, exists_ad_nilpotent_eigenvector_of_row_pairings]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have h_le_2234 : finrank L L' ≤ (s + 1) ^ s := by
    have hL := finrank_adjoin_roots_le (K := L) (fun j => definable_exists_of_reindexing (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, scaled_root_bound j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (h_loc_18040 j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos h_le_6082
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with h_loc_17124
  have exists_normalized_moment_derivative : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, root_relations⟩ := log_parameter_lower_bound hL s N d exists_normalized_moment_derivative
  have h_le_8841 : g + M ≤ s := by have := h_loc_17504.level; omega
  have h_le_6322 : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_loc_1941 : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.constant_coeff_pos_of_quadratic.ne'
  have hy₁ : embedded_coordinate_condition i' (theta_value_at_level M τ) (algebraMap L L' ∘ y) := ⟨infinite_place_bounds_1, h_ne_zero_697⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.index_equiv_3 (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := w_arith.AnalyticHypotheses.log_height_base_change_1 y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast h_le_6322
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_le_2234
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [com_102, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← com_102, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [com_102, hxD] at h'
      exact mul_ne_zero (mul_ne_zero h_loc_1941 (pow_ne_zero _ (inv_ne_zero h_loc_8506))) h_loc_16118 h'
    · have h' := congrArg i' h
      rw [map_zero, com_102, hxW] at h'
      exact mul_ne_zero (mul_ne_zero h_loc_1941 (pow_ne_zero _ (inv_ne_zero h_loc_8506))) h_ne_zero_517 h'
  · intro v wed_100 height_cons_one_le_sum h_loc_7251
    have hvc : ConePolynomialSystem.HomogeneousOppositeMap T.cone definable_exists_of_reindexing (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (wed_100 P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, com_102] using h
    obtain ⟨μ, B, hB, h_loc_21411⟩ := h_loc_6446 (i' ∘ v) hvc
    have h_loc_1157 : infinite_place_bounds_1⁻¹ * theta_value_at_level M τ (T.index_equiv_3 a₀) = 1 := by
      rw [h_loc_6906, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ h_loc_16118 (T.index_equiv_3 a₀) infinite_place_bounds_1⁻¹ μ B (by rw [h_loc_1157]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (h_loc_7251 e e')
      rw [map_zero] at h
      unfold ConePolynomialSystem.conjugate_dual_list_criterion at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.index_equiv_3 _ _ fun c => ?_).symm
      have h_loc_1182 := h_loc_21411 c
      simp only [Function.comp_apply] at h_loc_1182
      rw [map_mul, com_102, h_loc_1182, h_arg_11117]
      congr 1
      change aeval definable_exists_of_reindexing (aeval _ _) = _
      rw [aeval_aeval]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact h_loc_13230
      | some b => simp [h_arg_11117]
    intro c
    apply i'.injective
    have h0 := h_loc_21411 a₀
    have h1 := h_loc_21411 c
    simp only [Function.comp_apply, height_cons_one_le_sum, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, h_arg_11117, h_loc_1157, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (h_le_5518 g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.frame_equiv.symm fr))) hy₁ ⟨(T.c * infinite_place_bounds_1⁻¹ ^ matrix_size_bound_3 g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, com_102, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.frame_equiv.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.frame_equiv.symm (fun f => aeval x (T.cone.W f))
    unfold relative_height at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have h_loc_20566 := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((matrix_size_bound_3 g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have h_loc_2186 := (h_mem_2016 g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at h_loc_2186
    have h2 := h_loc_2186.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * infinite_place_bounds_1⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, com_102, hxD]
      field_simp⟩
    rw [hxh]
    have h_loc_15643 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS h_loc_15643]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := exists_matrix_for_theta_derivatives τ (Subtype.val ∘ E₀) h_loc_16118 (T.c * infinite_place_bounds_1⁻¹ ^ (g + 2))
      (mul_ne_zero h_loc_1941 (pow_ne_zero _ (inv_ne_zero h_loc_8506)))
    have hH : ∀ e : rank_condition_space g M, period_polynomial_coordinate τ e =
        (i' ∘ (framed_cone_polynomial_condition T R U).exists_torsion_scalar_translate x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => theta_partial_derivative {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [com_102, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine point_family_bound_antitone hP ?_
    rw [hxh]
    have h_loc_15643 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS h_loc_15643]
  · set ζ := aeval x T.root with hζ
    have h_loc_17558 : i' ζ = residue_character_component M := by rw [hζ, com_102, h_loc_13230]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, h_loc_17558, residue_character_pow hM, map_one])
    have hb := hC L' (Der_100 g M) (T.cone.θ × (framed_cone_polynomial_condition T R U).E × (framed_cone_polynomial_condition T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.index_equiv_3 q.1) q.2.1 q.2.2.1 (T.index_equiv_3 q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (framed_cone_polynomial_condition T R U).E × (framed_cone_polynomial_condition T R U).E × T.cone.θ =>
        aeval x ((framed_cone_polynomial_condition T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (Der_100 g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.index_equiv_3 q.1) q.2.1 q.2.2.1 (T.index_equiv_3 q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [aeval_aeval]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.extend_coordinates]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.weight_lt_of_boundary_bound (s + N)).le.trans hS1)
      exact_mod_cast this
    have h_loc_15643 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS h_loc_15643]
  · have h_mem_1469 : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (h_loc_84 α).1
    choose n Δ' hn h_loc_2170 h_loc_12244 h_loc_8800 hlo_136 using fun α => (h_loc_84 α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), h_loc_2170 α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.weighted_norm_mul_le d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, h_mem_1694 j⟩
    have log_height_le_of_size_bound := exists_monic_bounded_relation T f Δ' hfh hqs h_mem_1469 hΔ h_loc_8800 hlo_136 h_loc_17504 (fun j => (hf j).2.1) h_loc_12244
      (fun j => ⟨q j, hqm j, h_loc_18040 j, h_mem_1694 j⟩)
    have hk : matrix_size_bound_3 g ≤ (s + 2) ^ 2 := matrix_size_le_square (by omega)
    have hsz' := jacobian_bound_mono log_height_le_of_size_bound (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have h_le_2070 : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_le_2234
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => definable_exists_of_reindexing (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (polynomial_cone T f Δ' hfh hqs h_mem_1469 hΔ h_loc_8800 hlo_136).I,
        aeval ((polynomial_cone T f Δ' hfh hqs h_mem_1469 hΔ h_loc_8800 hlo_136).extend_coordinates (y ∘ T.index_equiv_3) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (com_102 P).trans (hxI P (h_le_2623 hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := cone_extension_discriminant_bound _ _ _ hsz' h_le_2070 L L' le_rfl (y ∘ T.index_equiv_3) y' hadj hrel
    have hA := log_abs_number_field_discr_nonneg_1 L
    have hh := logHeight_nonneg (y ∘ T.index_equiv_3)
    have h_loc_3728 : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := h_le_2234.trans ((Nat.le_mul_of_pos_right _ exists_normalized_moment_derivative).trans hS2)
      exact_mod_cast this
    have h_diff_80 : (pairing_polynomial_bound_2 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast root_relations
    have hF : (pairing_polynomial_bound_2 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : pairing_polynomial_bound_2 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ exists_normalized_moment_derivative).trans root_relations
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right h_loc_3728 hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have spe_100 : (pairing_polynomial_bound_2 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.index_equiv_3) + d) ≤ S * logHeight (y ∘ T.index_equiv_3) + S := by
      rw [mul_add]
      exact add_le_add e2 h_diff_80
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.index_equiv_3) + S) := add_le_add e1 spe_100
      _ = _ := by ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

public theorem lifted_complexity_estimate_1 : lifted_complexity_bound :=
  lifted_complexity_bound.lifted_complexity_bound_of_polynomial_bounds lifted_complexity_bound.number_field_polynomial_norm_bound lifted_complexity_bound.mv_polynomial_property_holds

end w_arith.AbelianHeights_1.GradedOperatorExpansion
