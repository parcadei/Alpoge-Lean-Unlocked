import P.LeExpandedBoundOfLevelLe_M87340
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsBoundedAnnihilatorOfAeval_M52583
import P.ScaledMulMemFiltration_M84421
import P.BoundedIdempotentReduction_M79904

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomialMaps
open finite_scale_index PolynomialMethods.K Matrix Filter Topology
variable {D : IsHypersurfacePresentation} {R : ℕ}
theorem lie_102 : {p : transform_compatible D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (transform_compatible D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : transform_compatible D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : transform_compatible D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := analytic_matrix_data.MatrixNorms.ind_102.commute_local_parameter_pow b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem entry_dependent_of_commutes_ad (h : HeightGrowthBounds D R) {p : transform_compatible D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : is_dependent_over_set (A 4 R) (p i j) := by
  have : EvenHeightInequalities (det_102 h.1) D.L 0 := ⟨h.2.1⟩
  have d : bounded_automorphy_condition (A 1 R) fun q : Unit × transform_compatible D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := bounded_relation_estimate h.1
  have c : smooth_transition_chain_rule ℂ (transform_compatible D.n ℂ) ≤ A 1 R := bound_of_contains_special_linear h.1 _
  have r : ArithmeticProjectorData ℂ (A 2 (A 1 R)) () p := ((box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit _ _ ((coordinate_row_pairing h.1).definable_vector_combination 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 lie_102).1
  rw [scale_add] at r
  have t : dependent_automorphy_entries ℂ (A 1 (A 3 R)) p := box_parametrization_principle.weighted_vanishing_transfer.1 Unit _ _ ((coordinate_row_pairing h.1).definable_vector_combination 3) (Nat.zero_le _) (c.trans (stage_bound_mono_1 (by omega) R)) _ _ (·.elim) r
  rw [scale_add] at t
  exact t (i, j, ())
theorem entry_bound_of_system (h : HeightGrowthBounds D R) {k : Type} [Field k] (f : k →+* ℂ) {p : transform_compatible D.n k} (c : analytic_matrix_data.PolynomialMatrixEvaluation_1.ind_102 p) (i j) : is_dependent_over_set (A 4 R) (p i j) :=
  P.dependent_of_injective_map f (entry_dependent_of_commutes_ad h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem polynomial_condition_of_matrix_estimate (real_matrix_estimate_1 : analytic_matrix_data.analytic_continuity_condition_6) : polynomial_vanishing_condition_16 (A 20) := fun _ R _ h e i j => is_dependent_over_set_mono (entry_bound_of_system h Complex.ofRealHom (analytic_matrix_data.MatrixIdeal_1.conjugate_commutation_criterion real_matrix_estimate_1 e) i j) (stage_bound_mono_1 (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : ContainsSpecialLinear_1 R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, is_dependent_over_set R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound⟩ := (box_parametrization_principle.number_field_valuation_property_holds (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.dependent_map (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at cubic_parameter_bound
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (deformed_anticommutator o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ cubic_parameter_bound ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (deformed_anticommutator none).2
    rw [← hy] at a cubic_parameter_bound
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 cubic_parameter_bound))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem rational_span_of_group_action_le {n b : ℕ} {Γ : Subgroup (matrix_transformation_group n)} (nb : n ≤ b) (exi_122 : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | Adj_101 b γ}) :
    Submodule.span ℚ ((fun γ => inv_height_bound_iff_mul_mem γ - 1) '' (Γ : Set (matrix_transformation_group n))) ≤
      Submodule.span ℚ ((fun γ => inv_height_bound_iff_mul_mem γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (transform_compatible n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => inv_height_bound_iff_mul_mem γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have local_congruence_of_intertwining : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos exi_122 exi_122) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (local_congruence_of_intertwining k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, inv_height_bound_iff_mul_mem γ - 1 ∈ W k → inv_height_bound_iff_mul_mem (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : inv_height_bound_iff_mul_mem s - 1 ∈ W k := local_congruence_of_intertwining k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, inv_height_bound_iff_mul_mem (s * γ) - 1 = inv_height_bound_iff_mul_mem s * (inv_height_bound_iff_mul_mem γ - 1) + (inv_height_bound_iff_mul_mem s - 1) := fun γ => by
      rw [show inv_height_bound_iff_mul_mem (s * γ) = inv_height_bound_iff_mul_mem s * inv_height_bound_iff_mul_mem γ from L.lift_mul_eq_lift_add _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (inv_height_bound_iff_mul_mem s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (mul_106 ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine local_congruence_of_intertwining shifted_commutator_sandwich_eq_zero (Subgroup.closure_induction_left (p := fun γ _ => inv_height_bound_iff_mul_mem γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group n) = 1 from L.matrix_lift_one, sub_self]
  exact zero_mem _
open analytic_matrix_data in
theorem polynomial_estimate_of_height_growth (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (norm_sq_mul_pow_le_sum_of_squares : MatrixNorms_1.compact_domain_coordinate_bound) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (fx : valuation_extension_hypothesis_5) (exists_ring_maps_with_nilpotent_images : fixed_point_of_field_action_compatibility) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4)
    (h : HeightGrowthBounds D R) (gen : uniform_size_condition D 3 R) {e} (he : admissible_transform D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ ResidueMatrices.ModularMatrixActions_1.hypersurface_congruence_condition D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := norm_sq_mul_pow_le_sum_of_squares D 3 three_pos dvd_rfl
  obtain ⟨π, p, weierstrass_invariants_and_torsion_mem⟩ := ResidueMatrices.weighted_derivative_sequence count_le_succ_height_mul_pi f670928 real_matrix_estimate_1 he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => inv_height_bound_iff_mul_mem γ - 1) '' {γ ∈ D.norm_kronecker_eq_mul 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have h_exists_141 := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (rational_span_of_group_action_le h.2.1.1 r1 gen.1 (sp _ (weierstrass_invariants_and_torsion_mem (Pi.single i 1)))))
  have scaled_det_eq_of_mem_span := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => inv_height_bound_iff_mul_mem γ - 1) '' {γ ∈ D.norm_kronecker_eq_mul 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ h_mem_1711 h_loc_19751 using g1
  have : EvenHeightInequalities (det_102 h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := bound_of_contains_special_linear h.1 _
  have power_growth_estimate_of_le_pow : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := bound_of_contains_special_linear h.1 _
  have polynomial_bound_by_sixth_power : is_dependent_over_set (A 1 R) (scaled_mul_mem_filtration D.L ℂ).det := is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 h.1) 99 (b := (scaled_mul_mem_filtration D.L ℂ).det) (by decide) ()) (special_linear_bound_aux h.1 99)
  have derivation_eq_on_transcendence_basis : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration D.L S).det = ((scaled_mul_mem_filtration D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm
  have eight_mul_sq_le_add_three_cube := ((box_parametrization_principle.arithmetic_valuation_condition_holds _ _ polynomial_bound_by_sixth_power).2.2.2.2.2.2 ((scaled_mul_mem_filtration D.L ℤ).det : ℤ) ((derivation_eq_on_transcendence_basis ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at eight_mul_sq_le_add_three_cube
  have par_102 : ContainsSpecialLinear_1 (A 4 R) := (coordinate_row_pairing h.1).definable_vector_combination 4
  have mixed_sum_le_cube : ∀ i a b, is_dependent_over_set (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : EvenHeightInequalities (det_102 par_102) D.L 0 := ⟨(height_growth_bounds_mono h (le_expanded_bound_of_level_le 4 R)).2.1⟩
    have : BoundedProjectionData ℚ (det_102 par_102) π 0 := .sq_le_sum_norm_pow_sq (entry_bound_of_system h (Rat.castHom ℂ) p.ce)
    exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℚ) (det_102 par_102) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((special_linear_bound_aux par_102 99).trans_eq (scale_add 1 4 R))
  have triple_mul_le_cube : ∀ j a b, is_dependent_over_set (A 5 R) (g j a b) := fun j a b => by
    have evr_100 : ContainsSpecialLinear_1 (A 1 R) := (coordinate_row_pairing h.1).definable_vector_combination 1
    have : ∀ x y, ScaleDominates (det_102 evr_100) ((γ j).1 x y).natAbs 0 := fun x y => .valuation_lifting_of_independent_triple (((h_mem_1711 j).2 x y).trans (Int.ofNat_le.2 power_growth_estimate_of_le_pow))
    have : ScaleDominates (det_102 evr_100) D.n 0 := ⟨h.2.1.1.trans (le_expanded_bound_of_level_le 1 R)⟩
    rw [← h_loc_19751]
    exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℚ) (det_102 evr_100) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : transform_compatible D.n ℚ)) (by decide) (a, b, ()))
      (((special_linear_bound_aux evr_100 99).trans_eq (scale_add 1 1 R)).trans (stage_bound_mono_1 (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := h_exists_141 i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((coordinate_row_pairing h.1).definable_vector_combination 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ scaled_det_eq_of_mem_span).trans (n1.trans (stage_bound_mono_1 (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (mixed_sum_le_cube i _ _) fun j => triple_mul_le_cube j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [scale_add] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := L.killing_det_ne_zero D.mem
  have is_compatible_lie_extension : 0 < (A 6 R).factorial * ((scaled_mul_mem_filtration D.L ℤ).det.natAbs * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (derivation_eq_on_transcendence_basis ℚ ▸ d0))))
  refine ⟨_, is_compatible_lie_extension, ?_, ResidueMatrices.ModularMatrixActions_1.bounded_idempotent_reduction f670928 real_matrix_estimate_1 el fx exists_ring_maps_with_nilpotent_images lie_normalizer_reduction_1 polynomial_continuity_condition_holds_1 t s p weierstrass_invariants_and_torsion_mem (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (h_mem_1711 j).1)
    (fun _ => h_loc_19751) is_compatible_lie_extension (C := fun i j => (z i j * (scaled_mul_mem_filtration D.L ℤ).det) • (scaled_mul_mem_filtration D.L ℤ).adjugate) fun i j => ?_⟩
  · have polynomial_matrix_data_1 : ContainsSpecialLinear_1 (A 6 R) := (coordinate_row_pairing h.1).definable_vector_combination 6
    have : ScaleDominates (det_102 polynomial_matrix_data_1) (scaled_mul_mem_filtration D.L ℤ).det.natAbs 0 := .valuation_lifting_of_independent_triple (eight_mul_sq_le_add_three_cube.trans (Int.ofNat_le.2 (stage_bound_mono_1 (j := 1) (k := 6) (by omega) R)))
    exact (bound_of_contains_special_linear polynomial_matrix_data_1 _).trans_eq (scale_add 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← derivation_eq_on_transcendence_basis ℚ]
    congr 1
    field_simp

end PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomialMaps
