import P.MemPlaceRingIff_M59725

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem h_arg_10318.exists_nonzero_generators_with_one (cl : Bou_101) (co : local_expansion_and_residue_laws) (la : matrix_integrality_condition_2) (lo : integral_matrix_condition_1) {k F : Type} [Field k] [Field F]
    [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (Place_1 k F)} (hD : D.Nonempty)
    {z : Place_1 k F → F} (hz : ∀ P ∈ D, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, CompatibleReductionLift d a ∧ derivation_place_condition a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.finite_field_condition_14 k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction)) X.K (by simp)
  refine ⟨a₀ + exists_finite_valuation_test X f, N₀ + 1 + ∑ x ∈ D, (x.valuation_pow_degree_le_of_total_degree_le ((a₀ + exists_finite_valuation_test X f) (z x))).natAbs, by omega, compatible_lift_add_test ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : Place_1 k F => (x.valuation_pow_degree_le_of_total_degree_le ((a₀ + exists_finite_valuation_test X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.rec_101 cl.algebraic_extension_condition_3
    have eva_108 : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.deriv_ne_zero_of_order_one_1 cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 P hp1
      convert (local_condition_shift_iff (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, derivation_product_eq_mul]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [eva_108] using hS
      exact cl.to_add_valuation_1 k F P _ _ _ (hp.2 P h3.1) ((local_condition_shift_iff co hp1 0 f).1 (by simpa [h3.2] using h2 P hS eva_108))

theorem integral_matrix_estimate : integral_matrix_condition_29 := by
  intro cl co la lo partial_derivative_relations rc cusp_norm_bounds be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.valuation_pow_degree_le_of_total_degree_le (exists_common_valuation_denominator M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := h_arg_10318.exists_nonzero_generators_with_one cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, exists_integral_tuple_of_valuation_bounds⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.field_algebra_condition_18 _ _ _)
  have hp : derivation_place_condition (a₁ + exists_finite_valuation_test X (-w₀)) D (exists_common_valuation_denominator M) N := hp₁.add cl ((interpolation_iff_divisor_mem cl co hz _).2 (neg_mem hw₀))
  have ha := compatible_lift_add_test (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + exists_finite_valuation_test X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + exists_finite_valuation_test X (-w₀) = a at *
  simp only [← ev] at exists_integral_tuple_of_valuation_bounds
  by_contra! h_loc_15676
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := h_loc_15676.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have cont_diff_at_smul_fderiv_apply : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, derivation_smul_constant ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := cusp_norm_bounds L Ω F t ht hg X b S M hM _ _ D N hI fun l => cont_diff_at_smul_fderiv_apply _ ((hd _).trans (b.valuation_algebra_map_le_one l))
  obtain ⟨w, hw, wed_100, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (partial_derivative_relations L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [SquareCornerBounds, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine cont_diff_at_smul_fderiv_apply _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (exists_integral_tuple_of_valuation_bounds (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((interpolation_iff_divisor_mem cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.toCompatibleValuationReductions.witt_reduction_eq_iff (hI.size i) (wed_100 i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - exists_finite_valuation_test X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, derivation_product_eq_mul, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.toCompatibleValuationReductions.valuation_smul]
  exact mul_lt_of_lt_one_right cp h1

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
