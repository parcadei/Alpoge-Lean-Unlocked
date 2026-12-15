import P.NumberFieldHeightBoundCondition_M45419

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace SmoothPolynomialExtension

theorem eval_map_algebra_map_eq_aeval_1 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : Space_1 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem char_zero_of_complex_algebra (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem coordinate_field_extension_degree_condition (h_arg_12706 : projective_image_criterion_nonempty) (h_loc_15878 : SmoothSeparatedModel)
    (h_loc_18719 : bombieri_lang_conjecture_1) (h_arg_9613 : Birational_1) (h_loc_15756 : extension_degree_of_local_analytic_growth)
    (k : Type) [Field k] [Algebra k ℂ] (V : HomogeneousPrimeIdeal k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (trace_bound_of_entry_bounds : HasTrdeg_1 k V.coordinate_field_of_two_families n)
    (hG : G.IsHomogeneous g) (h_mem_389 : G ∉ V.ideal)
    (h_loc_10724 : ∀ (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      bounded_height_set {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.homogeneous_system_of_integral_extension, (fun i => aeval y (a i)) ∈ insert 0 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.homogeneous_system_of_integral_extension, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.analytic_growth_at_point x D) :
    field_extension_degree_condition_1 k V.coordinate_field_of_two_families n := by
  have := char_zero_of_complex_algebra k
  obtain ⟨Y₀⟩ := h_arg_12706 k V
  obtain ⟨Y, hY⟩ := h_loc_15878 k V.coordinate_field_of_two_families ⟨Y₀⟩
  obtain ⟨C, hC⟩ := h_loc_18719 k V.coordinate_field_of_two_families n Y trace_bound_of_entry_bounds hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, eva_108, h_mem_1423⟩ := h_arg_9613 k V Y C.homogeneous_system_of_integral_extension G g hC hG h_mem_389
  refine h_loc_15756 k V.coordinate_field_of_two_families n Y C (h * aeval a G) hn trace_bound_of_entry_bounds hC eva_108 ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have h_loc_7876 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact h_loc_10724 Y C e e' a b h hclosed he hb ha h_mem_1423 y hy hh h_loc_7876

end SmoothPolynomialExtension

open SmoothPolynomialExtension in
theorem polynomial_family_condition_1 : conclusion_condition := by
  intro h_arg_12706 h_loc_15878 h_loc_18719 h_arg_9613 h_loc_10724 h_loc_15756 k _ _ V n hn trace_bound_of_entry_bounds h_loc_4955
  refine coordinate_field_extension_degree_condition h_arg_12706 h_loc_15878 h_loc_18719 h_arg_9613 h_loc_15756 k V n 0 1 hn trace_bound_of_entry_bounds
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ h_mem_1423 y hy hh _
  refine h_loc_10724 (Y.M + 1) n (V.M + 1) e C {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed h_loc_4955 he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [eval_map_algebra_map_eq_aeval_1]
    exact h_mem_1423 z hz
  · rwa [eval_map_algebra_map_eq_aeval_1]

open SmoothPolynomialExtension in
theorem nonvanishing_condition_holds : nonvanishing_condition := by
  intro h_arg_12706 h_loc_15878 h_loc_18719 h_arg_9613 h_loc_10724 h_loc_15756 k _ _ V n e G hn trace_bound_of_entry_bounds hG h_mem_389 hMod
  refine coordinate_field_extension_degree_condition h_arg_12706 h_loc_15878 h_loc_18719 h_arg_9613 h_loc_15756 k V n e G hn trace_bound_of_entry_bounds hG h_mem_389 ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha h_mem_1423 y hy hh h_loc_7876
  refine h_loc_10724 (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [eval_map_algebra_map_eq_aeval_1]
    exact h_mem_1423 z hz
  · rwa [eval_map_algebra_map_eq_aeval_1]
  · simpa only [eval_map_algebra_map_eq_aeval_1, Set.mem_ofPred_eq] using h_loc_7876

end w_arith.Hyperbolic_1
