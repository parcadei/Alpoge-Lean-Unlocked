import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Complex

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

theorem complex_continuity_condition_1 : reduction_condition_2 := by
  intro h_arg_905 h_loc_22819 h_loc_8485 h_arg_8501 h_arg_7620 h_arg_13041 h_arg_7610 h_arg_1425 k d Q A Ω v hR u₀ h_mem_1062
  obtain ⟨η, L, a, β, h_loc_11894⟩ := h_arg_13041 k (d + 2) u₀ Q.pos
  obtain ⟨-, O', h_loc_12522, hcols⟩ := h_arg_7610 k d Q _ L a β h_loc_11894
  have aev_102 : Continuous fun w : ℂ × GaloisEquivariantPlaneData k (d + 2) => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2 :=
    continuous_iff_continuousAt.2 fun w => ((h_loc_8485 k (d + 2)).1 w (mem_univ _)).continuousAt
  have h_loc_8506 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (η * I)) u₀).RelatedMatrixImages :=
    (((h_loc_8485 k (d + 2)).2 u₀ _).2.2.2.1 h_loc_8506).2.1.2 h_mem_1062
  refine ⟨(fun u => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (η * I)) u) ⁻¹' O', ?_, ?_⟩
  · exact ((aev_102.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds h_loc_12522
  intro x g hx0 h_loc_13692 h_loc_3526
  obtain ⟨γ, hγ, hπ, h_loc_22332⟩ := h_loc_3526
  have h_loc_17325 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact h_loc_17325.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, h_loc_22332, A.principal.inv]
  let H : ℝ × ℝ → Num_100 k (d + 2) := fun p =>
    ⟨GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (η * p.2 * I)) (x p.1).1,
      (((h_loc_8485 k (d + 2)).2 (x p.1).1 _).2.2.2.1 (exp_ne_zero _)).2.2.2 (x p.1).2⟩
  have h_loc_1738 : Continuous H := by
    refine Continuous.subtype_mk (aev_102.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have h_ne_zero_173 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((h_loc_8485 k (d + 2)).2 (x θ).1 1).1
  have h_loc_1217 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → Num_100 k (d + 2) := fun θ => H (θ, 1)
  have h_loc_12108 : Continuous x' := h_loc_1738.comp (Continuous.prodMk continuous_id continuous_const)
  have h_loc_19464 : ∀ θ, (x' θ).1 = GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (η * I)) (x θ).1 := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have h_loc_18055 : path_group_condition A x' g :=
    (h_arg_8501 (Num_100 k (d + 2)) A g).2 H h_loc_1738 h_loc_1217 (h_ne_zero_173 ▸ ⟨γ, hγ, hπ, h_loc_22332⟩)
  have h_le_2045 : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := h_loc_1738.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun h_ne_zero_173 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O' := fun θ => by rw [h_loc_19464]; exact h_loc_13692 θ
  have h_gt_6 : Continuous fun θ => (x' θ).exists_integral_polynomial_simple_root :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp h_loc_12108)) _
  obtain ⟨φ, hφ⟩ := ((h_loc_22819 _ _ Q.R.K Q.R.cocycle).1 _ h_gt_6).1.exists
  rw [(hR.2 x' φ g h_loc_12108 h_le_2045 hφ h_loc_18055).1]
  obtain ⟨col, h_le_99, h_mem_588⟩ := hcols (x' 0) (hmem 0)
  have hfix := h_arg_1425 k (d + 2) Q.R x' L a col φ h_loc_11894.1 h_loc_12108
    (fun θ => ⟨_, ((hcols (x' θ) (hmem θ)).choose_spec).1⟩) h_le_99 hφ
  have h_exists_185 : FiniteGroupBounds.PrescribedLocalFactors φ (Q.ε (x' 0)) (Q.ε (x' 0)) := by
    have h := (h_arg_7620 k d Q).2 x' φ h_loc_12108 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := h_loc_1217 1
    rwa [h2] at h
  refine h_arg_905.flat d (Fin k) (Q.ε (x' 0)) φ col h_exists_185 fun i => ⟨(hfix (col i)).2, ?_⟩
  exact (h_mem_588 (col i) ((h_le_99.2 i).1)).2.2.1 (hnorm (β (col i)))

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
