module
public import P.ComplexLatticeVector_M94780

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma is_hermitian_im_add_transpose (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma eventually_add_smul_mem_period_set {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ period_matrix_set g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ period_matrix_set g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have h_loc_13737 : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((h_loc_13737.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      ∀ᶠ p : ℂ × (Fin g → ℝ) in 𝓝 ((0 : ℂ), x), 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < x ⬝ᵥ (A 0 *ᵥ x) := by
      have := (show ((τ + τᵀ).map Complex.im).PosDef from hτ).dotProduct_mulVec_pos hx0
      simpa [hA] using this
    exact (isOpen_lt continuous_const hQ).mem_nhds h0
  have szp_100 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [szp_100] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (is_hermitian_im_add_transpose _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem continuous_polynomial_differentiability : continuous_differential_condition_9 := by
  intro h_loc_1609 h_loc_1631 h_arg_1949 g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => theta_value_at_level M τ c) = fun τ => period_polynomial_value M 1 τ c :=
      funext fun τ => (h_loc_1631 g M τ c).1
    rw [hconst]
    exact ⟨(h_loc_1609 g M 1 c).1, (h_loc_1609 g M 1 c).2.1⟩
  · let F : Option (upper_triangular_indices g) × Option (upper_triangular_indices g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (period_polynomial_value M 1 τ (f st.1))
        fun p => period_polynomial_value M (X p.1.1 * X p.1.2) τ (f st.1)
    have h_loc_5662 : ∀ st, matrix_function_regularity (F st) ∧ ContinuousOn (F st) (period_matrix_set g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(h_loc_1609 g M 1 (f s)).1, (h_loc_1609 g M 1 (f s)).2.1⟩
      · exact ⟨(h_loc_1609 g M _ (f s)).1, (h_loc_1609 g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := h_arg_1949 g _ F h_loc_5662 (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ period_matrix_set g,
        derivation_divergence M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, derivation_divergence]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (h_loc_1631 g M τ (f s)).1]
      · simp [F, mvPolynomialX, (h_loc_1631 g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [eventually_add_smul_mem_period_set hτ D] with t ht using heq _ ht

end w_arith.AbelianHeights_1
