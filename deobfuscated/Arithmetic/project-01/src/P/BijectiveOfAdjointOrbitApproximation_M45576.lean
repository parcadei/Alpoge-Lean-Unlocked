import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.SpanRangeEqTop_M95143

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

namespace dedekind_ideal_inequality_condition

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem bijective_of_adjoint_orbit_approximation (h : Adj_101 Ω) : Function.Bijective (eve_101 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  exact hP ▸ P.bijective

theorem period_map_nsmul (h : Adj_101 Ω) (n : ℕ) (z : V (Fin g)) : eve_101 Ω (n • z) = n • eve_101 Ω z := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  rw [← hP]
  exact map_nsmul P n z

theorem exists_lattice_preimage (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ NondegenerateAdjointRepresentation (Fin g), chain_of_injective_reindexing q = exists_kernel_vector_or_bounded_multiplier l := by
  have e : chain_of_injective_reindexing ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = exists_kernel_vector_or_bounded_multiplier l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier]
  exact ⟨_, IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : ComplexTorusAction g' k' Γ} {X : ComplexTorusAction g k Γ}

theorem polarized_real_map_injective {φ : Hom Y X} (h : φ.PolarizedTorusEmbedding) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end dedekind_ideal_inequality_condition

theorem punctured_disc_mem_at_zero : explicit_inequalities_dedekind_condition → dedekind_ideal_inequality_condition := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ h_loc_11014 hφ hν hsep hab
  classical
  obtain ⟨h_arg_11303, h_loc_15649⟩ := ψ.linear
  obtain ⟨h_arg_6763, h_linIndep_7⟩ := φ.linear
  obtain ⟨h_arg_4154, h_arg_6887⟩ := χ.linear
  have variable_degree_and_coeff_sum_le := dedekind_ideal_inequality_condition.bijective_of_adjoint_orbit_approximation X.exi_130
  have index_scale := dedekind_ideal_inequality_condition.bijective_of_adjoint_orbit_approximation Y.exi_130
  have auxiliary_coefficient_bound := dedekind_ideal_inequality_condition.bijective_of_adjoint_orbit_approximation W.exi_130
  have full : (LinearMap.range φ.exists_bounded_rational_representation).comap ψ.exists_bounded_rational_representation = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.exists_bounded_rational_representation).comap ψ.exists_bounded_rational_representation with h_arg_1752
    have sub : Submodule.span ℝ (chain_of_injective_reindexing '' (U : Set (auxiliary_index_type (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨chain_of_injective_reindexing y, by rw [φ.real_reindex, hy, ψ.real_reindex]⟩)
    have hcx : rational_subspace_condition X.Ω U := by
      intro v wed_100 w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub wed_100))
      obtain ⟨y', hy'⟩ := index_scale.2 (Complex.I • eve_101 Y.Ω y)
      refine dedekind_ideal_inequality_condition.rational_linear_map_compatibility ψ.exists_bounded_rational_representation ψ.real ψ.real_reindex φ.exists_bounded_rational_representation φ.real φ.real_reindex w y' (auxiliary_coefficient_bound.1 ?_)
      rw [h_loc_15649, hw, Matrix.mulVec_smul, ← h_loc_15649, ← hy, h_linIndep_7, h_linIndep_7, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := dedekind_ideal_inequality_condition.rational_linear_extension ψ.exists_bounded_rational_representation ψ.real ψ.real_reindex φ.exists_bounded_rational_representation φ.real
      φ.real_reindex w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - chain_of_injective_reindexing x₀ ∈ Submodule.span ℝ (chain_of_injective_reindexing '' (U : Set (auxiliary_index_type (Fin g)))) := by
      refine dedekind_ideal_inequality_condition.rational_linear_map_compatibility ψ.exists_bounded_rational_representation ψ.real ψ.real_reindex φ.exists_bounded_rational_representation φ.real φ.real_reindex _ (b - chain_of_injective_reindexing y₀) ?_
      have e₁ : chain_of_injective_reindexing (ψ.exists_bounded_rational_representation x₀) = chain_of_injective_reindexing (φ.exists_bounded_rational_representation y₀) + chain_of_injective_reindexing w := by
        rw [← h₀]
        exact (congrArg chain_of_injective_reindexing (add_sub_cancel (φ.exists_bounded_rational_representation y₀) (ψ.exists_bounded_rational_representation x₀))).symm.trans
          (map_add matrix_to_period (φ.exists_bounded_rational_representation y₀) (ψ.exists_bounded_rational_representation x₀ - φ.exists_bounded_rational_representation y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.real_reindex, φ.real_reindex, e₁, hw]
      abel
    obtain ⟨m, hm, h_loc_22077⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, twisted_real_part_cosine_bound, F, hF0, hF, h_mem_816⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr twisted_real_part_cosine_bound F hF ?_)
    rintro _ ⟨j, rfl⟩
    have wed_100 : j • ((k * m) • (ν • a - chain_of_injective_reindexing x₀)) ∈ Submodule.span ℝ (chain_of_injective_reindexing '' (U : Set (auxiliary_index_type (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine h_mem_816 (j • a) _ wed_100 (NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ h_loc_22077) j, ?_⟩)
    have e : chain_of_injective_reindexing (j • (k • (m • x₀))) = j • (k • (m • chain_of_injective_reindexing x₀)) := by
      change matrix_to_period _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have h_exists_74 : ∀ u, ∃ y, φ.exists_bounded_rational_representation y = ψ.exists_bounded_rational_representation u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have h_exists_181 : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range chain_of_injective_reindexing) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := h_exists_74 u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨chain_of_injective_reindexing y, by rw [φ.real_reindex, hy, ψ.real_reindex]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (dedekind_ideal_inequality_condition.span_range_eq_top.ge Submodule.mem_top)))
  have h_inj_146 : Function.Injective h_arg_6763.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := index_scale.2 z
    obtain ⟨y', rfl⟩ := index_scale.2 z'
    simp only [Matrix.mulVecLin_apply, ← h_linIndep_7] at hz
    rw [dedekind_ideal_inequality_condition.polarized_real_map_injective hφ (auxiliary_coefficient_bound.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective h_arg_6763.mulVecLin (LinearMap.ker_eq_bot.2 h_inj_146)
  have h_loc_15447 : ∀ z, LinearMap.toMatrix' P *ᵥ (h_arg_6763 *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * h_arg_11303, k' • (h_arg_4154 * h_arg_6763), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := variable_degree_and_coeff_sum_le.2 v
    obtain ⟨y, hy⟩ := h_exists_181 x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h_loc_15649, ← hy, h_linIndep_7,
      h_loc_15447, ← h_linIndep_7, hy, ← h_arg_6887, h_loc_11014]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.1 hx
    obtain ⟨y, hy⟩ := h_exists_74 u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← h_loc_15649, ψ.real_reindex, ← hy, ← φ.real_reindex, h_linIndep_7, h_loc_15447, hl]
  · intro l
    obtain ⟨q, hq, h_loc_8304⟩ := dedekind_ideal_inequality_condition.exists_lattice_preimage l
    refine ⟨chain_of_injective_reindexing (χ.exists_bounded_rational_representation (φ.exists_bounded_rational_representation (k' • q))),
      NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : chain_of_injective_reindexing (k' • q) = k' • chain_of_injective_reindexing q := map_nsmul matrix_to_period k' q
    rw [← χ.real_reindex, ← φ.real_reindex, e, map_nsmul, map_nsmul, dedekind_ideal_inequality_condition.period_map_nsmul X.exi_130, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← h_loc_8304, ← h_linIndep_7, ← h_arg_6887]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
