module

public import P.CharacterOrder_M51632
public import P.SubgroupCharacterSeriesFormula_M98843
public import P.ExistsGaloisSeriesExtension_M28332
public import P.GammaComplexNeZero_M56779
public import P.GaloisSubgroupFixedField_M64011
public import P.TwoLeAbsNormMaximalIdeal_M24581

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem entire_extension_identity (hH : ideal_character_series_continuation) (hR : dirichlet_series_condition_1) (int_109 : dirichlet_series_condition)
    (h_loc_1282 : com_125.dedekind_zeta_condition_1) (h_loc_14536 : absolute_value_valuation_compatibility_6) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_monic_44 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (subgroup_character_value_1 H ψ 1 + subgroup_character_value_1 H ψ τ) / 2)
    (hb : (b : ℂ) = (subgroup_character_value_1 H ψ 1 - subgroup_character_value_1 H ψ τ) / 2) (Ξ : ℂ → ℂ) (h_loc_23822 : Differentiable ℂ Ξ)
    (h_arg_11043 : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ character_order ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => exists_galois_series_extension hH hR H (ψ ^ j)
  choose automorphic_forms_1 h_le_4490 h_arg_8665 _ using hcont
  have hxi := fun j : ℕ => subgroup_character_series_formula hH hR H (ψ ^ j) (automorphic_forms_1 j) (h_le_4490 j) (h_arg_8665 j) φ τ hτ
  choose eval_tensor_polynomial exists_uniform_bound_of_bounded_displacement haj hbj h_arg_8776 h_arg_13746 h_arg_279 using hxi
  obtain ⟨M', h_loc_19442, iN, parabolic_lie_automorphism_exp_of_nilpotent_ad, hA', hB'⟩ :=
    FieldDifferentials.trivial_character_series_reduction hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨coordinate_values, h_loc_11991, h_loc_15015, lie_bracket_eq_zero_of_ne⟩ := int_109 M'
  have hnz := FieldDifferentials.xi_eq_of_one_lt_re M' (h_loc_1282 M') coordinate_values h_loc_11991 h_loc_15015 lie_bracket_eq_zero_of_ne
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), subgroup_character_value_1 H (ψ ^ j) g =
      subgroup_character_value_1 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => h_loc_14536 _ H ψ g
  have h_mem_2128 : ∑ j ∈ Finset.range (orderOf ψ), character_order (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [character_order]
    · intro j hj hj0
      simp only [character_order, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have h_loc_24232 : ∑ j ∈ Finset.range (orderOf ψ), eval_tensor_polynomial j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), eval_tensor_polynomial j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have h_loc_16756 : ∑ j ∈ Finset.range (orderOf ψ), exists_uniform_bound_of_bounded_displacement j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), exists_uniform_bound_of_bounded_displacement j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have height_bound_prod : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), h_arg_8776 j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have h_loc_8439 : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => h_arg_279 j z h_loc_8439)]
    simp only [h_arg_8665 _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have exh_100 : ∑ j ∈ Finset.range (orderOf ψ), galois_series (subgroup_character_value_1 H (ψ ^ j)) z =
        galois_series (subgroup_character_value_1 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := FiniteModularConfigurations.galois_series_sum (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => subgroup_character_value_1 H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [h_mem_2128, h_loc_24232, h_loc_16756, exh_100, parabolic_lie_automorphism_exp_of_nilpotent_ad z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have has_matrix_derivative_at_ratio : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have h_loc_13041 : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), h_arg_8776 j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => h_arg_13746 j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have h_loc_19712 : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_arg_8776 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    h_loc_13041.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have h_loc_11510 : (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_arg_8776 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = coordinate_values := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_loc_19712.analyticAt z)
      (fun z _ => h_loc_11991.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [lie_bracket_eq_zero_of_ne z hz', height_bound_prod z hz', Complex.cpow_def_of_ne_zero has_matrix_derivative_at_ratio]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), h_arg_8776 j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun h_loc_11510 s]
    simp only [h0, zero_mul]
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ eventually_eq_of_equal_invariants, eventually_eq_of_equal_invariants = 1 % orderOf ψ := ⟨_, rfl⟩
  have h_ne_zero_365 : eventually_eq_of_equal_invariants ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have h_loc_6142 : ψ ^ eventually_eq_of_equal_invariants = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have h_loc_25082 : h_arg_8776 eventually_eq_of_equal_invariants s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs eventually_eq_of_equal_invariants h_ne_zero_365
  have h_loc_14304 : eval_tensor_polynomial eventually_eq_of_equal_invariants = a := by
    have h := haj eventually_eq_of_equal_invariants
    rw [h_loc_6142, ← ha] at h
    exact_mod_cast h
  have h_loc_3933 : exists_uniform_bound_of_bounded_displacement eventually_eq_of_equal_invariants = b := by
    have h := hbj eventually_eq_of_equal_invariants
    rw [h_loc_6142, ← hb] at h
    exact_mod_cast h
  have h_loc_5482 : Ξ = h_arg_8776 eventually_eq_of_equal_invariants := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_loc_23822.analyticAt z)
      (fun z _ => (h_arg_13746 eventually_eq_of_equal_invariants).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [h_arg_11043 z (by linarith), h_arg_279 eventually_eq_of_equal_invariants z (by linarith), h_monic_44 z hz', h_arg_8665 eventually_eq_of_equal_invariants z hz', h_loc_6142, h_loc_14304, h_loc_3933]
  rw [h_loc_5482]
  exact h_loc_25082

end ExtendedRiemannHypothesis_1.ideal_growth_bound
