module
public import P.AlgebraMapSmulTower_M58894
public import P.SpecializePrincipalDivisor_M27300
public import P.ExistsSeparatingIntegralElement_M71573
public import P.ExistsSpecializationPlace_M33194
public import P.OrderAtPlaceEqNegOrderDeriv_M44045

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure NormalizedSectionMembership (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ exists_polynomial_of_independent_ratios F k L x n
  mem : algebraMap K L (h / rat_func_derivation F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem NormalizedSectionMembership.mul {h h' : K} (hh : R.NormalizedSectionMembership F x z m h)
    (hh' : R.NormalizedSectionMembership F x z n h') : R.NormalizedSectionMembership F x z (m + n) (h * h') := by
  refine ⟨mul_mem_degree_filtration hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / rat_func_derivation F x z ^ (m + n) = h / rat_func_derivation F x z ^ m * (h' / rat_func_derivation F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] [IsGalois F k] [CharZero F] in
variable (F) in
theorem SeparatingIntegralElement.transcendental_of_separating (hz : R.SeparatingIntegralElement (algebraMap K L z)) : Transcendental F z :=
  (transcendental_algebra_map_iff k L).1 hz.isSeparating.1

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
theorem SeparatingIntegralElement.derivation_ne_zero_of_separating_element (hx : Transcendental F x) (hz : R.SeparatingIntegralElement (algebraMap K L z)) :
    rat_func_derivation F x z ≠ 0 := by
  intro h0
  have e := map_rat_func_derivation k L hx z
  rw [h0, map_zero] at e
  exact (parameter_iff_derivation_ne_zero (algebra_map_condition_of_transcendental k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
theorem independent_ratio_mem_iff (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / rat_func_derivation F x z ^ n ∈ exists_polynomial_of_independent_ratios F k L z n ↔ h ∈ exists_polynomial_of_independent_ratios F k L x n := by
  rw [symmetric_product_mem_polynomial_space, symmetric_product_mem_polynomial_space, map_div₀, map_pow, map_rat_func_derivation k L hx]
  exact (mem_power_span_iff_change_parameter (algebra_map_condition_of_transcendental k L hx) (algebra_map_condition_of_transcendental k L hz) n _).symm

theorem SeparatingIntegralElement.valuation_derivation_eq (hx : Transcendental F x) (hz : R.SeparatingIntegralElement (algebraMap K L z))
    (hz' : R.SeparatingIntegralElement (algebraMap K L z')) :
    R.induced_real_valuation (algebraMap K L (rat_func_derivation F x z)) = R.induced_real_valuation (algebraMap K L (rat_func_derivation F x z')) := by
  have hX := algebra_map_condition_of_transcendental k L hx
  rw [map_rat_func_derivation k L hx, map_rat_func_derivation k L hx,
    rat_func_derivation_chain_rule hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.valuation_rat_func_derivation_eq_one hz'.mem hz'.residue_valuation_bound, mul_one]

theorem normalized_section_membership_congr (hx : Transcendental F x) (hz : R.SeparatingIntegralElement (algebraMap K L z))
    (hz' : R.SeparatingIntegralElement (algebraMap K L z')) {h : K} :
    R.NormalizedSectionMembership F x z n h ↔ R.NormalizedSectionMembership F x z' n h := by
  have key : algebraMap K L (h / rat_func_derivation F x z ^ n) ∈ R.W ↔ algebraMap K L (h / rat_func_derivation F x z' ^ n) ∈ R.W := by
    simp only [mem_iff_valuation_le_one, map_div₀, map_pow, SeparatingIntegralElement.valuation_derivation_eq hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem ResidueIndependentFamily.normalized_sum_mem_iff {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ exists_polynomial_of_independent_ratios F k L x n)
    (ho : R.ResidueIndependentFamily fun a => algebraMap K L (e a / rat_func_derivation F x z ^ n)) (c : ι → F) :
    R.NormalizedSectionMembership F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / rat_func_derivation F x z ^ n = ∑ a, c a • (e a / rat_func_derivation F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (ResidueIndependentFamily.linear_combination_mem_iff_coeff_mem ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (ResidueIndependentFamily.linear_combination_mem_iff_coeff_mem ho c).2 hc

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] in
theorem ResidueFieldGeneration.exists_residue_independent_ratios (h : R.ResidueFieldGeneration K) (hx : Transcendental F x)
    (hz : R.SeparatingIntegralElement (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (exists_polynomial_of_independent_ratios F k L x n))) F (exists_polynomial_of_independent_ratios F k L x n),
      (R.ResidueIndependentFamily fun a => algebraMap K L ((e a : K) / rat_func_derivation F x z ^ n)) ∧
      ∀ c : Fin (finrank F (exists_polynomial_of_independent_ratios F k L x n)) → F,
        R.NormalizedSectionMembership F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.transcendental_of_separating F
  have hw : rat_func_derivation F x z ^ n ≠ 0 := pow_ne_zero _ (hz.derivation_ne_zero_of_separating_element hx)
  have := finite_dimensional_power_space k L hzt n
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h.exists_residue_independent_basis (exists_polynomial_of_independent_ratios F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = rat_func_derivation F x z ^ n * g := fun g => rfl
  have is_unit_of_matrix_base_change : (exists_polynomial_of_independent_ratios F k L z n).map (φ : K →ₗ[F] K) = exists_polynomial_of_independent_ratios F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← independent_ratio_mem_iff hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / rat_func_derivation F x z ^ n, (independent_ratio_mem_iff hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ is_unit_of_matrix_base_change
  have hr : finrank F (exists_polynomial_of_independent_ratios F k L z n) = finrank F (exists_polynomial_of_independent_ratios F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / rat_func_derivation F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.ResidueIndependentFamily fun a => algebraMap K L ((e a : K) / rat_func_derivation F x z ^ n) := by
    convert lie_bracket_eq_zero_of_ne.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => ResidueIndependentFamily.normalized_sum_mem_iff (fun a => (e a).2) ho c⟩

theorem ResidueFieldGeneration.normalized_section_generation (h : R.ResidueFieldGeneration K) (hx : Transcendental F x)
    (hz : R.SeparatingIntegralElement (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.NormalizedSectionMembership F x z n (e a))
    (hgen : ∀ f, R.NormalizedSectionMembership F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun a => R.exists_surjective_residue_map_1 (algebraMap K L (e a / rat_func_derivation F x z ^ n))) =
      power_span_1 analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 (algebraMap K L z)) n := by
  obtain ⟨sp, commuting_matrix_polynomial_relation⟩ := h.point_transfer_of_ordered_family_iso.exists_specialization_place
  have hzt := hz.transcendental_of_separating F
  have hw : rat_func_derivation F x z ^ n ≠ 0 := pow_ne_zero _ (hz.derivation_ne_zero_of_separating_element hx)
  rw [commuting_matrix_polynomial_relation.specialize_multiple_divisor h.point_transfer_of_ordered_family_iso hz n]
  refine commuting_matrix_polynomial_relation.residue_generation_specialization h (D := (n : ℤ) • relative_derivation_at k (algebraMap K L z))
    (E := exists_polynomial_of_independent_ratios F k L z n) ?_ (image_span_eq_power_span k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := genus_bound_le_derivation_degree hz.isSeparating hn hg
    omega
  · exact (independent_ratio_mem_iff hx hzt).2 (he i).mem_sections
  · intro f hf h_mem_1994
    have hf' : f * rat_func_derivation F x z ^ n ∈ exists_polynomial_of_independent_ratios F k L x n := by
      rw [← independent_ratio_mem_iff hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * rat_func_derivation F x z ^ n / rat_func_derivation F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / rat_func_derivation F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
