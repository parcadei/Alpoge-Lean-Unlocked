import P.ExistsBoundedConjugateFields_M54791
import P.CoefficientPropertyOfFiniteExpansion_M67008

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.block_matrix_data
open finite_scale_index.weighted_degree_sequence_condition.IntegralPlaces Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem submodule_is_closed (u : IntegralExtensions.bounded_lattice_pairs_of_mem p) : @IsClosed (SeparatingPolynomialData u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, evr_100, blm_100⟩ := u.tendsto_of_completion_fixed x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := SeparatingPolynomialData u)).2 evr_100)
  rw [e]
  exact blm_100 hx
theorem exists_approximate_prime_power {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, exi_122, evr_100⟩ := res t t1
  have blm_100 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact functional_sub_le_of_replacement t1 evr_100.le
  refine ⟨b, exi_122, blm_100, lt_of_le_of_lt ?_ evr_100⟩
  simpa using differential_family_estimate (Finset.range p) (fun _ => t) (norm_nonneg _) blm_100 fun _ => ⟨t1, le_rfl⟩
theorem frobenius_surjective_mod_prime (u : IntegralExtensions.bounded_lattice_pairs_of_mem p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, exi_122, evr_100, blm_100⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := exists_approximate_prime_power (C := SeparatingPolynomialData u) u.derivation_of_leibniz_1.2 a1
  have m := sub_mem a0 (pow_mem exi_122 p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨exi_122, evr_100⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.derivation_of_leibniz_1.1 _ m blm_100
theorem prime_integral_valuation_criterion {u : IntegralExtensions.bounded_lattice_pairs_of_mem p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : IntegralExtensions.InvariantTensorStabilizer} (h : σ ∈ extended_automorphy_subgroup u e t) (c : IntegralExtensions.padic_unit_stabilizer_condition (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (root_unity_pow_approx_one j a z).symm]

theorem mem_of_fixed_evaluations : integer_polynomial_root_and_separation_bounds := fun p hp u e t O _ analytic_at_orbit_coordinates definable_coordinate_bounds u' s b r exists_bounded_specializations ht r1 st h hG hχ mv => by
  obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ := coefficient_property_of_finite_expansion (C := SeparatingPolynomialData u') hp.1 (valuation_eval_var_lt_one u') (frobenius_surjective_mod_prime u) e t definable_coordinate_bounds.1 definable_coordinate_bounds.2 s u'.K (submodule_is_closed u')
    (fun a ha x => (u'.derivation_of_leibniz_1.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (exists_bounded_specializations f).1, (exists_bounded_specializations f).2⟩) ht analytic_at_orbit_coordinates.alg b r1 h
    (prime_integral_valuation_criterion hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (analytic_at_orbit_coordinates.int y).2 mixed_anticommutator_eq_scaled_delta, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (prime_integral_valuation_criterion a c z) (d z)) frame_residual, y2⟩
theorem minpoly_separable_of_commute : analytic_differential_of_polynomial_conditions := fun _ _ _ => mem_of_fixed_evaluations

end finite_scale_index.PadicIntertwinerCompatibility.block_matrix_data
