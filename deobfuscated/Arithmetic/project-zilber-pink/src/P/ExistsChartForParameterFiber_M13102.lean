import P.ReduceMatrixMul_M04160

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField

theorem exists_chart_for_parameter_fiber {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, exists_intermediate_field_with_indep_generators, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem coordinate_neighborhood_of_valuation : coordinate_neighborhood_of_height_and_valuation := by
  intro uniform_points_of_local_bounds_2 fr blo_104 hH D C ζ z m₀ operator_relations_of_anticommutation
  classical
  obtain ⟨a, a0, ho, fx, exists_bounded_conjugate_fields⟩ := zeta z.1
  obtain ⟨c, cl⟩ := exists_uniform_arithmetic_bound_1 (m₀ := m₀) uniform_points_of_local_bounds_2 fr blo_104 hH z operator_relations_of_anticommutation (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (ExtendedLieSubalgebraData (C.r 3) Empty) = m at cl
  have pa := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.mul (.const a)
  obtain ⟨d, hd⟩ := (((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3)).mul ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hQ => ?_⟩
  have := combine_arithmetic_bounds.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, rational_box_approximation_of_definable_1, r⟩ := exists_bounded_conjugate_fields k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (LatticeSpanningWitness.lattice_spanning_witness_of_partition (W := SubspaceDivisorData C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => sum_log_prime_divisors_le a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => LatticeSpanningWitness.lattice_spanning_card_mul
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        has_maximal_galois_displacement ζ (exists_intermediate_field_with_indep_generators (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .tendsto_of_flat_valuation_transfer
      (cl y k k₁ η U N v _ _ _ _ t B combine_arithmetic_bounds hs le rational_box_approximation_of_definable_1 eventually_det_norm_controls_sum hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := SubspaceDivisorData C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, reduction_of_canonical_height_hypotheses, g⟩ := hQ p (h p b).1
    obtain ⟨σ, successor_submodule_condition, x, exp_ad_of_small_fixed_vector, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := exists_chart_for_parameter_fiber C combine_arithmetic_bounds.1 O
    have f := fx O σ (valuation_nat_cast_eq_one_of_not_dvd O vp pp (h p b).2) successor_submodule_condition
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact reduction_of_canonical_height_hypotheses.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, homogeneous_relation_matrix⟩ := Finite.exists_max fun c => O.valuation (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c - σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, successor_submodule_condition, f, fun _ => rfl, fun e => mv ?_, un, mem, homogeneous_relation_matrix⟩
    have q : ∀ c, σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := fun c => by
      have := homogeneous_relation_matrix c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : Equ_100 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨combine_arithmetic_bounds.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨combine_arithmetic_bounds.2.2.1, lift_intertwining_and_commutation z f⟩, fun i j => ⟨combine_arithmetic_bounds.2.2.2 i j, ?_⟩⟩ exp_ad_of_small_fixed_vector).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end finite_scale_index.H.U
