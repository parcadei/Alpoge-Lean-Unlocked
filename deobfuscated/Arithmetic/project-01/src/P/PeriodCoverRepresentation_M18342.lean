import P.NumberFieldExtensionConditionHolds_M32347

namespace NumberFieldEmbeddings_1

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix finite_place_sum finite_place_sum.ControlledFiberMap

def independent_sum_residue_weight {p g : ℕ} [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (y : FiniteRelationWitnesses (Fin g) 8 → Alg_100) : Prop :=
  ∀ a b : FiniteRelationWitnesses (Fin g) 8, ∃ b' t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 2 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

theorem exists_maximal_embedding_coordinate {p g : ℕ} [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p} {y : FiniteRelationWitnesses (Fin g) 8 → Alg_100} : independent_sum_residue_weight ι y ↔
    ∀ b : FiniteRelationWitnesses (Fin g) 8, ∃ b', (∃ l, 4 • (field_range_le_of_ratios_generate b' - field_range_le_of_ratios_generate b) = exists_kernel_vector_or_bounded_multiplier l) ∧ y b' ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have mab_100 (b b' : FiniteRelationWitnesses (Fin g) 8) (t) : AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 2 • t ↔ 4 • (field_range_le_of_ratios_generate b' - field_range_le_of_ratios_generate b) = exists_kernel_vector_or_bounded_multiplier t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (mab_100 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (mab_100 b c t).2 q, z, le a⟩

theorem Com_100.period_cover_representation {K : Equ_100} [NumberField K] {A : Eff_100.Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ}
    (F : Com_100 A e g) {Ω} {y : FiniteRelationWitnesses (Fin g) 8 → Alg_100} (k₀ : k ≠ 0) (cover : lattice_matrix_condition F.exp.ker Ω k)
    (rep : is_etale_polynomial_presentation e y (theta_coefficient 8 Ω)) {w : Eff_100.Pad_200 K} (odd : ¬ Eff_100.Isr_100 w 2) :
    Eff_100.iterated_derivative_bound A w ↔ ∀ E : Eff_100.TaggedMatrixPreservation w, independent_sum_residue_weight E.e y ∧ ∀ s : Eff_100.compatible_group_actions K, Eff_100.padic_automorphism_condition E.e 1 s.1 →
      ∀ P : Eff_100.TranslatedThresholdFamily A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_bounds_1, hy⟩ := rep
  simp only [exists_maximal_embedding_coordinate]
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  let j : V (Fin g) →+ BoundedCoefficientFamily (commuting_span_involution_bound A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ eve_101 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := exists_torsion_uniformization_of_periods (A := commuting_span_involution_bound A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_lattice_iff_exists_embedding.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (period_map_eq_mul_vec _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_lattice_iff_exists_embedding.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (period_map_eq_mul_vec _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, N₀, hj⟩ hε
  have point (c : FiniteRelationWitnesses (Fin g) 8) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three c) = field_range_le_of_ratios_generate c := by ext <;> simp [field_range_le_of_ratios_generate, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three]
  have value (c) : κ * e (y c) = X.c * e (X.θ (exists_coordinate_slice_degree_lt_three c)) := (congrFun hy c).symm.trans (point c ▸ X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing (exists_coordinate_slice_degree_lt_three c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_quadratic_slice X.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have mab_100 (c c' : FiniteRelationWitnesses (Fin g) 8) : 4 • (exists_coordinate_slice_degree_lt_three c' - exists_coordinate_slice_degree_lt_three c) ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ ↔ ∃ l, 4 • (field_range_le_of_ratios_generate c' - field_range_le_of_ratios_generate c) = exists_kernel_vector_or_bounded_multiplier l := by
    rw [IntegralPolynomials_4.mem_adjoint_representation_iff, show chain_of_injective_reindexing (4 • (exists_coordinate_slice_degree_lt_three c' - exists_coordinate_slice_degree_lt_three c)) = 4 • (field_range_le_of_ratios_generate c' - field_range_le_of_ratios_generate c) by ext <;> simp [field_range_le_of_ratios_generate, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three]]
  have exists_monic_division_degree_bound (E : Eff_100.TaggedMatrixPreservation w) (m : ℕ) : Eff_100.Isr_100 w m ↔ E.p ∣ m :=
    (TaggedMatrixPreservation.sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : Eff_100.TaggedMatrixPreservation w) := translated_threshold_of_padic_automorphism (ι := E.e) b (fun q => odd ((exists_monic_division_degree_bound E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c => ((h E).1 c).imp fun c' q =>
    ⟨(mab_100 c c').2 q.1, maximal_coordinate_of_proportional _ infinite_place_bounds_1 value q.2⟩⟩ γ f m R fun d => o ((exists_monic_division_degree_bound E m).2 d)⟩
  obtain ⟨four, exists_derivation_value_of_ne_zero⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((exists_monic_division_degree_bound E m).1 d)
  exact ⟨fun c => (exists_derivation_value_of_ne_zero c).imp fun c' q =>
    ⟨(mab_100 c c').1 q.1, maximal_coordinate_of_proportional E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end NumberFieldEmbeddings_1
