import P.CoprimeAnnihilatorsForceZero_M32588
import P.ThetaValueTable_M75688
import P.PeriodMapEqMulVec_M96398

namespace NumberFieldEmbeddings_1

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix finite_place_sum finite_place_sum.ControlledFiberMap

theorem maximal_coordinate_of_proportional {I : Type} {p : ℕ} [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) {e : Alg_100 →+* ℂ} {c c' : ℂ}
    {y y' : I → Alg_100} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem exists_nonzero_lattice_coordinate {n g : ℕ} {y : FiniteRelationWitnesses (Fin g) 8 → Alg_100} : algebraic_label_condition_1 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : Alg_100 →+* PadicAlgCl p), n < p → ∀ b : FiniteRelationWitnesses (Fin g) 8, ∃ b', (∃ l, 4 • (field_range_le_of_ratios_generate b' - field_range_le_of_ratios_generate b) = exists_kernel_vector_or_bounded_multiplier l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have mab_100 (b b' : FiniteRelationWitnesses (Fin g) 8) (t) : AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 2 • t ↔ 4 • (field_range_le_of_ratios_generate b' - field_range_le_of_ratios_generate b) = exists_kernel_vector_or_bounded_multiplier t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (mab_100 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (mab_100 b c t).2 q⟩, rfl⟩, z, le a⟩

theorem number_field_extension_condition_holds_15 : number_field_extension_condition_59 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, infinite_place_bounds_1, hy⟩
  rw [exists_nonzero_lattice_coordinate]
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
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (lt : n < p) :=
      (translated_threshold_of_padic_automorphism (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : TaggedMatrixPreservation (Int_102.pol_102 (ι.comp (algebraMap K Alg_100))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(mab_100 c c').1 q.1, maximal_coordinate_of_proportional ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : TaggedMatrixPreservation w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.sub_is_relative_derivation_iff _).1 ((TaggedMatrixPreservation.sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (translated_threshold_of_padic_automorphism (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(mab_100 c c').2 q.1, maximal_coordinate_of_proportional _ infinite_place_bounds_1 value q.2⟩⟩ γ f m R
      fun d => o ((D.sub_is_relative_derivation_iff _).2 (Int.natCast_dvd_natCast.2 d))

end NumberFieldEmbeddings_1
