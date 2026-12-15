import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem valued_field_bound_1 : field_structure_hypothesis := by
  intro b module_condition_of_valuation_and_aut dependent_of_height_axioms hkf hfr trace_bound_of_entry_bounds F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff h_loc_5752 h_loc_3113
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨h_loc_6526, hfin⟩, -⟩ := b.prime_condition F K w O 𝒜 g hO
  have h_loc_24996 : IsFunctionField_1 F K := (((b.algebra_extension_condition F K).1 g).1 hg).1
  let M : ProjectiveImageCriterion := { O := O, F := F, K := K, function := h_loc_24996, exists_curve_derivation_bound := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.adjoin_data M
  let _ := Γ.field
  let _ : Algebra M.extended_coordinate_values Γ.L := Γ.algebra
  obtain ⟨h_mem_2490, φ₀, h_le_5602, h_loc_21260⟩ := b.filtration_compatibility M Γ g hg
  obtain ⟨-, bounded_field_representation_one, -, hconst, -⟩ := b.coordinates_1 M Γ
  have h_loc_2541 : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.extended_coordinate_values Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have matrix_comparison_of_local_data : local_height_condition_on_valuation_subring g w.1 φ₀ := by
    refine ⟨M.extended_coordinate_values, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.exists_theta_mem_mul_with_smul_identity, h_loc_2541,
      h_mem_2490, fun h => h_le_5602 ?_, h_loc_21260⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := dependent_of_height_axioms F K g w O j hO hg ht Γ.V φ₀ matrix_comparison_of_local_data
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : laurent_embedding_bound g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have h_loc_3597 : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (module_condition_of_valuation_and_aut F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨h_arg_4844, hlo_133⟩ := hkf F K g w O j hO hg ht Γ.V φ M.extended_coordinate_values Γ.L Γ.ρ hfoc.1 Γ.exists_theta_mem_mul_with_smul_identity h_loc_2541
  have h_mem_1706 : ∀ f, Field.regular_at_laurent_place j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P eva_108 hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact eva_108 (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.absolute_value_extension_laws F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have h_loc_1300 : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have h_ne_179 : P₀ ≠ ⊤ := by
    obtain ⟨t, h_loc_16547⟩ := ht
    intro h
    have exc_101 : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at h_loc_16547
      exact one_ne_zero h_loc_16547.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => exc_101 (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have eva_108 : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have h_loc_11950 := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul eva_108 exc_101, HahnSeries.order_one, h_loc_16547] at h_loc_11950
    omega
  have hout : DistinguishedValuationData Γ P₀ T (exists_seq_lift_with_algebraic_extension O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨h_loc_1300, h_ne_179⟩
        · exact h_loc_5752 P hP
      inertia_action_of_finite_order := h_loc_3113
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (h_mem_1706 f)))
      tangent_finrank_eq_trdeg_of_adjoin_eq_top := by
        rw [hadj]
        exact (b.valuation_submodule_condition_4 F K h_loc_24996.1 φ.1 h_loc_3597).1.1
      fibre := ⟨exists_seq_lift_with_algebraic_extension M.extended_coordinate_values (Γ.ρ φ), hlo_133.symm, (b.valuation_submodule_condition_4 M.extended_coordinate_values Γ.L bounded_field_representation_one (Γ.ρ φ) h_arg_4844).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, trace_bound_of_entry_bounds M Γ P₀ T _ hout⟩

end w_arith.SmoothCurve_1
