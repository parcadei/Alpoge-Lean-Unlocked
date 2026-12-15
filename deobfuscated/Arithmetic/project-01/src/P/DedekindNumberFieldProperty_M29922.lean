module
public import P.DedekindExtensionCondition_M18511
import P.PolynomialEvaluationMul_M12768
import P.DifferentiableThetaValue_M59562
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory MvPolynomial Filter Topology PeriodMatrixEmbeddings

theorem dedekind_number_field_property_3 : ideal_norm_condition_38 := by
  intro hshift h_loc_2777 g M hM L _ F _ _ ρ s τ σ ε m hlo_168 h_loc_84
  obtain ⟨hτ, hε, exists_det_difference_representation, log_height_rat_cast_le_1, himage, hsep⟩ := hlo_168
  have h_loc_24386 := evaluation_coordinate_ne_zero hM exists_det_difference_representation hε m
  set arithmetic_parameter_bound_3 : F := ((m.coeff : evaluation_field hM ρ) : F) with h_inj_66
  set modular_invariant_identity : Fin g → F := fun j => ((m.coord j : evaluation_field hM ρ) : F) with hxF
  set U := theta_specialization_locus s τ σ ε ρ arithmetic_parameter_bound_3 ∩ ⋂ j, theta_specialization_locus s τ σ ε ρ (modular_invariant_identity j) with hU
  set prepend_coordinate_pair : (Fin g → ℂ) → Fin g → ℂ := fun u j => transformed_theta_value s τ σ ε ρ (modular_invariant_identity j) u with h_loc_16121
  set H := transformed_theta_value s τ σ ε ρ arithmetic_parameter_bound_3 with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (Der_100 g M) L ×
      MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : evaluation_field hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_loc_84.2 (r : evaluation_field hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have h_loc_12411 : ∀ r : m.ring,
      ∀ᵐ u, u ∈ theta_specialization_locus s τ σ ε ρ ((r : evaluation_field hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have h_mem_1673 : DifferentiableOn ℂ prepend_coordinate_pair U := differentiableOn_pi.2 fun j u hu =>
    (differentiable_at_transformed_theta_value hτ exists_det_difference_representation (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, prepend_coordinate_pair, H, ?_, ?_, h_mem_1673, ?_, ?_, ?_, ?_⟩
  · exact (is_open_theta_specialization_locus hτ _).inter (isOpen_iInter_of_finite fun j => is_open_theta_specialization_locus hτ _)
  · have h_mem_2141 : ∀ᵐ u, u ∈ U := by
      filter_upwards [h_loc_12411 m.coeff, ae_all_iff.2 fun j => h_loc_12411 (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 h_mem_2141)
  · exact fun u hu => (differentiable_at_transformed_theta_value hτ exists_det_difference_representation hu.1).differentiableWithinAt
  · obtain ⟨ApproximateQuadraticForm, hQf, hf⟩ := exists_polynomial_of_fraction hτ exists_det_difference_representation (hrep m.coeff)
    choose h_loc_10924 hQx hx using fun j => exists_polynomial_of_fraction hτ exists_det_difference_representation (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [evaluation_field_comparison, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose h_arg_10086 h_mem_1873 h_mem_55 using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      evaluation_image_transfer hM hτ hshift h_loc_2777 exists_det_difference_representation log_height_rat_cast_le_1 himage h_loc_84 h_loc_24386 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ period_neighborhood τ M ∧ prepend_coordinate_pair u = z} := fun φ =>
      ⟨h_arg_10086 φ, ⟨⟨(h_mem_55 φ m.coeff).1, Set.mem_iInter.2 fun j => (h_mem_55 φ (m.coord j)).1⟩, h_mem_1873 φ⟩,
        funext fun j => (h_mem_55 φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : h_arg_10086 φ₁ = h_arg_10086 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(h_mem_55 φ₁ r).2, (h_mem_55 φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(h_mem_55 φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.algebra_map_compatibility
    have hgen : ∀ k : (T : Set (evaluation_field hM ρ)),
        ∃ Q : MvPolynomial (Der_100 g M) L,
          (∀ᵐ u, twisted_theta_evaluation s τ σ ε Q u ≠ 0) ∧ ∀ u, twisted_theta_evaluation s τ σ ε Q u ≠ 0 →
            u ∈ theta_specialization_locus s τ σ ε ρ ((k : evaluation_field hM ρ) : F) := by
      intro k
      have hk : (k : evaluation_field hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_loc_84.2 k hk
      exact ⟨B, siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ h_loc_16921 using hgen
    choose R hR h_loc_15205 using fun c : Der_100 g M =>
      exists_polynomial_of_fraction (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (standard_derivation_conditions hM)))
        hτ exists_det_difference_representation ⟨(X c, X (standard_derivation_conditions hM)), h_loc_24386, rfl⟩
    obtain ⟨Z, int_109, h_arg_8671⟩ := hsep
    have h_ne_zero_1123 : ∀ᵐ u, (∀ k, twisted_theta_evaluation s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, twisted_theta_evaluation s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, twisted_theta_evaluation s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, twisted_theta_evaluation s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have h_loc_19416 : volume N = 0 := measure_union_null (ae_iff.1 h_ne_zero_1123) int_109
    have hlo_168 : ∀ u ∉ N, (∀ k, twisted_theta_evaluation s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, twisted_theta_evaluation s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ theta_specialization_locus s τ σ ε ρ ((r : evaluation_field hM ρ) : F) := by
      intro u hu r
      have hr : (r : evaluation_field hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact mem_theta_specialization_of_adjoin exists_det_difference_representation (fun k hk => h_loc_16921 ⟨k, hk⟩ u ((hlo_168 u hu).1 ⟨k, hk⟩))
        hr
    have h_loc_2541 : volume (prepend_coordinate_pair '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((h_mem_1673.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left h_loc_19416)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_loc_2541] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ period_neighborhood τ M ∧ prepend_coordinate_pair u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ period_neighborhood τ M ∧ prepend_coordinate_pair u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨theta_evaluation_hom exists_det_difference_representation m u.1 (hreg u.1 (hnot u)),
        specialization_comp_algebra_map exists_det_difference_representation m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ finite_index_system_data h
      have hφ := congrArg Subtype.val h
      by_contra eva_108
      have hne' : u₁.1 ≠ finite_index_system_data.1 := fun h' => eva_108 (Subtype.ext h')
      obtain ⟨c, hc⟩ := h_arg_8671 u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        finite_index_system_data.1 ⟨finite_index_system_data.2.1.2, fun h' => hnot finite_index_system_data (Or.inr h')⟩ hne'
      apply hc
      rw [(h_loc_15205 c u₁.1 ((hlo_168 u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (h_loc_15205 c finite_index_system_data.1 ((hlo_168 finite_index_system_data.1 (hnot finite_index_system_data)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨evaluation_coordinate hM ρ c, h_loc_84.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end w_arith.AbelianHeights_1
