import P.AnalyticLocalSection_M94713
import P.ExistsUniformValuationBoundOfIsAlgebra_M18453
set_option autoImplicit false

theorem ProjectiveVarieties_1.projective_analytic_coordinate_condition : ProjectiveVarieties_1.analytic_section_coordinate_condition := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => ProjectiveVarieties_1.root_pairing_trichotomy_2.exists_prime_le_of_derivative_det_not_mem h) Ideal.le_comap_map, le_antisymm (fun g h => ProjectiveVarieties_1.root_pairing_trichotomy_2.adjoin_generator_comparison fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => ProjectiveVarieties_1.root_pairing_trichotomy_2.weighted_derivative_sequence p (g i), fun i => ProjectiveVarieties_1.root_pairing_trichotomy_2.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties_1.root_pairing_trichotomy_2.exists_bounded_conjugate_cocharacter, ProjectiveVarieties_1.root_pairing_trichotomy_2.exists_uniform_valuation_bound_of_is_algebraic]
    exact ProjectiveVarieties_1.root_pairing_trichotomy_2.pow_mul_mem_of_span_mul_le p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties_1.root_pairing_trichotomy_2.exists_uniform_valuation_bound_of_is_algebraic (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [ProjectiveVarieties_1.root_pairing_trichotomy_2.exists_injective_matrix_extension, ProjectiveVarieties_1.root_pairing_trichotomy_2.exists_bounded_conjugate_cocharacter] using ProjectiveVarieties_1.root_pairing_trichotomy_2.pow_mul_mem_of_span_mul_le p (h j)
