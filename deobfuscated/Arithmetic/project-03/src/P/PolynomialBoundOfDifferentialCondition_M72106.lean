module
public import P.NumberFieldDifferentialCondition_M52630
public import P.DedekindArithmeticOfHeightBound_M15766
public import P.DedekindExtensionCondition_M65650

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

theorem polynomial_bound_of_differential_conditions (h₁ : number_field_differential_condition_3) (h₂ : number_field_differential_condition_5)
    (h₃ : arithmetic_derivation_condition_1) (h₄ : derivation_rank_bound) (h₅ : arithmetic_differential_condition_5)
    (h₆ : number_field_derivative_condition) : differential_approximation_condition :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem measure_bound_of_number_field_estimates
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) (h_loc_18302 : arithmetic_lattice_condition_1)
    (h_loc_622 : period_variable_not_mem_relation_ideal) (h_arg_6934 : primitive_root_embedding_coprime_power) (h_arg_3723 : complex_embeddings_conjugate_by_ring_aut)
    (h_loc_17789 : number_field_polynomial_bound_7) (hTS : level_coefficient_degree_condition) (h_loc_10555 : height_one_factorization_condition)
    (filtered_interpolant : number_field_differential_condition_3) (h_loc_13674 : theta_value_scalar_transport)
    (h_loc_15221 : coordinate_derivation_of_period_compatibility) (hK : arithmetic_differential_condition)
    (h_le_3895 : fourier_bound_condition) (h_loc_16413 : differential_approximation_condition) (h_loc_22327 : differential_height_condition) :
    number_field_differential_condition_17 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := h_le_3236 g
  obtain ⟨M₃, h_loc_4806, h₃⟩ := hIn g
  obtain ⟨M₄, h_loc_2953, h₄⟩ := h_le_1259 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_le_4040 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
    intro h
    have hmem : X (standard_derivation_conditions hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact h_loc_622 g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_loc_22327 M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, h_loc_18213, hcoeff, h_loc_84⟩ := h_le_3895 g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, h_le_2504, -, -, h_loc_3615⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, h_arg_8074⟩, k, hk, galois_compatibility_of_surjective_hom⟩ := h_arg_6934 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_loc_17789 g M hM k hk
  obtain ⟨φ, hφ⟩ := h_arg_3723 L i s
  have h_loc_8490 : φ (complex_level_coefficient M 1) = complex_level_coefficient M k := by
    rw [← h_arg_8074, hφ]
    exact galois_compatibility_of_surjective_hom ζ h_arg_8074
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk h_loc_8490 σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := h_loc_13674 g M L i s φ τ τ' σ (rank_condition_coefficient M k) hφ hiff
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
  have exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ (rank_condition_coefficient M k) :=
    hρ.trans hrel
  have hlo_166 := hconst' y infinite_place_bounds_1 κ₁ h_ne_zero_697 hconst
  have hε : ∀ c, ‖rank_condition_coefficient M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk galois_compatibility_of_surjective_hom σ hσ τ' (κ₁ * φ infinite_place_bounds_1) hτ' exists_det_difference_representation hlo_166
  have hfd : evaluation_field_comparison hM m s τ' σ (rank_condition_coefficient M k) =
      evaluation_field_comparison hM m₀ s τ' σ (rank_condition_coefficient M k) := by
    funext z
    simp only [evaluation_field_comparison, ← h_loc_18213, ← hcoeff]
  have hd : ∀ᵐ z, evaluation_field_comparison hM m s τ' σ (rank_condition_coefficient M k) z =
      (κ₁ * φ infinite_place_bounds_1) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ infinite_place_bounds_1 ≠ 0 :=
    hK g M τ' σ (rank_condition_coefficient M k) (s ∘ y) (κ₁ * φ infinite_place_bounds_1) b₀ hb₀ hε (h_le_2504 τ' hτ') hlo_166
  have hc : (κ₁ * φ infinite_place_bounds_1) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := h_loc_3615 τ hτ L i y ⟨infinite_place_bounds_1, h_ne_zero_697⟩ F ρ hρ s τ' σ (rank_condition_coefficient M k) hτ' hε exists_det_difference_representation
    have has_independent_restrictions := h_loc_10555 g M hM L F ρ s τ' σ (rank_condition_coefficient M k) m _ hτ' hε exists_det_difference_representation hsep hd
    refine lt_of_lt_of_le ?_ has_independent_restrictions
    have dif_105 : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr dif_105).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, rank_condition_coefficient M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have h_loc_1169 := h_loc_15221 g M L i s φ τ τ' σ (rank_condition_coefficient M k) hε0 hφ h_loc_20176 hiff
      (fun p hp hP => h₄ M hM h_le_4040 τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact h_loc_18302 g M hg L i τ hτ P hP d
    have hle := h_loc_16413 g M hM L F ρ s τ' σ (rank_condition_coefficient M k) m _ hτ' hε exists_det_difference_representation hhom h_loc_1169 h_loc_84 hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (filtered_interpolant g τ' M hτ').2)

theorem number_field_differential_of_dedekind_1 (hR : number_field_differential_condition_17) (hH : regular_evaluation_model_constant_is_real) :
    number_field_differential_condition_1 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ h_loc_20176 F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ h_loc_20176 F ρ hρ m hm⟩

end w_arith.AbelianHeights_1
