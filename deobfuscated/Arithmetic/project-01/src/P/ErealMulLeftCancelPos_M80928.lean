module
public import P.DedekindExtensionCondition_M18511
public import P.PolynomialBoundOfDifferentialCondition_M72106

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module

private theorem ereal_mul_left_cancel_pos {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem number_field_specialization_bound
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) (h_loc_5254 : aeval_evaluation_coordinates_of_mem_ker)
    (h_arg_6934 : primitive_root_embedding_coprime_power) (h_arg_3723 : complex_embeddings_conjugate_by_ring_aut) (h_loc_17789 : number_field_polynomial_bound_7)
    (hTS : level_coefficient_degree_condition) (h_loc_13674 : theta_value_scalar_transport)
    (h_loc_15221 : coordinate_derivation_of_period_compatibility) : eventual_theta_polynomial_symmetry := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := h_le_3236 g
  obtain ⟨M₃, h_loc_4806, h₃⟩ := hIn g
  obtain ⟨M₄, h_loc_2953, h₄⟩ := h_le_1259 g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have h_le_4040 : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, h_loc_3615⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, h_arg_8074⟩, k, hk, galois_compatibility_of_surjective_hom⟩ := h_arg_6934 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_loc_17789 g M hM k hk
  obtain ⟨φ, hφ⟩ := h_arg_3723 L i s
  have h_loc_8490 : φ (complex_level_coefficient M 1) = complex_level_coefficient M k := by
    rw [← h_arg_8074, hφ]
    exact galois_compatibility_of_surjective_hom ζ h_arg_8074
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk h_loc_8490 σ hσ τ hτ
  obtain ⟨hrel, -⟩ := h_loc_13674 g M L i s φ τ τ' σ (rank_condition_coefficient M k) hφ hiff
  have exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ (rank_condition_coefficient M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖rank_condition_coefficient M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, rank_condition_coefficient M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, rank_condition_coefficient M k, hτ', hε, exists_det_difference_representation, h_loc_5254 g M hM L i τ F ρ hτ hρ,
    h_loc_15221 g M L i s φ τ τ' σ _ hε0 hφ h_loc_20176 hiff (fun p hp hP => h₄ M hM h_le_4040 τ' hτ' p hp hP) F ρ hρ,
    h_loc_3615 τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε exists_det_difference_representation⟩

theorem integral_of_galois_base_change (h_le_8086 : dedekind_field_condition_94) (h_mem_1883 : dedekind_field_domain_condition)
    (derivation_mem_2 : theta_period_matrix_criterion) (h_mem_862 : number_field_differential_condition_1)
    (h_loc_14801 : regular_model_constant_invariance) (h_loc_22129 : integral_model_hypothesis) (h_loc_6413 : affine_model_regularity_of_proportional_forms)
    (h_loc_3740 : theta_field_estimate)
    (h_le_5627 : number_field_dedekind_hypothesis) (hBC : theta_dedekind_condition)
    (h_arg_9910 : integral_coordinate_mem_base_field_range) : dedekind_extension_condition_9 := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, h_mem_2487, h_loc_14065⟩ := hA
  obtain ⟨U, t, u, N, h_loc_8880⟩ := h_loc_14065
  obtain ⟨M₁, hM₁, h₁⟩ := h_mem_862 A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := h_loc_14801 A.dim
  obtain ⟨M₃, h_loc_4806, h₃⟩ := h_loc_22129 A.dim
  obtain ⟨M₄, h_loc_2953, h₄⟩ := h_loc_6413 A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have h_loc_9582 : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have h_le_4040 : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := h_le_8086 _ hM h_loc_9582 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, h_loc_22745, -, hi, hy, hζ, h_loc_20120, -⟩ :=
    hL K A σ Ω S rfl rfl h_mem_2487 ⟨U, t, u, N, h_loc_8880⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_mem_1883 _ hM h_loc_9582 K A σ Ω h_mem_2487 ⟨U, t, u, N, h_loc_8880⟩ L j i y hi hy h_loc_20120
  have h_loc_20176 := derivation_mem_2 _ hM h_loc_9582 K A σ Ω U t u N h_mem_2487 h_loc_8880 L j i y hi hy h_loc_20120
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω h_mem_2487 L i y hy hζ h_loc_20176 F ρ hρ
  have h_loc_17868 := h₃ _ hM d₃ Ω h_mem_2487 L i y hy hζ h_loc_20176 F ρ hρ
  have h_loc_2456 := h₄ _ hM h_le_4040 Ω h_mem_2487 L i y hy hζ h_loc_20176 F ρ hρ
  obtain ⟨m, hm, m', hm', co_mul_vec_eq_map_of_real_mul_vec, hcf, ball_subset_of_local_bounds⟩ :=
    h_loc_3740 A.dim K L A.coordinate_field_of_two_families _ φ hcomp h_loc_17868 h_loc_2456 ⟨m₁, hm₁⟩
      (h_le_5627 A.dim K L A.coordinate_field_of_two_families _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.coordinate_field_of_two_families _ φ hcomp (h_arg_9910 K A) m m' hm hm' co_mul_vec_eq_map_of_real_mul_vec hcf ball_subset_of_local_bounds
  have hu := h₂ _ hM d₂ Ω h_mem_2487 L i y hy hζ h_loc_20176 F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, ereal_mul_left_cancel_pos hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem dedekind_condition_of_integrality_1 (h_le_8086 : dedekind_field_condition_94) (h_mem_1883 : dedekind_field_domain_condition)
    (derivation_mem_2 : theta_period_matrix_criterion) (h_loc_14801 : regular_model_constant_invariance)
    (h_arg_12071 : dedekind_field_extension_condition) (hBC : theta_dedekind_condition)
    (h_arg_9910 : integral_coordinate_mem_base_field_range) : dedekind_ring_condition_3 := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, h_mem_2487, h_loc_14065⟩ := hA
  obtain ⟨U, t, u, N, h_loc_8880⟩ := h_loc_14065
  obtain ⟨M₂, hM₂, h₂⟩ := h_loc_14801 A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have h_loc_9582 : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := h_le_8086 _ hM h_loc_9582 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, h_loc_22745, -, hi, hy, hζ, h_loc_20120, -⟩ :=
    hL K A σ Ω S rfl rfl h_mem_2487 ⟨U, t, u, N, h_loc_8880⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_mem_1883 _ hM h_loc_9582 K A σ Ω h_mem_2487 ⟨U, t, u, N, h_loc_8880⟩ L j i y hi hy h_loc_20120
  have h_loc_20176 := derivation_mem_2 _ hM h_loc_9582 K A σ Ω U t u N h_mem_2487 h_loc_8880 L j i y hi hy h_loc_20120
  obtain ⟨n, co_mul_vec_eq_map_of_real_mul_vec, hcf, ball_subset_of_local_bounds⟩ := h_arg_12071 A.dim K L A.coordinate_field_of_two_families _ φ hcomp m
  obtain ⟨n', h_le_7921, h_loc_22643, h_arg_6893⟩ := h_arg_12071 A.dim K L A.coordinate_field_of_two_families _ φ hcomp m'
  have hn : AffineFunctionFieldModel.Regular_1 n := fun s => by rw [ball_subset_of_local_bounds s]; exact hm _
  have hn' : AffineFunctionFieldModel.Regular_1 n' := fun s => by rw [h_arg_6893 s]; exact hm' _
  have hh := hBC A.dim K L A.coordinate_field_of_two_families _ φ hcomp (h_arg_9910 K A) m n hm hn co_mul_vec_eq_map_of_real_mul_vec hcf ball_subset_of_local_bounds
  have hh' := hBC A.dim K L A.coordinate_field_of_two_families _ φ hcomp (h_arg_9910 K A) m' n' hm' hn' h_le_7921 h_loc_22643 h_arg_6893
  have hu := h₂ _ hM d₂ Ω h_mem_2487 L i y hy hζ h_loc_20176 F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact ereal_mul_left_cancel_pos hk (by rw [← hh, ← hh', hu])

end w_arith.AbelianHeights_1
