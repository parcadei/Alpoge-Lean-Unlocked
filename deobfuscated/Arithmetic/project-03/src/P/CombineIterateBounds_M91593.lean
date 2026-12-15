module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1

open NumberField IsDedekindDomain Module RealPolynomialCoordinates
open scoped Nat

namespace dedekind_domain_condition_1

theorem affine_model_height_bound_mono {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : AffineFunctionFieldModel L K g} {H H' : ℝ} (h : affine_model_height_bound m H) (le : H ≤ H') : affine_model_height_bound m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem log_degree_bound_bounds (D d : ℕ) :
    0 ≤ arithmetic_degree_constant D d ∧ arithmetic_degree_constant D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold arithmetic_degree_constant
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem combine_iterate_bounds {h B h_arg_13699 X lie_filtration_condition E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * h_arg_13699 + c₁)
    (hΔ : h_arg_13699 ≤ k * X + lie_filtration_condition) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ lie_filtration_condition) (hCE : lie_filtration_condition ≤ E) (hc₁ : 0 ≤ c₁) (h_loc_6340 : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have has_matrix_derivative_at_ratio : d ≠ 0 := by positivity
  have hR : 0 ≤ B * lie_filtration_condition + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * lie_filtration_condition + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * lie_filtration_condition + c₁)) * (d * k) = B * X * k + (B * lie_filtration_condition + c₁) * (d * k) := by
      field_simp
    have h₁ : B * h_arg_13699 ≤ B * (k * X + lie_filtration_condition) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * lie_filtration_condition + c₁ ≤ (B * lie_filtration_condition + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have h_loc_14001 : B * lie_filtration_condition ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end dedekind_domain_condition_1

open dedekind_domain_condition_1 in
public theorem dedekind_domain_criterion_1 : dedekind_domain_condition_1 := by
  intro h_loc_3218 h_loc_2456 h_loc_13319 h_loc_7392 h_loc_3054 hdisc hrel M₁ M₂ C₁ C₂ hθ eval2_smul_of_is_homogeneous n K _ A mem_adjoint_orbit_approximation_1 S hS m hm
  obtain ⟨_, h_loc_10794⟩ := hθ A.dim n
  obtain ⟨_, h_loc_12147⟩ := eval2_smul_of_is_homogeneous A.dim
  obtain ⟨M, h_arg_5284⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← h_arg_5284]; positivity
  have h_loc_9582 : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← h_arg_5284, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← h_arg_5284]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← h_arg_5284]; ring⟩
  obtain ⟨_, h_loc_9611⟩ := h_loc_13319 M hM h_loc_9582 A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, h_mem_2487, h_loc_20120⟩ := id mem_adjoint_orbit_approximation_1
  obtain ⟨L, _, _, _, j, i, y, h_loc_19729, exists_weighted_homogeneous_monic_relation, hi, hy, hζ, h_loc_13670, hunr⟩ :=
    h_loc_9611 K A σ Ω S rfl rfl h_mem_2487 h_loc_20120 hS
  haveI := h_loc_19729
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := h_loc_7392 M hM h_loc_9582 K A σ Ω h_mem_2487 h_loc_20120 L j i y hi hy h_loc_13670
  obtain ⟨m', h_loc_18213, hcoeff, h_loc_1904⟩ :=
    h_loc_3054 A.dim K L A.coordinate_field_of_two_families (evaluation_field hM ρ) ψ hψ m
  have hm' : m'.Regular_1 := fun s => by rw [h_loc_1904]; exact hm _
  have hc : affine_function_field_model_condition_1 m := h_loc_2456 n K A mem_adjoint_orbit_approximation_1 S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    h_loc_3218 A.dim K L A.coordinate_field_of_two_families (evaluation_field hM ρ) ψ m m' hψ h_loc_18213 hcoeff h_loc_1904
  obtain ⟨U, t, u, N, h_loc_8880⟩ := id h_loc_20120
  have hr := hrel M hM h_loc_9582 K A σ Ω U t u N h_mem_2487 h_loc_8880 L j i y hi hy h_loc_13670
  have hst := h_loc_12147 M hM h2 Ω h_mem_2487 L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := h_loc_10794 M hM h1 Ω h_mem_2487 L i y hy
  obtain ⟨D, h_arg_1973⟩ : ∃ D, auxiliary_number_field_degree_bound M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [h_arg_1973] at exists_weighted_homogeneous_monic_relation hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl exists_weighted_homogeneous_monic_relation S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have h_mem_1226 : 0 < finrank ℚ L := Module.finrank_pos
  have h_lt_380 : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have h_loc_9470 : 0 < finrank ℚ K := Module.finrank_pos
  have h_le_986 : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation
  have h_loc_6340 : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_986))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := log_degree_bound_bounds D (finrank ℚ K)
  refine affine_model_height_bound_mono (hdn _ hst) ?_
  simp only [combined_degree_bound_4, h_arg_5284, h_arg_1973]
  push_cast
  exact combine_iterate_bounds hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast h_loc_9470)
    (by exact_mod_cast h_lt_380) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) h_loc_6340

end w_arith.AbelianHeights_1.Neron_1
