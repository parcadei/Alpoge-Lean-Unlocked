module

public import P.AuxiliarySizeBound_M39483

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module RealPolynomialCoordinates

theorem dedekind_arithmetic_bound_1 : dedekind_ideal_condition_8 := by
  intro M₀ h_arg_1317 D ConvexCoordinateChart hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg mem_adjoint_orbit_approximation_1 S hS m hm
  obtain ⟨_, h_loc_10794⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, h_loc_7392⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have h_loc_18780 := h₄ D' d
  obtain ⟨σ, Ω, h_mem_2487, h_loc_20120⟩ := mem_adjoint_orbit_approximation_1
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, exists_weighted_homogeneous_monic_relation, hi, hy, hζ, h_loc_13670, hunr⟩ :=
    h_loc_7392 K A σ Ω S hd rfl h_mem_2487 h_loc_20120 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω h_mem_2487 h_loc_20120 L j i y hi hy h_loc_13670
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.coordinate_field_of_two_families (evaluation_field hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, h_loc_8880⟩ := id h_loc_20120
  have h_loc_20176 := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N h_mem_2487 h_loc_8880 L j i y hi hy h_loc_13670
  have hL := h_loc_10794 M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω h_mem_2487 L i y rfl hy hζ h_loc_20176
    F ρ hρ m' hm'
  have hdisc := h_loc_18780 K L hd exists_weighted_homogeneous_monic_relation S hunr
  have h_le_6417 : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d exists_weighted_homogeneous_monic_relation
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (h_arg_1317 A.dim n M d' : ℝ)
  have h_le_4756 : (h_arg_1317 A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (h_arg_1317 A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_6417))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have h_le_2249 : B * ConvexCoordinateChart D' d ≤ B * |ConvexCoordinateChart D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_mem_588 : 0 ≤ B * |ConvexCoordinateChart D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have h_loc_17422 : B * Real.log |(discr L : ℝ)| + (h_arg_1317 A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |ConvexCoordinateChart D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + ConvexCoordinateChart D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.lang_silverman_constant ≤
      ((k * (B * X + (B * |ConvexCoordinateChart D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 h_loc_17422))
  have hbound := ereal_le_of_nat_mul_le (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |ConvexCoordinateChart D' d| + T ≤ (dedekind_degree_bound_of_functions M₀ h_arg_1317 D ConvexCoordinateChart A.dim n d : ℝ) := by
    unfold dedekind_degree_bound_of_functions
    exact Nat.le_ceil _
  linarith

end w_arith.AbelianHeights_1
