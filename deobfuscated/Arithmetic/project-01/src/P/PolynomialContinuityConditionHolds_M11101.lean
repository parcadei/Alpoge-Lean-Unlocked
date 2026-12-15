import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M50828
import P.PolynomialContinuity_M27385
import P.PadicLieComparison_M34245
import P.ContinuousPolynomialBoundHolds_M54198
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem place_specialization_of_symplectic_residue {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩) : PlaceSpecialization Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have blo_104 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [blo_104, hT, hA] at hA'
    exact hA'
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold PlaceSpecialization at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem is_closed_lie_residue_set (𝔩 : Lie g) : IsClosed (derivation_residue_set 𝔩 : Set (upper_half_plane_relation g ℝ)) :=
  Submodule.closed_of_finiteDimensional (derivation_residue_set 𝔩)

private theorem analytic_sequence_mem (𝔩 : Lie g) (τ₀ : WittCoordinateLift g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g)
    (hc : τ ∈ closure (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) : τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ₀) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) τ :=
    (((coefficient_norm_estimate g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ₀) '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ derivation_residue_set 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (is_closed_lie_residue_set 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem lie_subspace_compatible_of_mem_2 {𝔩 : Lie g} {τ₀ τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ₀) (hτ : τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) :
    lie_subspace_compatible 𝔩 τ := by
  obtain ⟨-, commuting_matrix_polynomial_relation, hn⟩ := h
  refine ⟨hτ.1, commuting_matrix_polynomial_relation, fun A hA => ?_⟩
  have hb := ((period_coordinate_list_holds g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : complex_of_rooted_direction_system τ * toR A - toR A * complex_of_rooted_direction_system τ = (complex_of_rooted_direction_system τ₀ * toR A - toR A * complex_of_rooted_direction_system τ₀) +
      ((complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ₀) * toR A - toR A * (complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem analytic_family_eq_at_base {𝔩 : Lie g} {τ₀ τ : WittCoordinateLift g} (hτ : τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) :
    analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem eventually_smul_mem_chart {τ₁ : WittCoordinateLift g} (h₁ : τ₁ ∈ exi_130 g) {s : WittCoordinateLift g} (hs : s.IsSymm)
    {U : Set (WittCoordinateLift g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ scaled_ball_mean_le_integral τ₁ ∧ translate_witt_lift τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨h_le_3014, -, h_arg_4728, -, ⟨O, hO, hdisc⟩, -, h_loc_10154⟩ := polynomial_continuity g τ₁ h₁
  have h0 : (0 : WittCoordinateLift g) ∈ scaled_ball_mean_le_integral τ₁ := by
    have := (h_le_3014 τ₁ h₁).1
    rwa [h_arg_4728] at this
  have h_loc_18997 : translate_witt_lift τ₁ 0 = τ₁ := by
    have := (h_le_3014 τ₁ h₁).2
    rwa [h_arg_4728] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have h_loc_3051 : (0 : WittCoordinateLift g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have h_lt_42 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ scaled_ball_mean_le_integral τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds h_loc_3051
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[scaled_ball_mean_le_integral τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_lt_42⟩
    simpa using hc.tendsto 0
  have h_loc_17698 : ∀ᶠ t : ℝ in 𝓝 0, translate_witt_lift τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (h_loc_10154 0 h0).tendsto.comp htend
    rw [h_loc_18997] at hw
    exact hw (hU.mem_nhds hτ₁)
  have exi_115 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ scaled_ball_mean_le_integral τ₁ ∧ translate_witt_lift τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((h_lt_42.and h_loc_17698).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := exi_115.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem analytic_family_subset {𝔩 h_arg_6425 : Lie g} {τ₀ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ₀) (h' : lie_subspace_compatible h_arg_6425 τ₀)
    (hle : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀ ≤ derivation_residue_set h_arg_6425) : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ₀ := by
  intro τ hτ
  have hs := (continuous_polynomial_bound_holds g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((padic_lie_comparison g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((padic_lie_comparison g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice h_arg_6425 τ₀ :=
    (((padic_lie_comparison g τ₀ h'.1).2.2.2 h_arg_6425 h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (continuous_polynomial_bound_holds g h_arg_6425 τ₀ h' τ hτ.1).2 hs'

private theorem siegel_transition_real_smul_1 (τ₀ s : WittCoordinateLift g) (ε : ℝ) : siegel_transition_matrix τ₀ ((ε : ℂ) • s) = ε • siegel_transition_matrix τ₀ s := by
  ext i j
  simp [siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem exists_analytic_point_in_open {𝔩 h_arg_6425 : Lie g} {τ₁ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ₁) (h' : lie_subspace_compatible h_arg_6425 τ₁)
    (hle : ¬ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₁ ≤ derivation_residue_set h_arg_6425) {U : Set (WittCoordinateLift g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₁, τ ∉ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ₁ := by
  obtain ⟨Y, h_mem_1802, h_loc_13118⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨h_le_928, h_loc_20638⟩ := Submodule.mem_inf.1 h_mem_1802
  have h7 := padic_lie_comparison g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_loc_20638 (place_specialization_of_symplectic_residue h.2.1 h_le_928)
  obtain ⟨ε, hε, hd, hU'⟩ := eventually_smul_mem_chart h.1 hsym hU hτ₁
  obtain ⟨h_loc_7532, co_mul_vec_eq_map_of_real_mul_vec, -⟩ := (polynomial_continuity g τ₁ h.1).2.1 _ hd
  have exists_bounded_automorphy_factor_1 : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ h_le_928⟩
  refine ⟨translate_witt_lift τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun combine_arithmetic_bounds => h_loc_13118 ?_⟩
  · refine (continuous_polynomial_bound_holds g 𝔩 τ₁ h _ h_loc_7532).2 ?_
    rw [co_mul_vec_eq_map_of_real_mul_vec]
    exact (slice 𝔩 τ₁).smul_mem _ exists_bounded_automorphy_factor_1
  · have hsl' := (continuous_polynomial_bound_holds g h_arg_6425 τ₁ h' _ h_loc_7532).1 combine_arithmetic_bounds
    rw [co_mul_vec_eq_map_of_real_mul_vec] at hsl'
    have hr := ((((padic_lie_comparison g τ₁ h'.1).2.2.2 h_arg_6425 h').1 _).1 hsl').2
    rw [siegel_transition_real_smul_1, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem finrank_lie_intersection_eq_basis_card (𝔩 : Lie g) : ∃ F : upper_half_plane_relation g ℝ → ℝ, Continuous F ∧
    ∀ τ, lie_subspace_compatible 𝔩 τ → F (complex_of_rooted_direction_system τ) = finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (derivation_residue_set 𝔩)
  set P : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := (derivation_residue_set 𝔩).subtype ∘ₗ (derivation_residue_set 𝔩).projectionOnto q hq with hP
  have h_loc_5735 : ∀ Z, P Z ∈ derivation_residue_set 𝔩 := fun Z => (((derivation_residue_set 𝔩).projectionOnto q hq) Z).2
  have h_mem_1892 : ∀ Z ∈ derivation_residue_set 𝔩, P Z = Z := fun Z int_109 => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, int_109⟩]
  let T : upper_half_plane_relation g ℝ → (upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (upper_half_plane_relation g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : upper_half_plane_relation g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : upper_half_plane_relation g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have blo_104 : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := ((coefficient_norm_estimate g).1 τ hN.1).1
    have h5 := (lie_trace_nondegenerate g 𝔩 τ hN).1
    have h_loc_10773 : LinearMap.IsProj (derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) (T (complex_of_rooted_direction_system τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(derivation_residue_set 𝔩).smul_mem _ ((derivation_residue_set 𝔩).add_mem (h_loc_5735 Z) (h5 _ (h_loc_5735 Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ) = -(W * complex_of_rooted_direction_system τ) := by
          rw [show complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ) = (complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ) * W * complex_of_rooted_direction_system τ by noncomm_ring, blo_104]
          noncomm_ring
        have e2 : complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -(complex_of_rooted_direction_system τ * W) := by
          rw [show complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * W * (complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ) by noncomm_ring, blo_104]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show complex_of_rooted_direction_system τ * W + -(W * complex_of_rooted_direction_system τ) + (W * complex_of_rooted_direction_system τ + -(complex_of_rooted_direction_system τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨map_zeta_ratio, hZ2⟩
        rw [hT, h_mem_1892 Z map_zeta_ratio]
        have int_109 : complex_of_rooted_direction_system τ * Z + Z * complex_of_rooted_direction_system τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have spe_100 : complex_of_rooted_direction_system τ * Z * complex_of_rooted_direction_system τ = Z := by
          have : complex_of_rooted_direction_system τ * Z = -(Z * complex_of_rooted_direction_system τ) := eq_neg_of_add_eq_zero_left int_109
          rw [this, neg_mul, mul_assoc, blo_104]
          simp
        rw [spe_100, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← h_loc_10773.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem endpoints_eq_of_nat_valued_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have mat_110 : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
    intro n m e
    have e' : ((2 * n : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective e'
    omega
  rw [ha, hc]
  rcases lt_trichotomy a c with hlt | heq | hlt
  · have hmem : (a : ℝ) + 1 / 2 ∈ Icc (f 0) (f 1) := by
      rw [ha, hc]
      have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (mat_110 n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (mat_110 n c)

private theorem finrank_lie_intersection_constant {𝔩 : Lie g} {τ₀ τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ₀) (hτ : τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) :
    finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) = finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀) := by
  obtain ⟨F, hF, h_loc_20310⟩ := finrank_lie_intersection_eq_basis_card 𝔩
  obtain ⟨h_le_3014, h_le_5256, h_arg_4728, h_arg_13061, -, -, h_arg_4423⟩ := polynomial_continuity g τ₀ h.1
  have h_loc_9582 := continuous_polynomial_bound_holds g 𝔩 τ₀ h
  have h_mem_2368 : τ ∈ exi_130 g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (h_loc_9582 τ h_mem_2368).1 hτ
  have module_condition_of_valuation_and_aut : s ∈ scaled_ball_mean_le_integral τ₀ := (h_le_3014 τ h_mem_2368).1
  have h0 : (0 : WittCoordinateLift g) ∈ scaled_ball_mean_le_integral τ₀ := by
    rw [← h_arg_4728]
    exact (h_le_3014 τ₀ h.1).1
  have h_mem_1760 : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ scaled_ball_mean_le_integral τ₀ := fun t ht =>
    h_arg_13061.smul_mem_of_zero_mem h0 module_condition_of_valuation_and_aut ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, translate_witt_lift τ₀ (t • s) ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
    intro t ht
    obtain ⟨h_loc_7532, co_mul_vec_eq_map_of_real_mul_vec, -⟩ := h_le_5256 _ (h_mem_1760 t ht)
    refine (h_loc_9582 _ h_loc_7532).2 ?_
    rw [co_mul_vec_eq_map_of_real_mul_vec]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (complex_of_rooted_direction_system (translate_witt_lift τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((coefficient_norm_estimate g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact h_arg_4423.comp (continuous_id.smul continuous_const).continuousOn fun t ht => h_mem_1760 t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (complex_of_rooted_direction_system (translate_witt_lift τ₀ (t • s))) = n := fun t ht =>
    ⟨_, h_loc_20310 _ (lie_subspace_compatible_of_mem_2 h (hws t ht))⟩
  have key := endpoints_eq_of_nat_valued_continuous hf hn
  have e0 : translate_witt_lift τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← h_arg_4728]
    exact (h_le_3014 τ₀ h.1).2
  have e1 : translate_witt_lift τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (h_le_3014 τ h_mem_2368).2
  simp only [e0, e1] at key
  rw [h_loc_20310 τ₀ h, h_loc_20310 τ (lie_subspace_compatible_of_mem_2 h hτ)] at key
  exact_mod_cast key.symm

private theorem exists_open_lift_neighborhood {𝔩 : Lie g} {τ₀ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ₀)
    (𝒳 : Finset (Set (WittCoordinateLift g))) (h_arg_4185 : ∀ X ∈ 𝒳, (∃ h_arg_6425 τ', lie_subspace_compatible h_arg_6425 τ' ∧ X = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ') ∧ ¬ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ X)
    {U : Set (WittCoordinateLift g)} (hU : IsOpen U) (eva_108 : (U ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (WittCoordinateLift g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := eva_108
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨h_arg_6425, τ', hN', rfl⟩, hns⟩ := h_arg_4185 _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, h_arg_12156, h_arg_2230⟩ := eva_108
    have hfind : ∃ τ₂ ∈ U ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, τ₂ ∉ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' := by
      by_cases combine_arithmetic_bounds : τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ'
      · have hN1 := lie_subspace_compatible_of_mem_2 h h_arg_2230
        have h_loc_1546 := lie_subspace_compatible_of_mem_2 hN' combine_arithmetic_bounds
        have e1 := analytic_family_eq_at_base h_arg_2230
        have e2 := analytic_family_eq_at_base combine_arithmetic_bounds
        have hle : ¬ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₁ ≤ derivation_residue_set h_arg_6425 := fun hle => hns (by
          rw [← e1, ← e2]
          exact analytic_family_subset hN1 h_loc_1546 hle)
        obtain ⟨τ₂, ⟨double_le_scaled_pow, polynomial_compatibility_6⟩, hn2⟩ := exists_analytic_point_in_open hN1 h_loc_1546 hle hU h_arg_12156
        rw [e1] at polynomial_compatibility_6
        rw [e2] at hn2
        exact ⟨τ₂, ⟨double_le_scaled_pow, polynomial_compatibility_6⟩, hn2⟩
      · exact ⟨τ₁, ⟨h_arg_12156, h_arg_2230⟩, combine_arithmetic_bounds⟩
    obtain ⟨τ₂, ⟨double_le_scaled_pow, polynomial_compatibility_6⟩, hn2⟩ := hfind
    have nonvanishing_on_closed_ball_of_frequently : τ₂ ∉ closure (analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ') := fun hc => hn2 (analytic_sequence_mem h_arg_6425 τ' polynomial_compatibility_6.1 hc)
    obtain ⟨τ, ⟨h_loc_15684, tau_le⟩, h_ne_zero_165⟩ := ih (fun Y hY => h_arg_4185 Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨double_le_scaled_pow, nonvanishing_on_closed_ball_of_frequently⟩, polynomial_compatibility_6⟩
    refine ⟨τ, ⟨h_loc_15684.1, tau_le⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact h_loc_15684.2 (subset_closure h1)
    · exact h_ne_zero_165 h1

theorem polynomial_continuity_condition_holds_3 : polynomial_continuity_condition_17 := by
  intro g 𝔩 τ₀ h
  have homogeneous_component_eq_self_1 : τ₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨homogeneous_component_eq_self_1, fun τ hτ => ⟨lie_subspace_compatible_of_mem_2 h hτ, analytic_family_eq_at_base hτ, ?_⟩,
    fun τ hτ hc => analytic_sequence_mem 𝔩 τ₀ hτ hc, fun h_arg_6425 h' => ?_, ?_⟩
  · unfold dyadic_quadratic_valuation_bound
    rw [finrank_lie_intersection_constant h hτ]
  · have key : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ₀ ↔ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀ ≤ derivation_residue_set h_arg_6425 := by
      refine ⟨fun hsub => ?_, analytic_family_subset h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := exists_analytic_point_in_open h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀ ≤ derivation_residue_set h_arg_6425 ⊓ dist_le_of_approximates_linear τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (padic_lie_comparison g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (padic_lie_comparison g τ₀ h.1).2.2.2 h_arg_6425 h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun h_le_3771 => Subset.antisymm hsub (analytic_family_subset h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO h_loc_6163 hfin complex_function_pairing hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, h_ne_zero_165⟩ := exists_open_lift_neighborhood h F
      (fun X hX => ⟨complex_function_pairing X hX, hno X hX⟩) hO ⟨τ₀, h_loc_6163, homogeneous_component_eq_self_1⟩
    exact h_ne_zero_165 (hcov hτ)

end SiegelGeometry
