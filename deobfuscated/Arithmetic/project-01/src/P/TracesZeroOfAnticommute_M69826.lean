import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M50828
import P.PolynomialContinuity_M27385
import P.PadicLieComparison_M34245
import P.ContinuousPolynomialBoundHolds_M54198
import P.PolynomialContinuityConditionHolds_M11101
import P.DyadicBoundMono_M64650
import P.TraceEqZeroOfAnticommute_M25697
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma limit_eq_zero_of_mul_nonpos {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨congruent_one_pow, hε2⟩, h_le_1798⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg h_le_1798 hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨congruent_one_pow, hε2⟩, h_le_1798⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos h_le_1798 hε2
    linarith

private lemma siegel_transition_real_smul {g : ℕ} (τ₀ s : WittCoordinateLift g) (ε : ℝ) :
    siegel_transition_matrix τ₀ ((ε : ℂ) • s) = ε • siegel_transition_matrix τ₀ s := by
  ext i j
  simp [siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma exists_residue_approximation_1 {g : ℕ} (𝔥 : Lie g) (τ₁ : WittCoordinateLift g) (t : upper_half_plane_relation g ℚ)
    (hN : lie_subspace_compatible 𝔥 τ₁)
    (stable_subspace_of_commuting_span : ∀ᶠ τ in nhdsWithin τ₁ (analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₁), -(toR t * complex_of_rooted_direction_system τ₁).trace ≤ -(toR t * complex_of_rooted_direction_system τ).trace) :
    ∀ Y ∈ derivation_residue_set 𝔥, Y ∈ dist_le_of_approximates_linear τ₁ → PlaceSpecialization Y → (toR t * complex_of_rooted_direction_system τ₁ * Y).trace = 0 := by
  intro Y h_loc_23723 h_loc_20638 h_arg_833
  have hs₁ : τ₁ ∈ exi_130 g := hN.1
  have abv_100 := polynomial_continuity g τ₁ hs₁
  have h7 := padic_lie_comparison g τ₁ hs₁
  have h_loc_9582 := continuous_polynomial_bound_holds g 𝔥 τ₁ hN
  have hcx : ContinuousOn (complex_of_rooted_direction_system (g := g)) (exi_130 g) := (coefficient_norm_estimate g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_loc_20638 h_arg_833
  have h_diff_7 : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ h_loc_23723⟩
  obtain ⟨O, hO, hdisc⟩ := abv_100.2.2.2.2.1
  have h_loc_24341 : co τ₁ τ₁ = 0 := abv_100.2.2.1
  have h_loc_14741 : (0 : WittCoordinateLift g) ∈ scaled_ball_mean_le_integral τ₁ := by
    have := (abv_100.1 τ₁ hs₁).1
    rwa [h_loc_24341] at this
  have h_loc_7947 : translate_witt_lift τ₁ 0 = τ₁ := by
    have := (abv_100.1 τ₁ hs₁).2
    rwa [h_loc_24341] at this
  set p : ℝ → WittCoordinateLift g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have h_loc_4954 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ scaled_ball_mean_le_integral τ₁ := by
    have h_loc_3051 : (0 : WittCoordinateLift g) ∈ O := by
      rw [hdisc] at h_loc_14741
      exact h_loc_14741.1
    have exi_115 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds h_loc_3051)
    filter_upwards [exi_115] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (scaled_ball_mean_le_integral τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, h_loc_4954⟩
  have hγ : Filter.Tendsto (fun ε => translate_witt_lift τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((abv_100.2.2.2.2.2.2 0 h_loc_14741).tendsto).comp exists_ad_nilpotent_eigenvector_of_row_pairings
    rwa [h_loc_7947] at this
  have h_loc_1017 : ∀ᶠ ε in nhds (0 : ℝ), translate_witt_lift τ₁ (p ε) ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₁ := by
    filter_upwards [h_loc_4954] with ε hε
    have hsg := (abv_100.2.1 _ hε).1
    refine (h_loc_9582 _ hsg).2 ?_
    rw [(abv_100.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ h_diff_7
  have h_loc_23219 : ∀ᶠ ε in nhds (0 : ℝ), translate_witt_lift τ₁ (p ε) ∈ exi_130 g := by
    filter_upwards [h_loc_4954] with ε hε
    exact (abv_100.2.1 _ hε).1
  have exi_115 := (tendsto_nhdsWithin_iff.2 ⟨hγ, h_loc_1017⟩).eventually stable_subspace_of_commuting_span
  have blo_104 : Filter.Tendsto (fun ε => complex_of_rooted_direction_system (translate_witt_lift τ₁ (p ε))) (nhds 0) (nhds (complex_of_rooted_direction_system τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, h_loc_23219⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * complex_of_rooted_direction_system τ₁ - complex_of_rooted_direction_system (translate_witt_lift τ₁ (p ε)) * Y)).trace with h_loc_7129
  have hco_100 : Continuous fun M : upper_half_plane_relation g ℝ => (toR t * (Y * complex_of_rooted_direction_system τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * complex_of_rooted_direction_system τ₁ - complex_of_rooted_direction_system τ₁ * Y)).trace)) :=
    (hco_100.tendsto _).comp blo_104
  have hlo_102 : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [h_loc_4954, exi_115] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, siegel_transition_real_smul, hsY] at hc
    set h_loc_8484 := complex_of_rooted_direction_system (translate_witt_lift τ₁ ((ε : ℂ) • s)) with h_arg_597
    have h' : h_loc_8484 + ε • (h_loc_8484 * Y) = complex_of_rooted_direction_system τ₁ + ε • (Y * complex_of_rooted_direction_system τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * h_loc_8484 = toR t * complex_of_rooted_direction_system τ₁ + ε • (toR t * (Y * complex_of_rooted_direction_system τ₁ - h_loc_8484 * Y)) := by
      have : h_loc_8484 = complex_of_rooted_direction_system τ₁ + ε • (Y * complex_of_rooted_direction_system τ₁ - h_loc_8484 * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have trace_bound_of_entry_bounds : (toR t * h_loc_8484).trace = (toR t * complex_of_rooted_direction_system τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * complex_of_rooted_direction_system τ₁).trace ≤ -(toR t * h_loc_8484).trace := hm
    linarith
  have hL := limit_eq_zero_of_mul_nonpos hG hlo_102
  have hanti : complex_of_rooted_direction_system τ₁ * Y + Y * complex_of_rooted_direction_system τ₁ = 0 := by
    simpa [dist_le_of_approximates_linear] using h_loc_20638
  have h_loc_828 : Y * complex_of_rooted_direction_system τ₁ = -(complex_of_rooted_direction_system τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [h_loc_828, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma traces_zero_of_anticommute {g : ℕ} {J M : upper_half_plane_relation g ℝ} (blo_104 : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, blo_104, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma place_specialization_rat_cast {g : ℕ} {A : upper_half_plane_relation g ℚ} (h : PlaceSpecialization A) :
    PlaceSpecialization (A.map (Rat.cast : ℚ → ℝ)) := by
  have blo_104 : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold PlaceSpecialization
  rw [blo_104, ← Matrix.transpose_map]
  exact this

private lemma place_specialization_of_mem_residue_set {g : ℕ} {𝔥 : Lie g} (h : upper_half_plane_condition_1 𝔥) {Y : upper_half_plane_relation g ℝ}
    (hY : Y ∈ derivation_residue_set 𝔥) : PlaceSpecialization Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact place_specialization_rat_cast (h A hA)
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold PlaceSpecialization at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma estimate_mem_derivation_residue {g : ℕ} {𝔥 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔥 τ) {Y : upper_half_plane_relation g ℝ}
    (hY : Y ∈ derivation_residue_set 𝔥) : complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma period_matrix_anticommutes {g : ℕ} {τ : WittCoordinateLift g} {Y : upper_half_plane_relation g ℝ} :
    Y ∈ dist_le_of_approximates_linear τ ↔ complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := by
  simp [dist_le_of_approximates_linear, LinearMap.mem_ker]

private lemma commute_valuation_estimate {g : ℕ} (𝔥 : Lie g) (τ₁ : WittCoordinateLift g) (t : upper_half_plane_relation g ℚ)
    (hN : lie_subspace_compatible 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ derivation_residue_set 𝔥, Y ∈ dist_le_of_approximates_linear τ₁ → PlaceSpecialization Y → (toR t * complex_of_rooted_direction_system τ₁ * Y).trace = 0) :
    complex_of_rooted_direction_system τ₁ * toR t = toR t * complex_of_rooted_direction_system τ₁ := by
  have h_le_2654 : complex_of_rooted_direction_system τ₁ * complex_of_rooted_direction_system τ₁ = -1 := ((coefficient_norm_estimate g).1 τ₁ hN.1).1
  have h1 : complex_of_rooted_direction_system τ₁ * complex_of_rooted_direction_system τ₁ + 1 = 0 := by rw [h_le_2654]; simp
  have h5 := lie_trace_nondegenerate g 𝔥 τ₁ hN
  have hT : toR t ∈ derivation_residue_set 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ dist_le_of_approximates_linear τ₁ ↔ complex_of_rooted_direction_system τ₁ * Z + Z * complex_of_rooted_direction_system τ₁ = 0 := fun Z => period_matrix_anticommutes
  set J := complex_of_rooted_direction_system τ₁ with h_loc_2352
  set T := toR t with h_arg_14208
  set P := T + J * T * J with h_loc_20177
  set K := T - J * T * J with h_loc_10744
  have hP : P ∈ derivation_residue_set 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [h_loc_20177]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have h_loc_11169 : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [h_loc_10744]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with h_loc_22225
  have hQ : Q ∈ derivation_residue_set 𝔥 := estimate_mem_derivation_residue hN hP
  have h_le_6143 : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [h_loc_22225]; noncomm_ring
    rw [h1] at e
    simpa using e
  have h_ne_zero_368 : Q = 0 := by
    refine h5.2.1 Q hQ fun Z int_109 => ?_
    set complex_polynomial_condition_2 := Z + J * Z * J with h_mem_666
    set h_loc_12492 := Z - J * Z * J with h_lt_1098
    have h_mem_1397 : complex_polynomial_condition_2 ∈ derivation_residue_set 𝔥 := add_mem int_109 (h5.1 Z int_109)
    have h_loc_12588 : J * complex_polynomial_condition_2 + complex_polynomial_condition_2 * J = 0 := by
      have e : J * complex_polynomial_condition_2 + complex_polynomial_condition_2 * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [h_mem_666]; noncomm_ring
      rw [h1] at e
      simpa using e
    have h_loc_21139 : J * h_loc_12492 - h_loc_12492 * J = 0 := by
      have e : J * h_loc_12492 - h_loc_12492 * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [h_lt_1098]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc complex_polynomial_condition_2 h_mem_1397 ((hanti complex_polynomial_condition_2).2 h_loc_12588) (place_specialization_of_mem_residue_set hN.2.1 h_mem_1397)
    have h_loc_8918 : (K * J * complex_polynomial_condition_2).trace = 0 := by
      refine traces_zero_of_anticommute h_le_2654 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * complex_polynomial_condition_2) + K * J * complex_polynomial_condition_2 * J = (J * K - K * J) * J * complex_polynomial_condition_2 + K * J * (J * complex_polynomial_condition_2 + complex_polynomial_condition_2 * J) := by
        noncomm_ring
      rw [e, h_loc_11169, h_loc_12588]
      simp
    have h_mem_811 : (Q * h_loc_12492).trace = 0 := by
      refine traces_zero_of_anticommute h_le_2654 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * h_loc_12492) + Q * h_loc_12492 * J = (J * Q + Q * J) * h_loc_12492 - Q * (J * h_loc_12492 - h_loc_12492 * J) := by
        noncomm_ring
      rw [e, h_le_6143, h_loc_21139]
      simp
    have h_loc_12945 : (P * J * complex_polynomial_condition_2).trace = 0 := by
      have e : P * J * complex_polynomial_condition_2 = (2 : ℝ) • (T * J * complex_polynomial_condition_2) - K * J * complex_polynomial_condition_2 := by
        rw [h_loc_20177, h_loc_10744]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', h_loc_8918]
      simp
    have hQp : (Q * complex_polynomial_condition_2).trace = 0 := by
      have e : Q * complex_polynomial_condition_2 = -((2 : ℝ) • (P * J * complex_polynomial_condition_2)) := by
        rw [h_loc_22225, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, h_loc_12945]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * complex_polynomial_condition_2 + Q * h_loc_12492 := by
      rw [h_mem_666, h_lt_1098, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, h_mem_811] at this
    simpa using this
  have hP0 : P = 0 := by
    have h_iff_46 : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [h_loc_22225, two_smul]; noncomm_ring
    rw [h_ne_zero_368, h1, h_iff_46] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [h_loc_20177]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma analytic_condition_of_commute {g : ℕ} (J₀ : upper_half_plane_relation g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ exi_130 g, ∀ t : upper_half_plane_relation g ℚ, PlaceSpecialization t → (complex_of_rooted_direction_system τ₁, toR t) ∈ V →
      complex_of_rooted_direction_system τ₁ * toR t = toR t * complex_of_rooted_direction_system τ₁ → complex_matrix_function_condition τ₁ := by
  let _ : NormedRing (upper_half_plane_relation g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (upper_half_plane_relation g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ h_loc_14065 => ?_⟩
  set J := complex_of_rooted_direction_system τ₁ with h_loc_2352
  set T := toR t with h_arg_14208
  set B := toR A with h_arg_4920
  have h_le_2654 : J * J = -1 := ((coefficient_norm_estimate g).1 τ₁ hτ₁).1
  have h_le_5528 : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, h_loc_14065]
  set P := B + J * B * J with h_loc_20177
  set E := J * (J - T) with h_loc_18443
  have h_loc_10087 : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [h_le_5528]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have h_le_7061 : P * T = T * P := by
    rw [h_loc_20177, add_mul, mul_add, h_le_5528, h_loc_10087]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_loc_20177]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [h_le_2654]; noncomm_ring
      _ = -(P * J) := by rw [h_loc_20177]; noncomm_ring
  have hlo_102 : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [h_loc_18443]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← h_le_7061]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [h_le_2654, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [hlo_102, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have h_mem_1963 : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 h_mem_1963
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_loc_20177]; noncomm_ring
      _ = J * B - B * J := by rw [h_le_2654]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma exists_analytic_sequence_neighborhood {g : ℕ} {𝔥 : Lie g} {τ₀ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔥 τ₀)
    (U : Set (WittCoordinateLift g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (WittCoordinateLift g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (WittCoordinateLift g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (WittCoordinateLift g) := Matrix.normedSpace
  have _ : ProperSpace (WittCoordinateLift g) := FiniteDimensional.proper ℂ (WittCoordinateLift g)
  have hs₀ : τ₀ ∈ exi_130 g := hN.1
  obtain ⟨co_mul_vec_eq_map_of_real_mul_vec, h_arg_539, h_loc_24341, -, ⟨O, hO, hdisc⟩, h_loc_20504, h_arg_705⟩ := polynomial_continuity g τ₀ hs₀
  have h_diff_7 : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ siegel_transition_matrix τ₀ s ∈ derivation_residue_set 𝔥 :=
    ((padic_lie_comparison g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ exi_130 g, τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := continuous_polynomial_bound_holds g 𝔥 τ₀ hN
  have h_loc_14741 : (0 : WittCoordinateLift g) ∈ scaled_ball_mean_le_integral τ₀ := h_loc_24341 ▸ (co_mul_vec_eq_map_of_real_mul_vec τ₀ hs₀).1
  have h_loc_7947 : translate_witt_lift τ₀ 0 = τ₀ := by
    have := (co_mul_vec_eq_map_of_real_mul_vec τ₀ hs₀).2
    rwa [h_loc_24341] at this
  have h_loc_15542 : (0 : WittCoordinateLift g) ∈ O := by
    rw [hdisc] at h_loc_14741
    exact h_loc_14741.1
  obtain ⟨ε₁, hε₁, h_arg_8214⟩ := Metric.isOpen_iff.1 hO 0 h_loc_15542
  have hpre : translate_witt_lift τ₀ ⁻¹' U ∈ nhdsWithin (0 : WittCoordinateLift g) (scaled_ball_mean_le_integral τ₀) :=
    (h_arg_705 0 h_loc_14741).preimage_mem_nhdsWithin (h_loc_7947.symm ▸ hU)
  obtain ⟨ε₂, hε₂, h_arg_1612⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (WittCoordinateLift g) := (slice 𝔥 τ₀ : Set (WittCoordinateLift g)) ∩ Metric.closedBall 0 r with hS
  have h_subset_35 : S ⊆ scaled_ball_mean_le_integral τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨h_arg_8214 ?_, ((h_diff_7 s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (WittCoordinateLift g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have h_loc_20819 : (slice 𝔥 τ₀ : Set (WittCoordinateLift g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have h_loc_7120 : IsCompact ((slice 𝔥 τ₀ : Set (WittCoordinateLift g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨translate_witt_lift τ₀ '' S, translate_witt_lift τ₀ '' ((slice 𝔥 τ₀ : Set (WittCoordinateLift g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (h_arg_705.mono h_subset_35),
    h_loc_7120.image_of_continuousOn (h_arg_705.mono (h_loc_20819.trans h_subset_35)), ?_, ?_,
    Set.image_mono h_loc_20819, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, h_loc_7947⟩
  · rintro ⟨s, hs, hseq⟩
    have module_condition_of_valuation_and_aut := h_subset_35 (h_loc_20819 hs)
    have h1 : co τ₀ (translate_witt_lift τ₀ s) = s := (h_arg_539 s module_condition_of_valuation_and_aut).2.1
    rw [hseq, h_loc_24341] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have module_condition_of_valuation_and_aut := h_subset_35 hs
    obtain ⟨h_loc_7532, hcs, -⟩ := h_arg_539 s module_condition_of_valuation_and_aut
    refine ⟨h_arg_1612 ⟨?_, module_condition_of_valuation_and_aut⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ h_loc_7532, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have module_condition_of_valuation_and_aut := h_subset_35 hs
    obtain ⟨h_loc_7532, hcs, -⟩ := h_arg_539 s module_condition_of_valuation_and_aut
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have h_loc_8932 : ContinuousWithinAt (co τ₀) (exi_130 g) (translate_witt_lift τ₀ s) := h_loc_20504 _ h_loc_7532
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (translate_witt_lift τ₀ s) (exi_130 g) :=
      h_loc_8932.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have h_loc_11548 : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (translate_witt_lift τ₀ s) (analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem h_loc_11548 self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (co_mul_vec_eq_map_of_real_mul_vec τ' hw.1).2⟩

private lemma trace_sub_trace_lt {g : ℕ} (K : Set (WittCoordinateLift g)) (hK : IsCompact K)
    (hKs : K ⊆ exi_130 g) (J₀ : upper_half_plane_relation g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * complex_of_rooted_direction_system τ).trace - (J₀ * complex_of_rooted_direction_system τ).trace| < ε := by
  have hC : IsCompact (complex_of_rooted_direction_system '' K) :=
    hK.image_of_continuousOn ((coefficient_norm_estimate g).2.2.1.mono hKs)
  have hP : ∀ M ∈ complex_of_rooted_direction_system '' K, ∀ᶠ z : upper_half_plane_relation g ℝ × upper_half_plane_relation g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : upper_half_plane_relation g ℝ × upper_half_plane_relation g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (complex_of_rooted_direction_system τ) ⟨τ, hτ, rfl⟩

theorem polynomial_continuity_condition_holds_2 : polynomial_continuity_condition_4 := by
  intro g 𝔥 τ₀ hA
  have h_loc_5274 := (polynomial_continuity_holds g τ₀).2.1 𝔥 hA
  have hN₀ : lie_subspace_compatible 𝔥 τ₀ := h_loc_5274.1
  rw [h_loc_5274.2.1]
  have h_loc_102 := polynomial_continuity_condition_holds_3 g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ exi_130 g := hA.1
  have hcont : ContinuousOn (complex_of_rooted_direction_system (g := g)) (exi_130 g) := (coefficient_norm_estimate g).2.2.1
  have hsq : ∀ τ ∈ exi_130 g, complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := fun τ hτ => ((coefficient_norm_estimate g).1 τ hτ).1
  have h_loc_4960 : -(complex_of_rooted_direction_system τ₀ * complex_of_rooted_direction_system τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, h_loc_15807⟩ := analytic_condition_of_commute (complex_of_rooted_direction_system τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : complex_of_rooted_direction_system ⁻¹' W₁ ∈ nhdsWithin τ₀ (exi_130 g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, h_arg_3798, h_arg_601⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, h_arg_8474, h_arg_14136, hBK, hKU, h_loc_623⟩ :=
    exists_analytic_sequence_neighborhood hN₀ (U ∩ U₁) (Filter.inter_mem hU h_arg_3798)
  have hKs : K ⊆ exi_130 g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : upper_half_plane_relation g ℝ, Continuous fun N : upper_half_plane_relation g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, h_loc_22406⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(complex_of_rooted_direction_system τ₀ * complex_of_rooted_direction_system τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨theta_sign_exponent, h_loc_21296, stable_subspace_of_commuting_span⟩ :=
        hB.exists_isMinOn h ((hf (complex_of_rooted_direction_system τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have eva_108 : theta_sign_exponent ≠ τ₀ := fun h => h_arg_14136 (h ▸ h_loc_21296)
      have hlt := InnerProductRingAction.complex_structure_trace_bound τ₀ theta_sign_exponent hs₀ (hKs (hBK h_loc_21296)) eva_108
      refine ⟨-(complex_of_rooted_direction_system τ₀ * complex_of_rooted_direction_system theta_sign_exponent).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 stable_subspace_of_commuting_span τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := trace_sub_trace_lt K hK hKs (complex_of_rooted_direction_system τ₀) (δ / 2) (by linarith)
  have nonvanishing_on_closed_ball_of_frequently := ((period_coordinate_list_holds g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at nonvanishing_on_closed_ball_of_frequently
  obtain ⟨t', ⟨hle_121, hW₂'⟩, t, ht, rfl⟩ := nonvanishing_on_closed_ball_of_frequently _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, h_mem_718, stable_subspace_of_commuting_span⟩ :=
    hK.exists_isMinOn ⟨τ₀, h_arg_8474⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have h_loc_21585 : ∀ τ ∈ K, -(toR t * complex_of_rooted_direction_system τ₁).trace ≤ -(toR t * complex_of_rooted_direction_system τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 stable_subspace_of_commuting_span τ hτ
  have h_loc_19969 : τ₁ ∉ B := by
    intro hb
    have h1 := h_loc_21585 τ₀ h_arg_8474
    have h2 := abs_lt.1 (hle_121 τ₁ h_mem_718)
    have h3 := abs_lt.1 (hle_121 τ₀ h_arg_8474)
    have h4 := h_loc_22406 τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have h_mem_1803 : τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₀ := (hKU h_mem_718).2
  have hs₁ : τ₁ ∈ exi_130 g := h_mem_1803.1
  obtain ⟨hN₁, h_arg_1569, -⟩ := h_loc_102.2.1 τ₁ h_mem_1803
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (analytic_sequence_of_auxiliary_hypotheses 𝔥 τ₁),
      -(toR t * complex_of_rooted_direction_system τ₁).trace ≤ -(toR t * complex_of_rooted_direction_system τ).trace := by
    rw [h_arg_1569]
    exact Filter.mem_of_superset (h_loc_623 τ₁ ⟨h_mem_718, h_loc_19969⟩) fun τ hτ => h_loc_21585 τ hτ
  have hcomm := commute_valuation_estimate 𝔥 τ₁ t hN₁ ht
    (exists_residue_approximation_1 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU h_mem_718).1.1, h_mem_1803,
    h_loc_15807 τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨h_arg_601 ⟨(hKU h_mem_718).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end SiegelGeometry
