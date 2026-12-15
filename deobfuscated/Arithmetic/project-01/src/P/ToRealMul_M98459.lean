import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M14486
import P.ToRealMul_M50828
import P.PolynomialContinuityConditionHolds_M11101
set_option autoImplicit false

namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma to_real_sub (A B : upper_half_plane_relation g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma to_real_mem_derivation_residue {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma derivation_residue_set_mono_1 {𝔩 h_arg_6425 : Lie g} (h : 𝔩 ≤ h_arg_6425) : derivation_residue_set 𝔩 ≤ derivation_residue_set h_arg_6425 :=
  Submodule.span_mono (Set.image_mono h)

private lemma matrix_anticommutator_eq_zero {τ : WittCoordinateLift g} {Y : upper_half_plane_relation g ℝ} : Y ∈ dist_le_of_approximates_linear τ ↔ complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := by
  simp [dist_le_of_approximates_linear]

private lemma commutator_mem_residue_set_1 {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔞) (int_109 : Z ∈ derivation_residue_set 𝔟) : Y * Z - Z * Y ∈ derivation_residue_set 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction int_109 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := to_real_mem_derivation_residue (h a ha b hb)
      rw [to_real_sub, to_real_mul, to_real_mul] at this
      exact this
    | zero => simp
    | add z w _ _ hz hw =>
      convert add_mem hz hw using 1; noncomm_ring
    | smul c z _ hz =>
      convert Submodule.smul_mem _ c hz using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

section Identities
variable {R : Type*} [Ring R]

private lemma commutator_eq_of_sub_commutes {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma add_conjugate_anticommutes {J X : R} (blo_104 : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, blo_104]; simp

private lemma sub_conjugate_commutes {J X : R} (blo_104 : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, blo_104]; simp

private lemma commutator_anticommutes {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma double_commutator_of_anticommute {J Y : R} (blo_104 : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, blo_104, hY]; simp

end Identities

private lemma commutator_mem_generated {𝔩 h_arg_5483 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ)
    (hP : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_5483) {X Y : upper_half_plane_relation g ℝ} (hX : X ∈ derivation_residue_set 𝔩) (hY : Y ∈ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) :
    X * Y - Y * X ∈ derivation_residue_set h_arg_5483 := by
  have blo_104 : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := ((coefficient_norm_estimate g).1 τ hN.1).1
  have h_mem_815 : complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := (lie_trace_nondegenerate g 𝔩 τ hN).1 X hX
  have hp : X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX h_mem_815, matrix_anticommutator_eq_zero.mpr (add_conjugate_anticommutes blo_104)⟩
  have hk : X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := sub_mem hX h_mem_815
  have hY' := Submodule.mem_inf.mp hY
  have h_loc_23163 : (X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) * Y - Y * (X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) ∈ derivation_residue_set h_arg_5483 :=
    hP (Submodule.mem_inf.mpr ⟨((period_coordinate_list_holds g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      matrix_anticommutator_eq_zero.mpr (commutator_anticommutes (sub_conjugate_commutes blo_104) (matrix_anticommutator_eq_zero.mp hY'.2))⟩)
  have measure_bound_1 : (X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) * Y - Y * (X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) ∈ derivation_residue_set h_arg_5483 :=
    ((period_coordinate_list_holds g).2.2 h_arg_5483).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) * Y - Y * (X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ)) +
      ((X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) * Y - Y * (X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ))) := by
    have e2 : ((X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) * Y - Y * (X - complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ)) +
        ((X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) * Y - Y * (X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem h_loc_23163 measure_bound_1)

private lemma mem_real_lie_iff_trace_zero {𝔩 : Lie g} {T : Set (upper_half_plane_relation g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : upper_half_plane_relation g ℝ) :
    Y ∈ derivation_residue_set 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (upper_half_plane_relation g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show derivation_residue_set 𝔩 = real_span_of_rational_matrices {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg real_span_of_rational_matrices e]
  exact (period_coordinate_list_holds g).2.1 T Y

private lemma trace_mul_commutator {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma le_normalizer_of_minimal {𝔩 h_arg_5483 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ)
    (hP : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_5483) (stable_subspace_of_commuting_span : ∀ h_arg_6425 : Lie g, derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_6425 → h_arg_5483 ≤ h_arg_6425) :
    𝔩 ≤ h_arg_5483.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ h_arg_5483 → V ∈ h_arg_5483 → U * V - V * U ∈ h_arg_5483 := fun U V hU hV => by
    simpa [Ring.lie_def] using h_arg_5483.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ h_arg_5483 ∧ A * X - X * A ∈ h_arg_5483}
      add_mem' := fun {X Y} hX hY => ⟨h_arg_5483.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact h_arg_5483.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨h_arg_5483.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨h_arg_5483.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact h_arg_5483.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨h_arg_5483.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact h_arg_5483.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((period_coordinate_list_holds g).1 h_arg_5483.toSubmodule).2
  have hT₀ : ∀ X, X ∈ h_arg_5483 ↔ ∀ B ∈ (T : Set (upper_half_plane_relation g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (upper_half_plane_relation g ℚ) := (T : Set (upper_half_plane_relation g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (upper_half_plane_relation g ℚ))
  have h_iff_55 : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ h_arg_5483 ∧ A * X - X * A ∈ h_arg_5483 ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, trace_mul_commutator]
  have hle : h_arg_5483 ≤ 𝔪 := stable_subspace_of_commuting_span 𝔪 (fun Y hY => by
    rw [mem_real_lie_iff_trace_zero h_iff_55]
    have h_mem_2286 := (mem_real_lie_iff_trace_zero hT₀ Y).mp (hP hY)
    have h_le_7119 := (mem_real_lie_iff_trace_zero hT₀ _).mp (commutator_mem_generated hN hP (to_real_mem_derivation_residue hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨h_mem_2286, fun B hB => ?_⟩
    rw [to_real_sub, to_real_mul, to_real_mul, ← trace_mul_commutator]
    exact h_le_7119 B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma lie_normalizer_and_auxiliary_condition {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) :
    ∃ h_arg_5483 ≤ 𝔩, ultrafilter_bounded h_arg_5483 τ ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_5483 τ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ∧ 𝔩 ≤ h_arg_5483.normalizer := by
  set 𝒮 : Set (Lie g) := {h_arg_6425 | derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_6425}
  have hP : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set (sInf 𝒮) := by
    rw [(exponential_coordinate_list_holds g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have stable_subspace_of_commuting_span : ∀ h_arg_6425 : Lie g, derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_6425 → sInf 𝒮 ≤ h_arg_6425 := fun h_arg_6425 h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := stable_subspace_of_commuting_span 𝔩 inf_le_left
  have hnorm := le_normalizer_of_minimal hN hP stable_subspace_of_commuting_span
  obtain ⟨A₀, h_arg_10892, hA₀⟩ := (lie_trace_nondegenerate g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : lie_subspace_compatible (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [commutator_eq_of_sub_commutes (hA₀ _ (derivation_residue_set_mono_1 hle (to_real_mem_derivation_residue hB))).1]
    refine commutator_mem_residue_set_1 (fun a ha b hb => ?_) h_arg_10892 (to_real_mem_derivation_residue hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun h_arg_6425 h => stable_subspace_of_commuting_span h_arg_6425 (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, derivation_residue_set_mono_1 hle h.2⟩) ?_
  exact ((polynomial_continuity_condition_holds_3 g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma lie_le_of_auxiliary_inclusion {𝔩 h_arg_6425 : Lie g} {τ τ' : WittCoordinateLift g} (hT : ultrafilter_bounded 𝔩 τ) (hN' : lie_subspace_compatible h_arg_6425 τ')
    (hs : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ') : 𝔩 ≤ h_arg_6425 := by
  have hτ : τ ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' := hs (polynomial_continuity_condition_holds_3 g 𝔩 τ hT.1).1
  obtain ⟨h_loc_21775, hws, -⟩ := (polynomial_continuity_condition_holds_3 g h_arg_6425 τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((polynomial_continuity_condition_holds_3 g 𝔩 τ hT.1).2.2.2.1 h_arg_6425 h_loc_21775).1, hws]
  exact hs

private lemma mem_span_commutators {𝔩 : Lie g} {τ : WittCoordinateLift g} (hT : ultrafilter_bounded 𝔩 τ) (A : upper_half_plane_relation g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : upper_half_plane_relation g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have blo_104 : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := ((coefficient_norm_estimate g).1 τ hN.1).1
  obtain ⟨A₀, h_arg_10892, hA₀⟩ := (lie_trace_nondegenerate g 𝔩 τ hN).2.2.2.2.1
  have hP : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set 𝔡 := fun Y hY => by
    obtain ⟨h_arg_3803, h_loc_20638⟩ := Submodule.mem_inf.mp hY
    have h_le_7321 := matrix_anticommutator_eq_zero.mp h_loc_20638
    have int_109 : A₀ * Y - Y * A₀ ∈ derivation_residue_set 𝔩 := ((period_coordinate_list_holds g).2.2 𝔩).2.2.1 _ h_arg_10892 _ h_arg_3803
    have hJY : complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ = A₀ * Y - Y * A₀ := commutator_eq_of_sub_commutes (hA₀ Y h_arg_3803).1
    have h_loc_24945 := commutator_eq_of_sub_commutes (hA₀ _ int_109).1
    rw [← hJY, double_commutator_of_anticommute blo_104 h_le_7321] at h_loc_24945
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← h_loc_24945]; module
    rw [e]
    exact Submodule.smul_mem _ _ (commutator_mem_residue_set_1 hgen h_arg_10892 int_109)
  exact hT.2 𝔡 hP hA

theorem lie_normalizer_reduction_3 : lie_normalizer_reduction_2 := by
  intro g 𝔩 τ
  refine ⟨lie_normalizer_and_auxiliary_condition, fun hT => ⟨fun τ₁ hτ₁ => ?_, mem_span_commutators hT, fun h_arg_6425 τ' hN' hs =>
    lie_le_of_auxiliary_inclusion hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (polynomial_continuity_condition_holds_3 g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨h_arg_1111, hle, hT₁, h_mem_1803, -⟩ := lie_normalizer_and_auxiliary_condition ((polynomial_continuity_condition_holds_3 g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have has_independent_restrictions : 𝔩 ≤ h_arg_1111 := lie_le_of_auxiliary_inclusion hT hT₁.1 (by rw [h_mem_1803, hws])
  rwa [le_antisymm hle has_independent_restrictions] at hT₁

end SiegelGeometry
