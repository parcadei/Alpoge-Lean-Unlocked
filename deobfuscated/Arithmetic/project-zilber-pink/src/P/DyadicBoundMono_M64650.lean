import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M14486
import P.ToRealMul_M50828
import P.PadicLieComparison_M34245
import P.PolynomialContinuityConditionHolds_M11101
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma real_cast_mem_residue_set {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (hA : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma derivation_residue_set_mono {𝔩 h_arg_6425 : Lie g} (h : 𝔩 ≤ h_arg_6425) : derivation_residue_set 𝔩 ≤ derivation_residue_set h_arg_6425 :=
  Submodule.span_mono (Set.image_mono h)

private lemma derivation_residue_set_inf (𝔞 𝔟 : Lie g) : derivation_residue_set (𝔞 ⊓ 𝔟) = derivation_residue_set 𝔞 ⊓ derivation_residue_set 𝔟 := by
  have h := (exponential_coordinate_list_holds g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma derivation_residue_bot : derivation_residue_set (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma le_of_derivation_residue_le {𝔞 𝔟 : Lie g} (h : derivation_residue_set 𝔞 ≤ derivation_residue_set 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((period_coordinate_list_holds g).2.2 𝔟).2.1 A).1 (h (real_cast_mem_residue_set hA))

private lemma place_specialization_of_mem_residue_set {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩) :
    PlaceSpecialization Y := by
  obtain ⟨𝔰, h_arg_11876, h_arg_3742⟩ := (exponential_coordinate_list_holds g).2.1
  exact (h_arg_3742 Y).1 (derivation_residue_set_mono (fun A hA => (h_arg_11876 A).2 (h A hA)) hY)

private lemma upper_half_plane_condition_of_specialization {𝔩 : Lie g} (h : ∀ Y ∈ derivation_residue_set 𝔩, PlaceSpecialization Y) : upper_half_plane_condition_1 𝔩 := by
  obtain ⟨𝔰, h_arg_11876, h_arg_3742⟩ := (exponential_coordinate_list_holds g).2.1
  intro A hA
  exact (h_arg_11876 A).1 ((((period_coordinate_list_holds g).2.2 𝔰).2.1 A).1 ((h_arg_3742 _).2 (h _ (real_cast_mem_residue_set hA))))

private lemma period_matrix_anticommutes {τ : WittCoordinateLift g} {Y : upper_half_plane_relation g ℝ} : Y ∈ dist_le_of_approximates_linear τ ↔ complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := by
  simp [dist_le_of_approximates_linear, LinearMap.mem_ker]

private lemma mem_specialization_iff_residue {𝔥 : Lie g} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    τ ∈ exists_uniform_specialization_bounds 𝔥 ↔ complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥 := by
  have h := ((coefficient_norm_estimate g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, blo_104, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, complex_of_rooted_direction_system τ, hc, (h _).2 rfl⟩

private lemma lie_compatible_of_small_range_1 {𝔥 : Lie g} {τ : WittCoordinateLift g} (h : SmallRangeSequence 𝔥 τ) : lie_subspace_compatible 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((period_coordinate_list_holds g).2.2 𝔥).2.2.1 _ h.2.2 _ (real_cast_mem_residue_set hA)⟩

private lemma anticommuting_normalizer_mem_residue {𝔥 : Lie g} {J Y : upper_half_plane_relation g ℝ} (blo_104 : J ∈ derivation_residue_set 𝔥) (h_le_2654 : J * J = -1)
    (hY : Y ∈ derivation_residue_set 𝔥.normalizer) (h_loc_828 : J * Y + Y * J = 0) : Y ∈ derivation_residue_set 𝔥 := by
  have hb : ∀ Z ∈ derivation_residue_set 𝔥, Y * Z - Z * Y ∈ derivation_residue_set 𝔥 := by
    intro Z int_109
    induction int_109 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((exponential_coordinate_list_holds g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left h_loc_828
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, h_le_2654]
    simp
  have hm := ((period_coordinate_list_holds g).2.2 𝔥).2.2.1 J blo_104 _ (hb J blo_104)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, h_le_2654]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma compatible_point_mem_specialization_locus {𝔥 : Lie g} {τ τ' : WittCoordinateLift g} (h : SmallRangeSequence 𝔥 τ) (h' : lie_subspace_compatible 𝔥 τ') :
    τ' ∈ exists_uniform_specialization_bounds 𝔥 := by
  obtain ⟨𝔰, h_arg_11876, h_arg_3742⟩ := (exponential_coordinate_list_holds g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (h_arg_11876 A).2 (h.2.1 A hA)⟩
  have hrs := derivation_residue_set_inf 𝔥.normalizer 𝔰
  have hadm : SmallRangeSequence (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (h_arg_11876 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, derivation_residue_set_mono hle h.2.2⟩
  have hcx : complex_of_rooted_direction_system τ' ∈ derivation_residue_set (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((exponential_coordinate_list_holds g).2.2.1 𝔥 _).2 h'.2.2, (h_arg_3742 _).2 ((coefficient_norm_estimate g).1 τ' hτ').2.1⟩
  have hsub : analytic_sequence_of_auxiliary_hypotheses (𝔥.normalizer ⊓ 𝔰) τ ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔥 τ := by
    refine (((polynomial_continuity_condition_holds_3 g _ τ (lie_compatible_of_small_range_1 hadm)).2.2.2.1 𝔥 (lie_compatible_of_small_range_1 h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact anticommuting_normalizer_mem_residue h.2.2 ((coefficient_norm_estimate g).1 τ hτ).1 hY.1.1 (period_matrix_anticommutes.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (mem_specialization_iff_residue hτ').2 (by simpa using add_mem hd h.2.2)

private lemma dyadic_bound_mono {𝔩 h_arg_6425 : Lie g} (τ : WittCoordinateLift g) (h : 𝔩 ≤ h_arg_6425) : dyadic_quadratic_valuation_bound 𝔩 τ ≤ dyadic_quadratic_valuation_bound h_arg_6425 τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (derivation_residue_set_mono h)))

private lemma slice_eq_of_dimension_bound {𝔩 h_arg_6425 : Lie g} {τ : WittCoordinateLift g} (hl : lie_subspace_compatible 𝔩 τ) (hl' : lie_subspace_compatible h_arg_6425 τ)
    (hle : 𝔩 ≤ h_arg_6425) (h_le_3771 : dyadic_quadratic_valuation_bound h_arg_6425 τ ≤ dyadic_quadratic_valuation_bound 𝔩 τ) : slice h_arg_6425 τ = slice 𝔩 τ := by
  have h7 := padic_lie_comparison g τ hl.1
  have hsub : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_6425 ⊓ dist_le_of_approximates_linear τ := inf_le_inf_right _ (derivation_residue_set_mono hle)
  have heq : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ = derivation_residue_set h_arg_6425 ⊓ dist_le_of_approximates_linear τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 h_arg_6425 hl').2.2.2]
    have := dyadic_bound_mono τ hle
    omega
  ext s
  rw [(h7.2.2.2 h_arg_6425 hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : siegel_transition_matrix τ s ∈ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def lie_sum_of_le_normalizer (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma mem_sum_iff_mem_sup {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : upper_half_plane_relation g ℚ} :
    x ∈ lie_sum_of_le_normalizer 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma derivation_residue_join (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    derivation_residue_set (lie_sum_of_le_normalizer 𝔞 𝔩 h) = derivation_residue_set 𝔞 ⊔ derivation_residue_set 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (mem_sum_iff_mem_sup.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (real_cast_mem_residue_set ha))
      (Submodule.mem_sup_right (real_cast_mem_residue_set hl))
  · exact sup_le (derivation_residue_set_mono fun x hx => mem_sum_iff_mem_sup.2 (Submodule.mem_sup_left hx))
      (derivation_residue_set_mono fun x hx => mem_sum_iff_mem_sup.2 (Submodule.mem_sup_right hx))

private lemma siegel_transition_matrix_sub (τ₀ s t : WittCoordinateLift g) : siegel_transition_matrix τ₀ (s - t) = siegel_transition_matrix τ₀ s - siegel_transition_matrix τ₀ t := by
  ext i j
  simp [siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma anticommuting_projection_spec {J : upper_half_plane_relation g ℝ} (h_le_2654 : J * J = -1) (X : upper_half_plane_relation g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, h_le_2654]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, h_le_2654]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma slice_sup {𝔞 𝔩 𝔥 : Lie g} {τ : WittCoordinateLift g} (ha : lie_subspace_compatible 𝔞 τ) (hl : lie_subspace_compatible 𝔩 τ) (hh : lie_subspace_compatible 𝔥 τ)
    (hs : derivation_residue_set 𝔥 = derivation_residue_set 𝔞 ⊔ derivation_residue_set 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := padic_lie_comparison g τ hτ
  have h_le_2654 := ((coefficient_norm_estimate g).1 τ hτ).1
  apply le_antisymm
  · intro s exists_bounded_automorphy_factor_1
    rw [(h7.2.2.2 𝔥 hh).1] at exists_bounded_automorphy_factor_1
    obtain ⟨hsym, hY⟩ := exists_bounded_automorphy_factor_1
    have h_loc_20638 := period_matrix_anticommutes.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, idempotent_1, b, h_ne_zero_1195, hab⟩ := Submodule.mem_sup.1 hY
    set P : upper_half_plane_relation g ℝ → upper_half_plane_relation g ℝ := fun X => (1 / 2 : ℝ) • (X + complex_of_rooted_direction_system τ * X * complex_of_rooted_direction_system τ) with hP
    have hPa : P a ∈ derivation_residue_set 𝔞 := Submodule.smul_mem _ _ (add_mem idempotent_1 ((lie_trace_nondegenerate g 𝔞 τ ha).1 a idempotent_1))
    have hPb : P b ∈ derivation_residue_set 𝔩 := Submodule.smul_mem _ _ (add_mem h_ne_zero_1195 ((lie_trace_nondegenerate g 𝔩 τ hl).1 b h_ne_zero_1195))
    have hsum : P a + P b = siegel_transition_matrix τ s := by
      rw [← (anticommuting_projection_spec h_le_2654 (siegel_transition_matrix τ s)).2 h_loc_20638, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (period_matrix_anticommutes.2 (anticommuting_projection_spec h_le_2654 a).1)
      (place_specialization_of_mem_residue_set ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [siegel_transition_matrix_sub, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s exists_bounded_automorphy_factor_1
      rw [(h7.2.2.2 𝔞 ha).1] at exists_bounded_automorphy_factor_1
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨exists_bounded_automorphy_factor_1.1, Submodule.mem_sup_left exists_bounded_automorphy_factor_1.2⟩
    · intro s exists_bounded_automorphy_factor_1
      rw [(h7.2.2.2 𝔩 hl).1] at exists_bounded_automorphy_factor_1
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨exists_bounded_automorphy_factor_1.1, Submodule.mem_sup_right exists_bounded_automorphy_factor_1.2⟩

private lemma finrank_symmetric_matrices_1 (S : Submodule ℂ (WittCoordinateLift g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] WittCoordinateLift g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem polynomial_continuity_holds : small_range_lie_subspace_laws := by
  intro g τ
  obtain ⟨𝔰, h_arg_11876, h_arg_3742⟩ := (exponential_coordinate_list_holds g).2.1
  have h_mem_1172 : ∀ τ' ∈ exi_130 g, complex_of_rooted_direction_system τ' ∈ derivation_residue_set 𝔰 := fun τ' hτ' =>
    (h_arg_3742 _).2 ((coefficient_norm_estimate g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : WittCoordinateLift g}, SmallRangeSequence 𝔥 τ → τ' ∈ exists_uniform_specialization_bounds 𝔥 → SmallRangeSequence 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (mem_specialization_iff_residue h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 h_mem_1809
    have hτ : τ ∈ exi_130 g := h_mem_1809.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (h_arg_11876 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [derivation_residue_set_inf]
      exact ⟨(mem_specialization_iff_residue hτ).1 h_mem_1809, h_mem_1172 τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [mem_specialization_iff_residue hτ', derivation_residue_set_inf] at h
        exact (mem_specialization_iff_residue hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [mem_specialization_iff_residue hτ'] at h ⊢
        rw [derivation_residue_set_inf]
        exact ⟨h, h_mem_1172 τ' hτ'⟩
  · intro 𝔥 h
    have hN := lie_compatible_of_small_range_1 h
    have hτ := h.1
    have hmt := (exponential_coordinate_list_holds g).2.2.2.2 τ hτ
    have hle : subobject_of_weighted_submodule τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => lie_compatible_of_small_range_1 (hadm h h'), compatible_point_mem_specialization_locus h⟩,
      fun τ' => ⟨hadm h, fun h' => (mem_specialization_iff_residue h'.1).2 h'.2.2⟩, dyadic_bound_mono τ hle,
      fun h_le_3771 => slice_eq_of_dimension_bound (lie_compatible_of_small_range_1 hmt.1) hN hle h_le_3771⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((mem_specialization_iff_residue h'.1).1 h') h.2.2⟩
    · intro h'
      exact (mem_specialization_iff_residue h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨h_arg_5157, h_arg_6305⟩ := (exponential_coordinate_list_holds g).2.2.2.2 τ hτ
    have hnorm : subobject_of_weighted_submodule τ ≤ 𝔩.normalizer := h_arg_6305 _ (((exponential_coordinate_list_holds g).2.2.1 𝔩 (complex_of_rooted_direction_system τ)).2 hl.2.2)
    have hrs := derivation_residue_join (subobject_of_weighted_submodule τ) 𝔩 hnorm
    have h_loc_5708 : SmallRangeSequence (lie_sum_of_le_normalizer (subobject_of_weighted_submodule τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, upper_half_plane_condition_of_specialization fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := place_specialization_of_mem_residue_set h_arg_5157.2.1 ha
        have h2 := place_specialization_of_mem_residue_set hl.2.1 hb
        unfold PlaceSpecialization at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left h_arg_5157.2.2
    have hN := lie_compatible_of_small_range_1 h_loc_5708
    have h7 := padic_lie_comparison g τ hτ
    refine ⟨_, h_loc_5708, fun τ' h' => ?_, le_of_derivation_residue_le (hrs ▸ le_sup_left), ?_⟩
    · refine (mem_specialization_iff_residue h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        complex_of_rooted_direction_system τ' - complex_of_rooted_direction_system τ ∈ derivation_residue_set (lie_sum_of_le_normalizer (subobject_of_weighted_submodule τ) 𝔩 hnorm)) h_loc_5708.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (subobject_of_weighted_submodule τ) τ) (slice 𝔩 τ)
      rw [← slice_sup (lie_compatible_of_small_range_1 h_arg_5157) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (lie_compatible_of_small_range_1 h_arg_5157)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have h_loc_3084 : lie_subspace_compatible ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [PlaceSpecialization]
      · simp [toR]
    have h_loc_9369 : SmallRangeSequence 𝔰 τ := ⟨hτ, fun A hA => (h_arg_11876 A).1 hA, h_mem_1172 τ hτ⟩
    refine ⟨h_loc_3084, ?_, 𝔰, h_loc_9369, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [derivation_residue_bot, Submodule.mem_bot, sub_eq_zero] at hd
        exact (coefficient_norm_estimate g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (mem_specialization_iff_residue h).2 (h_mem_1172 τ' h)⟩
    · have h7 := padic_lie_comparison g τ hτ
      rw [← (h7.2.2.2 𝔰 (lie_compatible_of_small_range_1 h_loc_9369)).2.2.1]
      refine finrank_symmetric_matrices_1 _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (lie_compatible_of_small_range_1 h_loc_9369)).1]
      exact ⟨And.left, fun hs => ⟨hs, (h_arg_3742 _).2 (h7.1 s hs).1⟩⟩

end SiegelGeometry
