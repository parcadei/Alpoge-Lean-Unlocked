module
public import P.PeriodCoordinateLocus_M72827
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Filter Asymptotics Topology

variable {g : ℕ}

private theorem period_algebra_noetherian (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Der_100 g M) : IsNoetherianRing (period_function_algebra M τ b) := by
  classical
  refine isNoetherianRing_of_fg ⟨Finset.univ.image (theta_coordinate_function M τ b), ?_⟩
  simp [period_function_algebra]

private theorem continuous_period_function (hθ : matrix_function_bound_1) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {b : Der_100 g M}
    (a : period_function_algebra M τ b) : Continuous (a : period_coordinate_locus M τ b → ℂ) := by
  have hcont : ∀ c : Der_100 g M, Continuous fun z : Fin g → ℂ => the_102 M τ z c :=
    fun c => continuousOn_univ.mp (hθ g M τ hτ c).continuousOn
  obtain ⟨a, ha⟩ := a
  change Continuous a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ((hcont c).comp continuous_subtype_val).div ((hcont b).comp continuous_subtype_val)
      fun z => z.2
  | algebraMap r => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

private theorem dvd_of_dvd_mod_maximal_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (x y : R)
    (h : ∀ k : ℕ, ∃ a : R, x - y * a ∈ IsLocalRing.maximalIdeal R ^ k) : ∃ c : R, x = y * c := by
  let J : Ideal R := Ideal.span {y}
  have hmem : ∀ k : ℕ, (Submodule.Quotient.mk x : R ⧸ J) ∈
      (IsLocalRing.maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ J)) := by
    intro k
    obtain ⟨a, ha⟩ := h k
    have hx : x = (x - y * a) * 1 + y * a := by ring
    rw [hx, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)),
      add_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have house_zero_2 : (Submodule.Quotient.mk x : R ⧸ J) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero J).mp house_zero_2)
  exact ⟨c, by rw [← hc, mul_comm]⟩

private theorem exists_cross_mul_of_local_dvd {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsPrime] (x y : A) (c : Localization.AtPrime p)
    (hc : algebraMap A (Localization.AtPrime p) x = algebraMap A (Localization.AtPrime p) y * c) :
    ∃ u v : A, u ∉ p ∧ x * u = y * v := by
  obtain ⟨⟨v, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  dsimp only at hc
  have hrel : algebraMap A (Localization.AtPrime p) (x * u) =
      algebraMap A (Localization.AtPrime p) (y * v) := by
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hrel
  refine ⟨u * w, v * w, fun hmem => ?_, by linear_combination hw⟩
  rcases ‹p.IsPrime›.mem_or_mem hmem with hu | hw'
  · exact u.2 hu
  · exact w.2 hw'

theorem ideal_continuity_matrix_criterion : period_locus_local_of_analytic := by
  intro hθ g M τ hτ b z₀ h_loc_14253 s t ⟨H, hH, h_loc_5482⟩
  have := period_algebra_noetherian M τ b
  have h_mem_1748 : (fun z : period_coordinate_locus M τ b => (t : period_coordinate_locus M τ b → ℂ) z) =O[𝓝 z₀]
      (fun _ => (1 : ℝ)) :=
    ((continuous_period_function hθ hτ t).tendsto z₀).isBigO_one ℝ
  have exists_square_parameter_configuration : ∀ k : ℕ, ∃ a : local_rank_chart M τ b z₀,
      algebraMap (period_function_algebra M τ b) (local_rank_chart M τ b z₀) s -
        algebraMap (period_function_algebra M τ b) (local_rank_chart M τ b z₀) t * a ∈
        IsLocalRing.maximalIdeal (local_rank_chart M τ b z₀) ^ k := by
    intro k
    obtain ⟨a, ha⟩ := h_loc_14253.2 H hH k
    have h_loc_15676 : (fun z : period_coordinate_locus M τ b => ((s - t * a : period_function_algebra M τ b) :
        period_coordinate_locus M τ b → ℂ) z) =O[𝓝 z₀]
        (fun z : period_coordinate_locus M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) := by
      have height_bound_prod := h_mem_1748.mul ha
      simp only [one_mul] at height_bound_prod
      refine height_bound_prod.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [h_loc_5482] with z hz
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply, hz]
      ring
    refine ⟨algebraMap (period_function_algebra M τ b) (local_rank_chart M τ b z₀) a, ?_⟩
    rw [← map_mul, ← map_sub]
    exact h_loc_14253.1 k (s - t * a) h_loc_15676
  obtain ⟨c, hc⟩ := dvd_of_dvd_mod_maximal_pow _ _ exists_square_parameter_configuration
  obtain ⟨u, v, hu, huv⟩ := exists_cross_mul_of_local_dvd _ s t c hc
  exact ⟨u, v, fun h => hu (RingHom.mem_ker.mpr h), huv⟩

end w_arith.AbelianHeights_1
