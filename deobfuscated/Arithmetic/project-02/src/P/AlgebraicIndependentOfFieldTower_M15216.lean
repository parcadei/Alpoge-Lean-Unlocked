import P.CofiniteCharacterChart_M66982
import P.DifferentiableGermTransfer_M68059
import P.PairedIntegralsCongr_M85402

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
open ArithmeticProducts
open Hyperbolic_1 (Space_1)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type}

private theorem lattice_weight_sum_eq_integral {V : BoundaryClosedFlags Y 1} {x : Y → A →ₐ[ℂ] ℂ} {ψ : A}
    (hp : ∀ z ∈ V.Ω, V.p z 0 = x z ψ) (hi : InjOn x V.Ω) (hc : (x '' V.Ω)ᶜ.Finite) (a : A) (D : ℂ[X]) :
    lattice_weight_sum ψ a D = V.paired_integrals_eq_diagonal fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2 := by
  have e : lattice_weight_sum ψ a D = ∫⁻ ξ : Space_1 1, ∑' w : homogeneous_system_of_integral_extension ψ (ξ 0), ‖w.1 a / D.eval (ξ 0)‖ₑ ^ 2 :=
    ((volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun T => ∑' w : homogeneous_system_of_integral_extension ψ T, ‖w.1 a / D.eval T‖ₑ ^ 2).symm
  rw [e]
  refine lintegral_congr_ae ?_
  have hN : volume ((fun w _ => w ψ : (A →ₐ[ℂ] ℂ) → Space_1 1) '' (x '' V.Ω)ᶜ) = 0 := (hc.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  have hb : BijOn x (V.exists_nearby_value_with_bounded_finset ξ) (homogeneous_system_of_integral_extension ψ (ξ 0)) := by
    refine ⟨fun z hz => (hp z hz.1).symm.trans (congrFun hz.2 0), hi.mono inter_subset_left, fun w hw => ?_⟩
    have hw' : (fun _ => w ψ) = ξ := funext fun i => by rw [Subsingleton.elim i 0]; exact hw
    obtain ⟨z, hz, rfl⟩ : w ∈ x '' V.Ω := by_contra fun h => hξ ⟨w, h, hw'⟩
    exact ⟨z, ⟨hz, funext fun i => by rw [Subsingleton.elim i 0, hp z hz]; exact hw⟩, rfl⟩
  rw [← (hb.equiv x).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show x z ψ = ξ 0 from hb.mapsTo z.2]
  rfl

private theorem det_fderiv_eq_deriv_singleton {F : Space_1 1 → ℂ} {t : ℂ} (hF : DifferentiableAt ℂ F fun _ => t) :
    (fderiv ℂ (fun ξ (_ : Fin 1) => F ξ) fun _ => t).det = deriv (fun s => F fun _ => s) t := by
  have h₁ : HasFDerivAt (fun ξ (_ : Fin 1) => F ξ) (ContinuousLinearMap.pi fun _ => fderiv ℂ F fun _ => t) fun _ => t :=
    hasFDerivAt_pi.2 fun _ => hF.hasFDerivAt
  have h₂ : HasDerivAt (fun s => F fun _ => s) (fderiv ℂ F (fun _ => t) fun _ => 1) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ => hasDerivAt_id t)
  rw [h₁.fderiv, h₂.deriv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_unique,
    LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
  congr 1
  ext i
  simp [Subsingleton.elim i default]

variable [TopologicalSpace Y] {U : BoundaryClosedFlags Y 1} {x : Y → A →ₐ[ℂ] ℂ} {φ : A}

private theorem boundary_flags_id : U.Isc_100 id 1 :=
  ⟨fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, trivial, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun z _ => encard_singleton z⟩

private theorem CofiniteCharacterChart.alg_100 (H : CofiniteCharacterChart φ U x) {ψ : A} (hψ : ψ.1.order < 0) :
    U.Indep (fun (_ : Fin 1) z => x z ψ) fun _ => 1 := by
  intro Q hQ
  have ev : ∀ t : ℂ, (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]).eval t = MvPolynomial.eval (fun _ => t) Q := fun t => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hq : (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]) ≠ 0 := fun h => hQ <| MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], ← ev, h, eval_zero, map_zero]
  obtain ⟨z, hz, h⟩ := H.exists_ne_zero _ (aeval_ne_zero_of_order_neg hψ hq)
  exact ⟨z, hz, one_ne_zero, by simpa only [div_one, ← ev, ← apply_aeval_eq_eval] using h⟩

def boundary_action_condition (U : BoundaryClosedFlags Y 1) (σ : Y → Space_1 1 → Y) : Prop :=
  ∀ z ∈ U.Ω, ∃ O, U.evaluation_chart_condition O (σ z) ∧ U.p z ∈ O ∧ σ z (U.p z) = z

theorem CofiniteCharacterChart.derivative_norm_estimate (L : EquivariantRadialContraction) (H : CofiniteCharacterChart φ U x) {σ : Y → Space_1 1 → Y} (hσ : boundary_action_condition U σ)
    {ψ : A} (hψ : ψ.1.order < 0) (a : A) {D : ℂ[X]} (hD : D ≠ 0) : lattice_weight_sum ψ a D =
      U.paired_integrals_eq_diagonal fun z => ‖deriv (fun s => x (σ z fun _ => s) ψ) (U.p z 0) * (x z a / D.eval (x z ψ))‖ₑ ^ 2 := by
  have hU := H.matrix_bound_of_analytic_bound
  obtain ⟨V, J, hV, hp⟩ := (L.finite_index_condition_30 1 Y U _ hU (H.germ_control_of_bounded_norm (aeval ψ D))
    (H.exists_ne_zero _ (aeval_ne_zero_of_order_neg hψ hD))).2 _ _ (fun _ => H.germ_control_of_bounded_norm ψ) (GeneratedSubspace.boundary_condition_const 1)
      (H.alg_100 hψ)
  simp only [div_one, apply_aeval_eq_eval] at hp
  have hVU : V.Ω ⊆ U.Ω := GeneratedSubspace.domain_subset_of_unit_multiplier hV
  have hc : ∀ y : A, ContinuousOn (fun z => x z y) V.Ω := fun y =>
    ((L.analytic_family_specialization_1 1 Y U hU.1).2.2.2.2.2.1 _ (H.germ_control_of_bounded_norm y).1).mono hVU
  have hfin : (x '' V.Ω)ᶜ.Finite := by
    obtain ⟨-, ⟨z₀, hz₀⟩, ⟨h, hh, h_mem_2487, -⟩, -⟩ := hV
    refine (H.cofinite.union ((H.finite_vanishing_hom_set h hh ⟨z₀, h_mem_2487.subset hz₀⟩).image x)).subset fun w hw => ?_
    by_cases hw' : w ∈ x '' U.Ω
    · obtain ⟨z, hz, rfl⟩ := hw'
      exact Or.inr ⟨z, ⟨hz, by_contra fun h0 => hw ⟨z, h_mem_2487.superset ⟨hz, h0⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hw'
  have hg : ContinuousOn (fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2) V.Ω := (ENNReal.continuous_pow 2).comp_continuousOn
    ((hc a).div (D.continuous.comp_continuousOn (hc ψ)) fun z hz => (hp z hz).1).enorm
  rw [lattice_weight_sum_eq_integral (fun z hz => (hp z hz).2.2 0) (H.injOn.mono hVU) hfin]
  refine (((L.change 1 Y U V J hU hV).2.2.2 Y id 1 boundary_flags_id).2.2.2.1 _ hg).trans ?_
  refine GeneratedSubspace.integral_eq_of_eq_off_exceptional_set (U := U) (GeneratedSubspace.volume_image_diff_eq_zero L.analytic_family_specialization_1 hU hV) fun z hz => ?_
  have hzV : z ∈ V.Ω := by_contra fun h => hz.2 ⟨hz.1, h⟩
  obtain ⟨O, hO, h_mem_1253, h_lt_376⟩ := hσ z hz.1
  have blo_104 := hV.2.2.2.2.2.2 O (σ z) hO _ h_mem_1253 (h_lt_376.symm ▸ hzV)
  have exi_115 : V.p ∘ σ z =ᶠ[𝓝 (U.p z)] fun ξ _ => x (σ z ξ) ψ := by
    have := GeneratedSubspace.eventually_mem_and_tendsto_chart hO h_mem_1253
    rw [h_lt_376] at this
    filter_upwards [this (GeneratedSubspace.domain_mem_nhds_within L.analytic_family_specialization_1 hU.1 hV hzV)] with ξ hξ
    exact funext (hp _ hξ).2.2
  have hd := ((H.germ_control_of_bounded_norm ψ).1 O _ hO).differentiableAt (hO.1.mem_nhds h_mem_1253)
  have hpz : U.p z = fun _ => U.p z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [exi_115.fderiv_eq, h_lt_376] at blo_104
  rw [hpz] at blo_104 hd
  simp only [id, ← blo_104, enorm_mul, mul_pow]
  rw [det_fderiv_eq_deriv_singleton (F := fun ξ => x (σ z ξ) ψ) hd]

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
