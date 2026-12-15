import P.TrdegOfIndependentCoordinatePolynomial_M61239

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace MultiplicativeEstimates
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n} {K : ProjectiveImageCriterion G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y b) : K.ContinuousAutomorphismLift (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem fg_adjoin_and_is_transcendence_basis (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y b) : K.ContinuousAutomorphismLift (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.ContinuousAutomorphismLift X a) : K.ContinuousAutomorphismLift (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem exists_bounded_local_ideal_expansion : K.ContinuousAutomorphismLift 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.ContinuousAutomorphismLift X a) (m : ℕ) : K.ContinuousAutomorphismLift (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem lift_unique_of_jacobian (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem aeval_zero_of_universal_vanishing [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem intertwiner_congr_1 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.transform_function_at f y = G.transform_function_at f' y := by
  simp only [ExteriorOperatorData.transform_function_at, dependent_pair_germ_bound, h.fderiv_eq]
theorem local_submodule_congr_eventually_eq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.extend_finsupp_equiv f y = G.extend_finsupp_equiv f' y := by
  simp only [ExteriorOperatorData.extend_finsupp_equiv, exists_simple_lie_algebra_realization, h.fderiv_eq]
theorem deriv_adjoint_exponential_congr_1 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.deriv_adjoint_exponential f y = G.deriv_adjoint_exponential f' y := by
  rw [ExteriorOperatorData.deriv_adjoint_exponential, intertwiner_congr_1 h, local_submodule_congr_eventually_eq h]; rfl
theorem representation_sub (s s' : K.S) (c : AnalyticLocalSection n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [ExteriorOperatorData.rep, map_sub, Pi.sub_apply]

theorem exists_quartic_duplication_matrix [FiniteDimensional ℂ V] (assemble_complex_blocks : adjoint_commutator_identity) (level_subgroup : smoothness_condition_5) (bounded_integral_relation_of_rational : positive_definite_operator_compatibility) (decode_assignment : differential_continuity_condition_3)
    (hN : K.ContinuousAutomorphismLift K.P.N fun _ => G.N) (hh : K.ContinuousAutomorphismLift K.P.h fun _ => G.h) (hL : K.ContinuousAutomorphismLift K.P.L fun x => G.L (Z.g x))
    (hΛ : K.ContinuousAutomorphismLift K.P.Λ fun x => G.Λ (Z.g x)) (hgr : analytic_order_condition K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : AnalyticLocalSection n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.deriv_adjoint_exponential (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (local_section_transform_3 Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.deriv_adjoint_exponential (fun z => G.L (local_section_transform_3 Z.g c z) (f z)) (c x) = G.L (local_section_transform_3 Z.g c (c x)) (G.deriv_adjoint_exponential f (c x))) : K.P.CommutingLefschetzData := by
  have exists_affine_fourth_power_repr := fun x => level_subgroup n V G (Z.g x) (Z.pos x)
  have count_le_succ_height_mul_pi := fun x => bounded_integral_relation_of_rational n V G (Z.g x) (Z.pos x)
  have h_loc_7062 : G.operator_pair_condition G.N G.N := (assemble_complex_blocks n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨lift_unique_of_jacobian (fg_adjoin_and_is_transcendence_basis (mul hL hΛ) (mul hΛ hL)) hh fun x => (exists_affine_fourth_power_repr x).1.lefschetz_commutator,
      lift_unique_of_jacobian (fg_adjoin_and_is_transcendence_basis (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (exists_affine_fourth_power_repr x).1.hL,
      lift_unique_of_jacobian (fg_adjoin_and_is_transcendence_basis (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (exists_affine_fourth_power_repr x).1.hΛ,
      _, lift_unique_of_jacobian (pow hΛ _) exists_bounded_local_ideal_expansion fun x => aeval_zero_of_universal_vanishing (exists_affine_fourth_power_repr x).1.nil⟩,
    lift_unique_of_jacobian (mul hN hL) (mul hL hN) fun x => (exists_affine_fourth_power_repr x).2.1, lift_unique_of_jacobian (mul hN hΛ) (mul hΛ hN) fun x => (exists_affine_fourth_power_repr x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, h_loc_7062]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (count_le_succ_height_mul_pi x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (exists_affine_fourth_power_repr x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (count_le_succ_height_mul_pi x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := decode_assignment n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, deriv_adjoint_exponential_congr_1 (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [ExteriorOperatorData.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, deriv_adjoint_exponential_congr_1 (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, representation_sub, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, deriv_adjoint_exponential_congr_1 (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.bounded_polynomial_projection r)) c (c x) = G.transform_function_at (G.rep (K.ι r) c) (c x) - G.extend_finsupp_equiv (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [representation_sub, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, deriv_adjoint_exponential_congr_1 (h2.mono fun y hy => (hy r).2.2.1)]
      exact (decode_assignment n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.bounded_polynomial_projection s) - K.P.bounded_polynomial_projection (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [representation_sub, (h0 _).2.2.1, hc, hc, intertwiner_congr_1 hn, local_submodule_congr_eventually_eq hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end MultiplicativeEstimates
end ProjectiveVarieties_1.centralizes_rational_vector
