import P.IsIntegralOfPrimeLocalTests_M62199
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector.rational_valuation_subring
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem q_top_top : G.q G.top G.top = 1 := G.q_top_top
theorem local_submodule_congr_eventually_eq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.extend_finsupp_equiv f y = G.extend_finsupp_equiv f' y := by
  simp only [ExteriorOperatorData.extend_finsupp_equiv, exists_simple_lie_algebra_realization, h.fderiv_eq]
theorem exists_translate_same_section_operator {X Y : E n →L[ℝ] E n} (h : dist_le_of_approximates_linear X = dist_le_of_approximates_linear Y) : G.translated_coordinate_estimate X = G.translated_coordinate_estimate Y := by
  simp only [ExteriorOperatorData.translated_coordinate_estimate, h]
theorem linear_approximation_sub (X Y : E n →L[ℝ] E n) : dist_le_of_approximates_linear (X - Y) = dist_le_of_approximates_linear X - dist_le_of_approximates_linear Y := by
  unfold dist_le_of_approximates_linear
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem translated_coordinates_sub (X Y : E n →L[ℝ] E n) : G.translated_coordinate_estimate (X - Y) = G.translated_coordinate_estimate X - G.translated_coordinate_estimate Y := by
  simp only [ExteriorOperatorData.translated_coordinate_estimate, linear_approximation_sub, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem cont_diff_at_linear_comp (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem cont_diff_at_linear_comp_1 (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem smooth_adjoint_apply (operator_relations_of_anticommutation : ∀ w, G.exists_uniform_adjoint_residual_bound w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.exists_uniform_adjoint_residual_bound (W z) (F z)) y := by
  have : (fun z => G.exists_uniform_adjoint_residual_bound (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [operator_relations_of_anticommutation]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (cont_diff_at_linear_comp _ hF)
theorem adjoint_smul_2 (operator_relations_of_anticommutation : ∀ w, G.exists_uniform_adjoint_residual_bound w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.exists_uniform_adjoint_residual_bound (c • w) = c • G.exists_uniform_adjoint_residual_bound w := by
  rw [operator_relations_of_anticommutation, operator_relations_of_anticommutation, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def exi_101 (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem extension_coordinate_eq_1 {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : exists_simple_lie_algebra_realization k φ y = exi_101 k D := by
  rw [← h.fderiv]
  rfl
theorem complex_linear_antiholomorphic_part_zero (D : E n →L[ℂ] ℂ) (k : Fin n) : exi_101 k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem derivative_sub_sum_mul {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    exists_simple_lie_algebra_realization k (fun z => φ z - ∑ j, θ z j * u z j) y = exists_simple_lie_algebra_realization k φ y - ∑ j, u y j * exists_simple_lie_algebra_realization k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (extension_coordinate_eq_1 h3 k).trans ?_
  rw [map_sub, map_sum, extension_coordinate_eq_1 hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, complex_linear_antiholomorphic_part_zero, smul_zero, zero_add, extension_coordinate_eq_1 (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem algebraic_independent_of_adjoin_eq_top (H : adjoint_commutator_identity) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨operator_relations_of_anticommutation, -, -, -, -, -, -, -, -, -, signed_prime_index, -, -⟩ := H n V G
  have map_polynomial_family_comp : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (operator_relations_of_anticommutation (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k)) (Pi.single l 1)).2.1
    rw [(signed_prime_index l).2, map_zero, zero_add] at this
    rw [this, map_smul, q_top_top, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, map_polynomial_family_comp, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem weighted_adjoint_sum_eq_basis_sum (H : PowerClassTransfer) (g : transform_compatible n) (w : E n) (c : ℂ) :
    I • G.L g (G.exists_uniform_adjoint_residual_bound w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, h_arg_7498⟩ := H n V G
  rw [map_smul, map_smul, h_arg_7498, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem frame_matrix_linear_combination (A1 : height_data_analytic_differential_condition) (H : adjoint_commutator_identity) (H' : PowerClassTransfer) (u : Fin n → ℂ) (c : ℂ) :
    thi_100 n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      thi_100 n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, signed_prime_index, -, -⟩ := H n V G
  obtain ⟨transfer_invariant_valuation_predicate, -, p0, h_lt_1216, -⟩ := H' n V G
  have exists_diagonalizing_matrix : ∀ k, thi_100 n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have twm_100 : DifferentialHeightData (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold DifferentialHeightData at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : thi_100 n 1 (G.N - G.h) (G.b k G.top) = G.b k (thi_100 n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 transfer_invariant_valuation_predicate).2.2.2.2.2.2.1 _ twm_100).2.1 0)
    rw [e, (p0 _).2 fun j => (signed_prime_index j).2]
  have norm_bound_operator_action : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.eval_product_coeff_relation (derivation_eq_on_transcendence_basis j) (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k)))
    rwa [(signed_prime_index j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, exists_diagonalizing_matrix],
    (h_lt_1216 _).2 fun j => by simp only [map_sum, map_smul, norm_bound_operator_action, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) (H : ExtendedDifferentialHypotheses) {c : AnalyticLocalSection n Z.M} (hc : differentiable_chart_transitions c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem cont_diff_at_smul_fderiv_apply (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem rep_equiv_apply (s : K.S) : G.extend_finsupp_equiv (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.disjoint_average_norm_dist_bounds s)) c y :=
  ((H.ContinuousDifferentiation n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem rep_section_operator {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.section_operator_1 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.number_field_extension_property n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem local_section_value_ne_zero {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : local_section_value_1 Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.period_function_space n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem rep_top_eq_smul {Ω : Z.M → ℂ} {t : K.S} (h_arg_4790 : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = local_section_value_1 Ω c y • G.top := by
  rw [h_arg_4790]
  exact ((H.number_field_extension_property n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem exists_nonzero_coeff_expansion {Ω : Z.M → ℂ} {t : K.S} (h_arg_4790 : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [rep_top_eq_smul K H hc hz h_arg_4790, map_smul, q_top_top, smul_eq_mul, mul_one]
    exact local_section_value_ne_zero H hc hz h0
  refine ((cont_diff_at_linear_comp_1 (G.q G.top) (cont_diff_at_linear_comp A (cont_diff_at_smul_fderiv_apply K H hc hy s))).mul
    ((cont_diff_at_linear_comp_1 (G.q G.top) (cont_diff_at_smul_fderiv_apply K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem ControlledFiberMap {t : K.S} (evaluate_at : K.P.disjoint_average_norm_dist_bounds t = 0) : G.extend_finsupp_equiv (G.rep (K.ι t) c) y = 0 := by
  rw [rep_equiv_apply K H hc hy, evaluate_at, map_zero]
  exact map_zero (G.Γ _)
theorem derivative_translated_representation {t : K.S} (evaluate_at : K.P.disjoint_average_norm_dist_bounds t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.extend_finsupp_equiv (fun z => G.exists_uniform_adjoint_residual_bound (W z) (G.rep (K.ι t) c z)) y = G.translated_coordinate_estimate (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.decode_assignment n V G _ y (cont_diff_at_smul_fderiv_apply K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [ControlledFiberMap K H hc hy evaluate_at, map_zero, add_zero] at this
theorem representation_derivative_basis_sum {t : K.S} (evaluate_at : K.P.disjoint_average_norm_dist_bounds t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.extend_finsupp_equiv (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, exists_simple_lie_algebra_realization k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.decode_assignment n V G _ y (cont_diff_at_smul_fderiv_apply K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [ControlledFiberMap K H hc hy evaluate_at, smul_zero, zero_add] at this

end ProjectiveVarieties_1.centralizes_rational_vector.rational_valuation_subring
