import P.MapPowAndAevalOfMapMulRight_M39829
import P.FgAdjoinAndIsTranscendenceBasis_M03766
import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ObjectConditionHolds_M35035

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.bounded_field_elements_2
open SiegelGeometry Matrix Complex MvPolynomial PolynomialMatrix_4.P Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym weight_submonoid lifted_complex_coordinate)
variable {g M b : ℕ}

theorem eval_homogeneous_scale {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem total_degree_le_of_growth {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [eval_homogeneous_scale (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem det_sum_smul_columns {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' ReductionCompatible g : Set (invariant_forms_submodule g × ℂ))
def analytic_jet_coordinates (M : ℕ) (x : invariant_forms_submodule g × ℂ) : FiniteRelationWitnesses g M ⊕ (Fin g → FiniteRelationWitnesses g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * number_field_evaluation_estimate M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * g_of_lefschetz_and_symmetric_operators M e (sym x.1)
def Y (g M : ℕ) (a : FiniteRelationWitnesses g M ⊕ (Fin g → FiniteRelationWitnesses g M)) (x : U g) : ℂ := analytic_jet_coordinates M x.1 a

theorem aeval_function_apply_eq_eval {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem exists_polynomial_comparison {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem analytic_evaluation_kernel {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, aeval_function_apply_eq_eval, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have ana_103 : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (ana_103 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(ana_103 P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem sym_add_smul_2 (v Δ : invariant_forms_submodule g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem sym_apply_comm (Δ : invariant_forms_submodule g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem analytic_normalized_coordinates {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (wed_100 : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (scalar_eq_zero_of_tangent_relation : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := object_condition_holds _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := scalar_eq_zero_of_tangent_relation _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem directional_product_mem {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ combined_directional_data ℂ y 1) (h' : a' ∈ combined_directional_data ℂ y 1) :
    a * a' ∈ combined_directional_data ℂ y 2 := directional_data_mono (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := combined_directional_data ℂ y) h h')

variable (exists_eq_of_mixed_moments : analytic_polynomial_data_condition)
include exists_eq_of_mixed_moments
theorem relation_at_one_eq_eval_sym (c : FiniteRelationWitnesses g M) (v : invariant_forms_submodule g) : relation_witness_compatible M c 1 v = number_field_evaluation_estimate M (sym v) c := ((exists_eq_of_mixed_moments g).2.2.2.2.2.2.2 M c v).2.1
theorem symmetric_relation_det (e : Fin g → FiniteRelationWitnesses g M) (v : invariant_forms_submodule g) : g_of_lefschetz_and_symmetric_operators M e (sym v) = (of fun j a => relation_witness_compatible M (e a) (fun u => u j) v).det := by
  simp only [g_of_lefschetz_and_symmetric_operators, fun c => ((exists_eq_of_mixed_moments g).2.2.2.2.2.2.2 M c v).2.2]

theorem analytic_at_jet_coordinate {x : invariant_forms_submodule g × ℂ} (hx : x.1 ∈ ReductionCompatible g) (a) : AnalyticAt ℂ (analytic_jet_coordinates M · a) x := by
  have h : ∀ (c : FiniteRelationWitnesses g M) F, bounded_correction_condition F → AnalyticAt ℂ (fun x : invariant_forms_submodule g × ℂ => relation_witness_compatible M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((analytic_relation_transform exists_eq_of_mixed_moments M c).ana_103 F hF _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hx)) analyticAt_fst
  rcases a with c | e
  · simp only [analytic_jet_coordinates, Sum.elim_inl, ← relation_at_one_eq_eval_sym exists_eq_of_mixed_moments]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (one_satisfies_period_condition exists_eq_of_mixed_moments))
  · simp only [analytic_jet_coordinates, Sum.elim_inr, symmetric_relation_det exists_eq_of_mixed_moments, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (bounded_correction_coordinate exists_eq_of_mixed_moments _)))

theorem jet_evaluation_ker_is_prime (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (exists_eq_of_mixed_moments g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := analytic_evaluation_kernel (analytic_jet_coordinates M) ((exists_eq_of_mixed_moments g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => analytic_at_jet_coordinate exists_eq_of_mixed_moments hx a) x₀
  unfold Y
  exact h2

theorem exists_independent_jet_coordinates (h : Num_100 g M b) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) : ∃ j : Option (right_index_finset g) → FiniteRelationWitnesses g M,
    ∀ P : MvPolynomial (Option (right_index_finset g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.exists_bounded_eliminant_of_invariant_family _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := analytic_normalized_coordinates (fun u => number_field_evaluation_estimate M (sym u)) (exists_eq_of_mixed_moments g).2.2.2.2.1 (fun u hu c => by
    simp only [← relation_at_one_eq_eval_sym exists_eq_of_mixed_moments]
    exact ((analytic_relation_transform exists_eq_of_mixed_moments M c).ana_103 1 (one_satisfies_period_condition exists_eq_of_mixed_moments) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hu)).differentiableAt) wed_100 (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [sym_add_smul_2] at h2
      have h3 := h.base.scalar_eq_zero_of_tangent_relation _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) _ _ (sym_apply_comm Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [aeval_function_apply_eq_eval] at this
  simpa only [Function.comp_apply, Y, analytic_jet_coordinates, Sum.elim_inl, Pi.zero_apply] using this

theorem exists_bounded_degree_jet_relation (h : Num_100 g M b) (j : Option (right_index_finset g) → FiniteRelationWitnesses g M) (a) : ∃ P : MvPolynomial (Option (Option (right_index_finset g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (right_index_finset g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h.derivation_comparison_of_transcendence_basis fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      total_degree_le_of_growth fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [aeval_function_apply_eq_eval, eval_map, ← aeval_def]
    convert projection_eq_of_bracket_eq_zero _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h.exists_compatible_ring_extension e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [aeval_function_apply_eq_eval]
    convert projection_eq_of_bracket_eq_zero _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem two_sided_phase_product_identity (Z : Fin g → FiniteRelationWitnesses g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => relation_witness_compatible M d (fun u => u j) x.1.1).det) ∈ combined_directional_data ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → FiniteRelationWitnesses g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (mem_combined_directional_data (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [det_sum_smul_columns, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, analytic_jet_coordinates, Sum.elim_inr, symmetric_relation_det exists_eq_of_mixed_moments,
    mul_left_comm]

variable (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : 0 < M) (hL : RationalMatrixFamilyBounds g M)
include scaled_ratio_mem_valuation_subring hM hL
theorem automorphic_term_mem_directional_data (k c) : (fun x : U g => exp x.1.2 * EvenAutomorphicFunctionConditions M k c 1 x.1.1) ∈ combined_directional_data ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := scaled_ratio_mem_valuation_subring g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : FiniteRelationWitnesses g M) _ =>
    Submodule.smul_mem _ (z d) (mem_combined_directional_data (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (one_satisfies_period_condition exists_eq_of_mixed_moments) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, analytic_jet_coordinates,
    Sum.elim_inl, relation_at_one_eq_eval_sym exists_eq_of_mixed_moments, mul_left_comm]

include eval_sum_smul_basis
omit exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM in
theorem theta_coordinate_ne_zero (x : U g) (i) : EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show eval_product_coeff_relation (none : Option (Fin g)) = 0 from rfl, add_zero] using ((eval_sum_smul_basis g M hL).2.2 _ x.2).1 i none 0

theorem noetherian_coordinate_ratio (a) : NoetherianSetSystem ℂ (Y g M) 2 fun x => normalized_coordinate_ratio M a x.1.1 := by
  classical
  have hT : ∀ x : U g, adjoint_relation_of_local_coordinates M x.1.1 ≠ 0 := fun x => theta_coordinate_ne_zero eval_sum_smul_basis hL x none
  have m0 : (fun x : U g => exp x.1.2 * adjoint_relation_of_local_coordinates M x.1.1) ∈ combined_directional_data ℂ (Y g M) 1 := automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine NoetherianSetSystem.mono ⟨_, m0, exists_polynomial_comparison fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert mem_combined_directional_data (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, normalized_coordinate_ratio, Y, analytic_jet_coordinates, Sum.elim_inl, relation_at_one_eq_eval_sym exists_eq_of_mixed_moments, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ int_109 using fun i => scaled_ratio_mem_valuation_subring g M (eval_product_coeff_relation (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => relation_witness_compatible M d (fun u => u j) x.1.1) =
        diagonal (fun i => EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0 1 x.1.1) * transpose_pair_matrix_mul_self M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, transpose_pair_matrix_mul_self, mul_div_cancel₀ _ (theta_coordinate_ne_zero eval_sum_smul_basis hL x _), int_109 i _ (bounded_correction_coordinate exists_eq_of_mixed_moments j) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, directional_product_mem m0 (two_sided_phase_product_identity exists_eq_of_mixed_moments Z), exists_polynomial_comparison fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => theta_coordinate_ne_zero eval_sum_smul_basis hL x _) ((eval_sum_smul_basis g M hL).2.2 _ x.2).2.1
    convert directional_product_mem (automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL (eval_product_coeff_relation (some i)) 0)
      (two_sided_phase_product_identity exists_eq_of_mixed_moments (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : FiniteRelationWitnesses g M → Fin g → ℂ, ∀ d, (fun j => relation_witness_compatible M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : relation_witness_compatible M c (invariant_form_period M x.1.1 i) x.1.1 = (w c ᵥ* (transpose_pair_matrix_mul_self M x.1.1)⁻¹) i := by
      rw [← hw, show invariant_form_period M x.1.1 i = fun u => ∑ j, (transpose_pair_matrix_mul_self M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [invariant_form_period, vecMul, dotProduct, mul_comm],
        (analytic_relation_transform exists_eq_of_mixed_moments M c).pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments x.2) _ _ (bounded_correction_coordinate exists_eq_of_mixed_moments)]
      simp only [vecMul, dotProduct, mul_comm]
    have shifted_commutator_sandwich_eq_zero := key x
    simp only [hw] at shifted_commutator_sandwich_eq_zero
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (transpose_pair_matrix_mul_self M x.1.1)⁻¹) l / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (transpose_pair_matrix_mul_self M x.1.1)⁻¹ (transpose_pair_matrix_mul_self M x.1.1)) j
        rw [nonsing_inv_mul _ (((eval_sum_smul_basis g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, shifted_commutator_sandwich_eq_zero]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (theta_coordinate_ne_zero eval_sum_smul_basis hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := theta_coordinate_ne_zero eval_sum_smul_basis hL x (some i)
    simp only [Pi.mul_apply, normalized_coordinate_ratio, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((eval_sum_smul_basis g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine NoetherianSetSystem.mono ⟨_, automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL _ _, exists_polynomial_comparison fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, normalized_coordinate_ratio, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem noetherian_coordinate_exponential (p : right_index_finset g) : NoetherianSetSystem ℂ (Y g M) 2 fun x => ex (x.1.1 p + exists_bounded_degree_map M x.1.1 p) := by
  refine ⟨_, directional_product_mem (automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL (eval_product_coeff_relation (some p.1.1)) 0) (automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL (eval_product_coeff_relation (some p.1.2)) 0),
    mul_mem (exists_polynomial_comparison fun x => mul_ne_zero (exp_ne_zero _) (theta_coordinate_ne_zero eval_sum_smul_basis hL x _))
      (exists_polynomial_comparison fun x => mul_ne_zero (exp_ne_zero _) (theta_coordinate_ne_zero eval_sum_smul_basis hL x _)), ?_⟩
  convert directional_product_mem (automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL (eval_product_coeff_relation (some p.1.1) + eval_product_coeff_relation (some p.1.2)) 0)
    (automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM hL 0 0) using 1
  funext x
  have h1 := theta_coordinate_ne_zero eval_sum_smul_basis hL x (some p.1.1)
  have h2 := theta_coordinate_ne_zero eval_sum_smul_basis hL x (some p.1.2)
  simp only [Pi.mul_apply, ((eval_sum_smul_basis g M hL).2.2 _ x.2).2.2.2 p, P.adjoint_relation_of_local_coordinates]
  field_simp

omit exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM hL in
theorem exists_polynomial_relation_of_prime_power_window : analytic_mv_polynomial_condition_1 := by
  rintro exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (ReductionCompatible g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : RationalMatrixFamilyBounds g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.exi_138
  obtain ⟨j, hj⟩ := exists_independent_jet_coordinates exists_eq_of_mixed_moments h hv₀
  have q := noetherian_coordinate_ratio exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis h.localized_indicator_weight_sub_eq hL
  have bracket_quadratic_form_le := (NoetherianSetSystem.map_pow_and_aeval_of_map_mul_right q p1).hol_100 (NoetherianSetSystem.map_pow_and_aeval_of_map_mul_right q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (exists_polynomial_comparison fun x => by rw [aeval_function_apply_eq_eval, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, aeval_function_apply_eq_eval, aeval_function_apply_eq_eval, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, add_le_mul_add_div⟩ := exists_relation_of_general_position (scaled_span_pow_mul_mem (jet_evaluation_ker_is_prime exists_eq_of_mixed_moments ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (exists_bounded_degree_jet_relation exists_eq_of_mixed_moments h j))
    (Fintype.card_option (α := Option (right_index_finset g))) (e := b * (Fintype.card (is_compatible_lie_extension g M) * 2) + b * (Fintype.card (is_compatible_lie_extension g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * adjoint_relation_of_local_coordinates M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + exists_bounded_degree_map M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact NoetherianSetSystem.mono (e := 1) ⟨1, directional_data_mono zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact automorphic_term_mem_directional_data exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring h.localized_indicator_weight_sub_eq hL 0 0⟩ (by omega)
      · exact bracket_quadratic_form_le.mono (by omega)
      · exact (noetherian_coordinate_exponential exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis h.localized_indicator_weight_sub_eq hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (valuation_comparison_of_relations h.exi_138 ?_)), fun v wed_100 => ?_⟩
  · have a1 : Fintype.card (FiniteRelationWitnesses g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.standard_growth_le
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (right_index_finset g)) := fun j =>
      ((Le.measure_singleton_eq_zero a2).mul (Le.measure_singleton_eq_zero a2)).hei_100 ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (FiniteRelationWitnesses g M) = m at a1
    generalize Fintype.card (right_index_finset g) = n at a3
    repeat' first
      | exact Le.measure_singleton_eq_zero a1 | exact Le.measure_singleton_eq_zero a2 | exact Le.measure_singleton_eq_zero le_rfl | exact a3 _ | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : adjoint_relation_of_local_coordinates M v ≠ 0 := theta_coordinate_ne_zero eval_sum_smul_basis hL ⟨(v, 0), wed_100⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (right_index_finset g) => o.elim (f v / f' v) fun p => ex (v p + exists_bounded_degree_map M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun add_le_mul_add_div ⟨(v, log (t / adjoint_relation_of_local_coordinates M v)), wed_100⟩
      rw [aeval_function_apply_eq_eval] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * adjoint_relation_of_local_coordinates M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end PolynomialMatrix_4.bounded_field_elements_2
