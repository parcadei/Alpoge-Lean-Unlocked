import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.C
open Filter Topology Polynomial

def filtration_degree_additivity : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (E) in
def analytic_on_complex_ball : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  neg_mem' := AnalyticAt.neg
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const

def witt_period_evaluation (x : E) : analytic_on_complex_ball E →+* ℂ := (Pi.evalRingHom _ x).comp (analytic_on_complex_ball E).subtype

theorem analytic_at_witt_period_evaluation (f : analytic_on_complex_ball E) {x : F → E} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0) :
    AnalyticAt ℂ (fun t => witt_period_evaluation (x t) f) a := AnalyticAt.comp_of_eq f.2 hx h0

def exists_simple_lie_algebra_realization {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : analytic_on_complex_ball E →+* analytic_on_complex_ball F :=
  (Pi.ringHom fun t => witt_period_evaluation (x t)).codRestrict _ fun f => analytic_at_witt_period_evaluation f hx h0

theorem analytic_at_eval_two_witt_period (W : (analytic_on_complex_ball E)[X]) {x : F → E} {y : F → ℂ} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0)
    (hy : AnalyticAt ℂ y a) : AnalyticAt ℂ (fun t => W.eval₂ (witt_period_evaluation (x t)) (y t)) a := by
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analytic_at_witt_period_evaluation _ hx h0).mul (hy.pow i)

theorem tendsto_div_zero_of_mul_lt_denominator {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : Tendsto x (𝓝 0) (𝓝 0) :=
  hx.continuousAt.tendsto.trans_eq (congrArg 𝓝 h0)

theorem analytic_at_shifted_polynomial (p : ℂ[X]) (c : ℂ) : AnalyticAt ℂ (fun u => p.eval (c + u)) 0 :=
  (p.differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id)

theorem analytic_order_translate_eq_root_multiplicity {p : ℂ[X]} (h : p ≠ 0) (c : ℂ) :
    analyticOrderAt (fun u => p.eval (c + u)) 0 = p.rootMultiplicity c := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h c
  refine (analytic_at_shifted_polynomial p c).analyticOrderAt_eq_natCast.2 ⟨_, analytic_at_shifted_polynomial q c, by simpa [dvd_iff_isRoot] using h2,
    .of_forall fun u => ?_⟩
  generalize p.rootMultiplicity c = n at h1
  simp [h1]

theorem analytic_at_option_elim {Y : Type} [Fintype Y] {y : F → ℂ} {x : F → Y → ℂ} (hy : AnalyticAt ℂ y 0) (hx : AnalyticAt ℂ x 0) :
    AnalyticAt ℂ (fun t (o : Option Y) => o.elim (y t) (x t)) 0 :=
  analyticAt_pi_iff.2 fun o => by cases o; exacts [hy, analyticAt_pi_iff.1 hx _]

section
variable (wd : filtration_degree_additivity) {Y : Type} [Fintype Y] {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
  (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞))
include wd hP hμ

theorem polynomial_division_evaluation {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) : ∃ (q : (Option Y → ℂ) → ℂ) (W : (analytic_on_complex_ball (Y → ℂ))[X]),
    AnalyticAt ℂ q 0 ∧ W.degree < μ ∧ ∀ᶠ w in 𝓝 0, f w = q w * P w + W.eval₂ (witt_period_evaluation fun y => w (some y)) (w none) := by
  obtain ⟨q, r, h1, h2, h3⟩ := wd Y P μ hP hμ f hf
  refine ⟨q, _, h1, degree_sum_fin_lt fun i => ⟨r i, h2 i⟩, h3.mono fun w e => e.trans ?_⟩
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

theorem adjoin_embedding_of_generators : ∃ (q : (Option Y → ℂ) → ℂ) (W : (analytic_on_complex_ball (Y → ℂ))[X]), W.Monic ∧ W.map (witt_period_evaluation 0) = X ^ μ ∧
    ∀ᶠ w in 𝓝 0, q w ≠ 0 ∧ W.eval₂ (witt_period_evaluation fun y => w (some y)) (w none) = q w * P w := by
  obtain ⟨q, W, h1, h2, h3⟩ := polynomial_division_evaluation wd hP hμ (f := fun w => w none ^ μ) ((analyticAt_pi_iff.1 analyticAt_id _).pow μ)
  have a1 := analytic_at_option_elim (Y := Y) (x := fun _ _ => 0) analyticAt_id analyticAt_const
  have a0 : (fun o : Option Y => o.elim (0 : ℂ) fun _ => (0 : ℂ)) = 0 := funext fun o => by cases o <;> rfl
  obtain ⟨g, g1, -, g2⟩ := (hP.comp_of_eq a1 a0).analyticOrderAt_eq_natCast.1 hμ
  have lift_compatibility_of_intertwining := (analyticAt_const (v := (1 : ℂ))).sub ((h1.comp_of_eq a1 a0).mul g1)
  have level_subgroup_of_matrix_and_polynomial : ∀ᶠ u in 𝓝 (0 : ℂ), (W.map (witt_period_evaluation 0)).eval (0 + u) =
      (u - 0) ^ μ • (1 - q (fun o => o.elim u fun _ => 0) * g u) := by
    filter_upwards [(tendsto_div_zero_of_mul_lt_denominator a1 a0).eventually h3, g2] with u e1 e2
    have spe_100 : u ^ μ = q (fun o => o.elim u fun _ => 0) * P (fun o => o.elim u fun _ => 0) + W.eval₂ (witt_period_evaluation 0) u := e1
    have finite_prime_condition_of_max_valuation_diff : P (fun o => o.elim u fun _ => 0) = (u - 0) ^ μ * g u := e2
    rw [eval_map, zero_add, smul_eq_mul]
    linear_combination -spe_100 - q (fun o => o.elim u fun _ => 0) * finite_prime_condition_of_max_valuation_diff
  have polynomial_bound_of_joint_filtration : W.map (witt_period_evaluation 0) = 0 := by_contra fun h => by
    have := (natCast_le_analyticOrderAt (analytic_at_shifted_polynomial _ 0)).2 ⟨_, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩
    rw [analytic_order_translate_eq_root_multiplicity h, Nat.cast_le, le_rootMultiplicity_iff h] at this
    exact (degree_map_le.trans_lt h2).not_ge (by simpa using degree_le_of_dvd this h)
  have determinant_bounds_of_local_subgroups := (lift_compatibility_of_intertwining.frequently_zero_iff_eventually_zero.1 (((level_subgroup_of_matrix_and_polynomial.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    eventually_mem_nhdsWithin).mono fun u e => (mul_eq_zero.1 (e.1.symm.trans (by simp [polynomial_bound_of_joint_filtration]))).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 e.2))).frequently).self_of_nhds
  refine ⟨q, X ^ μ - W, monic_X_pow_sub h2, by simp [polynomial_bound_of_joint_filtration], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have continuous_polynomial_of_lie_reduction : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := determinant_bounds_of_local_subgroups
  simp [a0, e] at continuous_polynomial_of_lie_reduction

end

theorem analytic_power_at_zero (e : ℕ) : AnalyticAt ℂ (fun t : ℂ => t ^ e) 0 := analyticAt_id.pow e

theorem eval_weighted_homogeneous_scale (a : ℕ → analytic_on_complex_ball ℂ) (w : ℕ → ℕ) (s : Finset ℕ) (hw : ∀ j ∈ s, 0 < w j)
    (h : ∃ j ∈ s, ¬ ∀ᶠ t in 𝓝 0, witt_period_evaluation t (a j) = 0) : ∃ (e r : ℕ) (b : ℕ → analytic_on_complex_ball ℂ), e ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ j ∈ s, witt_period_evaluation (t ^ e) (a j) = t ^ (r * w j) * witt_period_evaluation t (b j)) ∧ (∃ j ∈ s, witt_period_evaluation 0 (b j) ≠ 0) ∧
      ∀ j, a j = 0 → b j = 0 := by
  classical
  choose! n g g1 g2 lift_compatibility_of_intertwining using fun j => (analytic_at_witt_period_evaluation (a j) analyticAt_id rfl).exists_eventuallyEq_pow_smul_nonzero_iff.2
  obtain ⟨k, hk, hm⟩ := (s.filter fun j => ¬ ∀ᶠ t in 𝓝 0, witt_period_evaluation t (a j) = 0).exists_min_image (fun j => (n j : ℚ) / w j)
    (h.imp fun j => Finset.mem_filter.2)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := Finset.mem_filter.1 hk
  have e0 := (hw k shifted_commutator_sandwich_eq_zero).ne'
  refine ⟨w k, n k, fun j => if h : ∀ᶠ t in 𝓝 0, witt_period_evaluation t (a j) = 0 then 0 else ⟨fun t => t ^ (w k * n j - n k * w j) *
    g j (t ^ w k), (analytic_power_at_zero _).mul ((g1 j h).comp_of_eq (analytic_power_at_zero _) (zero_pow e0))⟩, e0,
    (eventually_all_finset s).2 fun j hj => ?_, ⟨k, shifted_commutator_sandwich_eq_zero, ?_⟩, fun j e => dif_pos (by simp [e])⟩
  · beta_reduce
    split_ifs with h
    · simpa using (tendsto_div_zero_of_mul_lt_denominator (analytic_power_at_zero _) (zero_pow e0)).eventually h
    have h1 := hm j (Finset.mem_filter.2 ⟨hj, h⟩)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (hw k shifted_commutator_sandwich_eq_zero)) (Nat.cast_pos.2 (hw j hj)), mul_comm (n j : ℚ)] at h1
    refine ((tendsto_div_zero_of_mul_lt_denominator (analytic_power_at_zero _) (zero_pow e0)).eventually (lift_compatibility_of_intertwining j h)).mono fun t e => e.trans ?_
    show (t ^ w k - 0) ^ n j * _ = _ * (_ * _)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by exact_mod_cast h1), sub_zero, pow_mul]
  · beta_reduce
    rw [dif_neg mul_106]
    show (0 : ℂ) ^ _ * _ ≠ 0
    rw [mul_comm (w k), Nat.sub_self, pow_zero, one_mul, zero_pow e0]
    exact g2 k mul_106

theorem exists_lift_of_jacobian_ne_zero (wd : filtration_degree_additivity) (m : ℕ) : ∀ (W : (analytic_on_complex_ball ℂ)[X]) (c : ℂ), (W.map (witt_period_evaluation 0)).rootMultiplicity c = m + 1 →
    ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, W.eval₂ (witt_period_evaluation (s ^ e)) (y s) = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro W c hc
  obtain ⟨q, singleton_height_bound_iff, h1, h2, h3⟩ := adjoin_embedding_of_generators wd (analytic_at_eval_two_witt_period W (x := fun w : Option Unit → ℂ => w (some ())) (y := fun w => c + w none)
    (analyticAt_pi_iff.1 analyticAt_id _) rfl (analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id _)))
    (μ := m + 1) (by
      rw [← hc, ← analytic_order_translate_eq_root_multiplicity fun e => by simp [e] at hc]
      simp only [eval_map]; rfl)
  have d1 : singleton_height_bound_iff.natDegree = m + 1 := by rw [← h1.natDegree_map (witt_period_evaluation 0), h2, natDegree_X_pow]
  have u1 : AnalyticAt ℂ (fun (s : ℂ) (_ : Unit) => s) 0 := analyticAt_pi_iff.2 fun _ => analyticAt_id
  obtain ⟨a, ha⟩ : ∃ a : analytic_on_complex_ball (Unit → ℂ), singleton_height_bound_iff.coeff m + (m + 1 : ℕ) * a = 0 :=
    ⟨-singleton_height_bound_iff.coeff m * ⟨fun _ => ((m + 1 : ℕ) : ℂ)⁻¹, analyticAt_const⟩, Subtype.ext (funext fun x => by
      show (singleton_height_bound_iff.coeff m).1 x + ((m + 1 : ℕ) : ℂ) * (-(singleton_height_bound_iff.coeff m).1 x * _) = 0
      field_simp; ring)⟩
  obtain ⟨is_adjoint_weight_basis, analytic_tensor_entry⟩ : ∃ U, U = (taylor a singleton_height_bound_iff).map (exists_simple_lie_algebra_realization u1 rfl) := ⟨_, rfl⟩
  have ad_cube_apply_eq_ad_apply : (taylor a singleton_height_bound_iff).Monic := (leadingCoeff_taylor _ _).trans h1
  have d3 : is_adjoint_weight_basis.natDegree = m + 1 := by rw [analytic_tensor_entry, ad_cube_apply_eq_ad_apply.natDegree_map, natDegree_taylor, d1]
  have curve_point_vanishing_of_fiber_hypotheses : is_adjoint_weight_basis.coeff m = 0 := by
    rw [analytic_tensor_entry, coeff_map, taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le _ _).trans_lt (by omega))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add, add_comm 1 m, Nat.choose_self,
      Nat.choose_succ_self_right, (d1 ▸ h1.coeff_natDegree : singleton_height_bound_iff.coeff (m + 1) = 1), Nat.cast_one, one_mul, mul_one,
      pow_zero, pow_one, ha, map_zero]
  suffices H : ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, is_adjoint_weight_basis.eval₂ (witt_period_evaluation (s ^ e)) (y s) = 0 by
    obtain ⟨e, y, e0, mixed_anticommutator_eq_scaled_delta, y2⟩ := H
    have mem_subfield_of_algebraic_sequence := u1.comp_of_eq (analytic_power_at_zero e) (zero_pow e0)
    have triple_sub_one_mul_eq_zero : (fun _ : Unit => (0 : ℂ) ^ e) = 0 := funext fun _ => zero_pow e0
    have h_le_4472 := mixed_anticommutator_eq_scaled_delta.add (analytic_at_witt_period_evaluation a mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero)
    have distinguished_value_2 : ∀ᶠ s in 𝓝 0, singleton_height_bound_iff.eval₂ (witt_period_evaluation fun _ => s ^ e) (y s + witt_period_evaluation (fun _ => s ^ e) a) = 0 := y2.mono fun s e => by
      rwa [analytic_tensor_entry, eval₂_map, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at e
    have h_loc_9460 := distinguished_value_2.self_of_nhds
    rw [← eval_map, show singleton_height_bound_iff.map (witt_period_evaluation fun _ => (0 : ℂ) ^ e) = _ from triple_sub_one_mul_eq_zero ▸ h2, eval_pow, eval_X] at h_loc_9460
    refine ⟨e, _, e0, (analyticAt_const (v := c)).add h_le_4472, (((tendsto_div_zero_of_mul_lt_denominator (analytic_at_option_elim h_le_4472 mem_subfield_of_algebraic_sequence) (funext fun o => by
      cases o; exacts [eq_zero_of_pow_eq_zero h_loc_9460, zero_pow e0])).eventually h3).and distinguished_value_2).mono fun s e => ?_⟩
    exact (mul_eq_zero.1 (e.1.2.symm.trans e.2)).resolve_left e.1.1
  by_cases h0 : ∀ᶠ t in 𝓝 0, witt_period_evaluation t (is_adjoint_weight_basis.coeff 0) = 0
  · exact ⟨1, fun _ => 0, one_ne_zero, analyticAt_const, by simpa [eval₂_at_zero] using h0⟩
  obtain ⟨e, r, b, e0, evr_100, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, def_100⟩ := eval_weighted_homogeneous_scale is_adjoint_weight_basis.coeff (fun j => m + 1 - j) (Finset.range (m + 1))
    (fun j hj => Nat.sub_pos_of_lt (Finset.mem_range.1 hj)) ⟨0, by simp, h0⟩
  obtain ⟨polynomial_differential_condition_15, invariant_period_coefficient⟩ : ∃ U : (analytic_on_complex_ball ℂ)[X], U = X ^ (m + 1) + ∑ j : Fin (m + 1), C (b j) * X ^ (j : ℕ) := ⟨_, rfl⟩
  have number_field_polynomial_data_2 : (polynomial_differential_condition_15.map (witt_period_evaluation 0)).IsMonicOfDegree (m + 1) := by
    have := monic_X_pow_add (degree_sum_fin_lt fun j : Fin (m + 1) => b j)
    refine ⟨?_, invariant_period_coefficient ▸ this.map _⟩
    rw [invariant_period_coefficient, this.natDegree_map, natDegree_add_eq_left_of_degree_lt ((degree_sum_fin_lt _).trans_eq
      (degree_X_pow _).symm), natDegree_X_pow]
  have integer_ring_criterion_of_saturation : ∀ j < m + 1, (polynomial_differential_condition_15.map (witt_period_evaluation 0)).coeff j = witt_period_evaluation 0 (b j) := fun j hj => by
    rw [coeff_map, invariant_period_coefficient, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j]
    simp [coeff_X_pow, hj.ne, hj, Nat.lt_succ_iff.1 hj]
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_root (polynomial_differential_condition_15.map (witt_period_evaluation 0)) (natDegree_pos_iff_degree_pos.1 (number_field_polynomial_data_2.1 ▸ m.succ_pos)).ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos number_field_polynomial_data_2.2.ne_zero).2 hc').ne'
  obtain ⟨e', z, e1, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ih n (not_le.1 fun l => mul_106 (by
    have a1 := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C c').pow (m + 1)) number_field_polynomial_data_2.2
      ((le_rootMultiplicity_iff number_field_polynomial_data_2.2.ne_zero).1 (hn ▸ Nat.succ_le_succ l)) (by simp [number_field_polynomial_data_2.1])
    have a2 := integer_ring_criterion_of_saturation m m.lt_succ_self
    rw [def_100 m curve_point_vanishing_of_fiber_hypotheses, a1, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at a2
    rw [← integer_ring_criterion_of_saturation k (Finset.mem_range.1 shifted_commutator_sandwich_eq_zero), a1, show c' = 0 by simpa [Nat.cast_add_one_ne_zero] using a2]
    simp [coeff_X_pow, (Finset.mem_range.1 shifted_commutator_sandwich_eq_zero).ne])) polynomial_differential_condition_15 c' hn
  refine ⟨e' * e, fun s => (s ^ e') ^ r * z s, mul_ne_zero e1 e0, ((analytic_power_at_zero e').pow r).mul map_zeta_ratio_inv_action,
    (((tendsto_div_zero_of_mul_lt_denominator (analytic_power_at_zero _) (zero_pow e1)).eventually evr_100).and determinant_product_equations_of_fintype).mono fun s h => ?_⟩
  beta_reduce
  rw [pow_mul]
  generalize s ^ e' = t at h
  refine Eq.trans ?_ (mul_eq_zero_of_right ((t ^ r) ^ (m + 1)) h.2)
  conv_lhs => rw [eval₂_eq_sum_range, d3, Finset.sum_range_succ, add_comm, mul_pow,
    (d3 ▸ (analytic_tensor_entry ▸ ad_cube_apply_eq_ad_apply.map _ : is_adjoint_weight_basis.Monic).coeff_natDegree : is_adjoint_weight_basis.coeff (m + 1) = 1), map_one, one_mul]
  rw [invariant_period_coefficient, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j, eval₂_add, eval₂_finsetSum, mul_add, Finset.mul_sum,
    eval₂_X_pow]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
  rw [h.1 j hj, eval₂_mul, eval₂_C, eval₂_X_pow, pow_mul, ← pow_sub_mul_pow (t ^ r) (Finset.mem_range.1 hj).le]
  ring

end PolynomialMatrix_4.C
