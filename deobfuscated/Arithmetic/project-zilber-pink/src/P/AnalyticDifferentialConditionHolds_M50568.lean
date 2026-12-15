import Mathlib
import P.CoeffNoneEqEval_M40251
import P.HomogeneousIdealVanishesSmul_M92753
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open MvPolynomial
theorem analytic_differential_condition_holds_7 : analytic_differential_condition_12 := by
  intro A κ _ sequence_index_bound θ 𝒰 c₀ hc
  have hπ : (∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous 𝒰.card := by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i
  set D : MvPolynomial κ ℂ := X c₀ * ∏ k ∈ 𝒰, X k with hD
  have h_loc_17854 : D.IsHomogeneous (1 + 𝒰.card) := (isHomogeneous_X ℂ c₀).mul hπ
  have eva_108 : ∀ T ∈ coordinate_locus sequence_index_bound θ 𝒰, θ T c₀ ≠ 0 := fun T h => Finset.prod_ne_zero_iff.1 h.2 _ hc
  have h_loc_18705 : ∀ T, eval (θ T) D = θ T c₀ * ∏ k ∈ 𝒰, θ T k := fun T => by simp [hD]
  have h_loc_8305 : ∀ j, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + 𝒰.card) ∧
      ∀ T ∈ coordinate_locus sequence_index_bound θ 𝒰, eval (θ T) Q = eval (θ T) D * coe_div_eq_coeff_div θ c₀ 𝒰 T j := by
    rintro (_ | k)
    · refine ⟨X c₀ ^ (1 + 𝒰.card), isHomogeneous_X_pow _ _, fun T h => ?_⟩
      rw [h_loc_18705, mul_assoc, show coe_div_eq_coeff_div θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl,
        mul_div_cancel₀ _ h.2, map_pow, eval_X, pow_add, pow_one]
    · refine ⟨X k * ∏ k ∈ 𝒰, X k, (isHomogeneous_X ℂ k).mul hπ, fun T h => ?_⟩
      rw [h_loc_18705, mul_right_comm, show coe_div_eq_coeff_div θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, mul_div_cancel₀ _ (eva_108 T h)]
      simp
  have nonvanishing_on_closed_ball_of_frequently : ∀ f : MvPolynomial (Option κ) ℂ, ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous ((1 + 𝒰.card) * n) ∧
      ∀ T ∈ coordinate_locus sequence_index_bound θ 𝒰, eval (θ T) Q = eval (θ T) D ^ n * eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun T _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨n', Q, h3, h4⟩ := hq
      refine ⟨n + n', P * D ^ n' + D ^ n * Q, by
        rw [mul_add]; exact (h1.mul (h_loc_17854.pow n')).add ((h_loc_17854.pow n).mul h3), fun T h => ?_⟩
      simp only [map_add, map_mul, map_pow, h2 T h, h4 T h]
      ring
    | mul_X p j hp =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨Q, h3, h4⟩ := h_loc_8305 j
      refine ⟨n + 1, P * Q, by rw [mul_add, mul_one]; exact h1.mul h3, fun T h => ?_⟩
      simp only [map_mul, h2 T h, h4 T h, eval_X]
      ring
  have hilbert_function_bounds : ∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.exists_valuation_comparison_family θ, ∀ T ∈ sequence_index_bound,
      (Φ T ≠ 0 ↔ T ∈ coordinate_locus sequence_index_bound θ 𝒰 ∧ eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) f ≠ 0) := fun f => by
    obtain ⟨n, Q, h1, h2⟩ := nonvanishing_on_closed_ball_of_frequently f
    refine ⟨fun T => eval (θ T) (D * Q), ⟨_, _, h_loc_17854.mul h1, fun _ => trivial, rfl⟩, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [map_mul (eval (θ T)) D, mul_ne_zero_iff] at h
      have hO : T ∈ coordinate_locus sequence_index_bound θ 𝒰 := ⟨hT, right_ne_zero_of_mul (h_loc_18705 T ▸ h.1)⟩
      exact ⟨hO, right_ne_zero_of_mul (h2 T hO ▸ h.2)⟩
    · have h3 : eval (θ T) D ≠ 0 := h_loc_18705 T ▸ mul_ne_zero (eva_108 T h.1) h.1.2
      simp only [map_mul (eval (θ T)) D, h2 T h.1]
      exact mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ h3) h.2)
  refine ⟨hilbert_function_bounds, fun h_loc_2541 W hW ⟨adjoint_relation_of_local_coordinates, adj_101⟩ => ?_⟩
  have dehomogenize_ne_zero_of_is_homogeneous : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → ∀ T ∈ coordinate_locus sequence_index_bound θ 𝒰,
      (eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) (rename some P) = 0 ↔ eval (θ T) P = 0) := fun k P hP T h => by
    rw [eval_rename, show coe_div_eq_coeff_div θ c₀ 𝒰 T ∘ some = (θ T c₀)⁻¹ • θ T from funext fun k => div_eq_inv_mul _ _, homogeneous_ideal_vanishes_smul hP,
      mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero (eva_108 T h)))]
  have hmem : ∀ f, f ∈ vanishingIdeal ℂ (coe_div_eq_coeff_div θ c₀ 𝒰 '' (W ∩ coordinate_locus sequence_index_bound θ 𝒰)) ↔
      ∀ T ∈ W ∩ coordinate_locus sequence_index_bound θ 𝒰, eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) f = 0 := fun f =>
    ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, by rintro h _ ⟨T, hT, rfl⟩; exact h T hT⟩
  obtain ⟨𝒯, h_arg_3353, h_loc_4569⟩ := hW.1
  have h_loc_22594 : ∀ T ∈ W, T ∈ sequence_index_bound := fun T h => (h_loc_4569 ▸ h : T ∈ {τ ∈ sequence_index_bound | ∀ f ∈ 𝒯, f τ = 0}).1
  refine ⟨vanishingIdeal ℂ (coe_div_eq_coeff_div θ c₀ 𝒰 '' (W ∩ coordinate_locus sequence_index_bound θ 𝒰)), ⟨fun h => ?_, fun {f f'} h => ?_⟩, fun z hz => ?_,
    fun T hT => ⟨fun h => ?_, fun h f hf => (hmem f).1 hf T ⟨h, hT⟩⟩⟩
  · simpa using (hmem 1).1 (h ▸ Submodule.mem_top) adjoint_relation_of_local_coordinates adj_101
  · obtain ⟨Φ, h1, h2⟩ := hilbert_function_bounds f
    obtain ⟨Φ', h3, h4⟩ := hilbert_function_bounds f'
    refine (hW.2.2 _ _ ⟨{Φ}, Set.singleton_subset_iff.2 h1, rfl⟩ ⟨{Φ'}, Set.singleton_subset_iff.2 h3, rfl⟩
      fun T hT => ?_).imp (fun h5 => (hmem f).2 fun T hT => by_contra fun abv_100 =>
        (h2 T hT.2.1).2 ⟨hT.2, abv_100⟩ ((h5 hT.1).2 Φ rfl)) fun h5 => (hmem f').2 fun T hT => by_contra fun abv_100 =>
        (h4 T hT.2.1).2 ⟨hT.2, abv_100⟩ ((h5 hT.1).2 Φ' rfl)
    by_cases h5 : Φ T = 0
    · exact Or.inl ⟨h_loc_22594 T hT, fun _ h => h ▸ h5⟩
    · refine Or.inr ⟨h_loc_22594 T hT, fun _ h' => h' ▸ by_contra fun abv_100 => ?_⟩
      obtain ⟨h7, h_loc_9582⟩ := (h2 T (h_loc_22594 T hT)).1 h5
      exact mul_ne_zero h_loc_9582 ((h4 T (h_loc_22594 T hT)).1 abv_100).2 (map_mul (eval _) f f' ▸ (hmem _).1 h T ⟨hT, h7⟩)
  · have hz' : ∀ f, (∀ T ∈ coordinate_locus sequence_index_bound θ 𝒰, eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) f = 0) → eval z f = 0 := fun f h =>
      hz f ((hmem f).2 fun T hT => h T hT.2)
    have map_zeta_ratio_inv_action : z (some c₀) = 1 := by
      have := hz' (X (some c₀) - 1) fun T h => by simp [coe_div_eq_coeff_div, F.exists_intermediate_field_with_indep_generators, eva_108 T h]
      rwa [(eval z).map_sub, eval_X, (eval z).map_one, sub_eq_zero] at this
    have determinant_product_equations_of_fintype : z none * ∏ k ∈ 𝒰, z (some k) = 1 := by
      have := hz' (X none * ∏ k ∈ 𝒰, X (some k) - 1) fun T h => by
        have h1 := eva_108 T h
        have h2 := h.2
        simp only [map_sub, map_mul, map_prod, map_one, eval_X, coe_div_eq_coeff_div, Option.elim, F.exists_intermediate_field_with_indep_generators, Finset.prod_div_distrib,
          Finset.prod_const]
        field_simp
        ring
      rw [(eval z).map_sub, (eval z).map_mul, eval_prod, (eval z).map_one, sub_eq_zero] at this
      simpa only [eval_X] using this
    obtain ⟨T, hT, s, -, h⟩ := h_loc_2541 (z ∘ some) (right_ne_zero_of_mul_eq_one determinant_product_equations_of_fintype) fun k P hP h0 => by
      rw [← eval_rename]
      exact hz' _ fun T hT => (dehomogenize_ne_zero_of_is_homogeneous k P hP T hT).2 (h0 T hT.1)
    have h1 : ∀ k, z (some k) = s * θ T k := congrFun h
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
    have h2 : ∏ k ∈ 𝒰, θ T k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one determinant_product_equations_of_fintype)
    have h3 : s ^ 𝒰.card * θ T c₀ ^ 𝒰.card = 1 := by rw [← mul_pow, map_zeta_ratio_inv_action, one_pow]
    refine ⟨T, ⟨hT, h2⟩, funext ?_⟩
    rintro (_ | k)
    · refine (div_eq_iff h2).2 ?_
      linear_combination (-θ T c₀ ^ 𝒰.card) * determinant_product_equations_of_fintype + (z none * ∏ k ∈ 𝒰, θ T k) * h3
    · refine (div_eq_iff (right_ne_zero_of_mul_eq_one map_zeta_ratio_inv_action)).2 ?_
      rw [h1]
      linear_combination (-θ T k) * map_zeta_ratio_inv_action
  · rw [h_loc_4569]
    refine ⟨hT.1, fun Φ hΦ => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := h_arg_3353 hΦ
    exact (dehomogenize_ne_zero_of_is_homogeneous k P hP T hT).1 (h _ ((hmem _).2 fun T' hT' => (dehomogenize_ne_zero_of_is_homogeneous k P hP T' hT'.2).2
      ((h_loc_4569 ▸ hT'.1 : T' ∈ {τ ∈ sequence_index_bound | ∀ f ∈ 𝒯, f τ = 0}).2 _ hΦ)))
end

open Module in
theorem exists_separating_subfamily {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have hlo_136 : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, hlo_136])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ


theorem entire_of_exponential_bound {F : ℂ → ℂ} (C C' : ℝ) (n : ℕ) (hC' : 0 ≤ C')
    (h : ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * (C' * Real.exp (C' * u.im)) ^ n) : entire_function_condition F := by
  refine ⟨|C| * C' ^ n + n * C', fun u h1 h2 => (h u h1 h2).trans ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by linarith))) (Real.exp_pos _).le (by positivity)

theorem entire_of_norm_le_mul {F F' H : ℂ → ℂ} (h : entire_function_condition F) (h' : entire_function_condition F') (hH : ∀ u ∈ matrix_point_compatibility, ‖H u‖ ≤ ‖F u‖ * ‖F' u‖) : entire_function_condition H := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  have k : ∀ (A : ℝ) (u : ℂ), A ≤ |C| + |C'| → 1 ≤ u.im →
      A * Real.exp (A * u.im) ≤ (|C| + |C'|) * Real.exp ((|C| + |C'|) * u.im) := fun A u h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (by linarith))) (Real.exp_pos _).le (by positivity)
  refine entire_of_exponential_bound 1 (|C| + |C'|) 2 (by positivity) fun u h1 h2 => (hH u (lt_of_lt_of_le one_pos h2)).trans ?_
  rw [one_mul, sq]
  exact mul_le_mul ((h u h1 h2).trans (k C u (by linarith [le_abs_self C, abs_nonneg C']) h2))
    ((h' u h1 h2).trans (k C' u (by linarith [le_abs_self C', abs_nonneg C]) h2)) (norm_nonneg _) (by positivity)

theorem analytic_differential_condition_94 : analytic_continuation_condition_19 := by
  intro _ analytic_finite_family_condition_1 homogeneous_relation_matrix h_arg_11743 reduction_to_complete_local_rings invariant_analytic_descent g r M c 𝒯 hG 𝒰 h_loc_15676 c₀ hc₀ U ⟨hΓ, h_mem_2487, hx⟩ hU
  classical
  obtain ⟨pri_108, h_le_1258, 𝓗, hH, co_mul_vec_eq_map_of_real_mul_vec, has_deriv_at_radial_eval, h_loc_3150, -⟩ := homogeneous_relation_matrix g r
  set θ : invariant_forms_submodule (g + r) → ℂ := fun v => ∏ k ∈ 𝒰, co M (sym v) k with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ commutator_eq_pairing_smul g r ∧ θ v ≠ 0 := fun v => by rw [h_mem_2487]; rfl
  have h_loc_11688 : θ ∈ 𝓗 := finset_prod_mem _ fun k => h_loc_3150 M k
  have hlo_148 : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem h_loc_11688 k
  let 𝓜 : Subalgebra ℂ (invariant_forms_submodule (g + r) → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : invariant_forms_submodule (g + r) → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v wed_100 => ?_⟩
        simp only [Pi.mul_apply, ← h v wed_100, ← h' v wed_100]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (hlo_148 _)) (𝓗.mul_mem hF' (hlo_148 _)),
          fun v wed_100 => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v wed_100, ← h' v wed_100]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have h_mem_1900 : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v wed_100 => ((hH F).1 hF).1 v ((hmem v).1 wed_100).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v wed_100
    refine ((h_mem_1900 F hF v wed_100).div (h_mem_1900 _ (hlo_148 k) v wed_100) (pow_ne_zero k ((hmem v).1 wed_100).2)).congr ?_
    filter_upwards [U.isOpen.mem_nhds wed_100] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2)]
  have eva_108 : ∀ v ∈ U.Ω, ∀ k ∈ 𝒰, co M (sym v) k ≠ 0 := fun v wed_100 => Finset.prod_ne_zero_iff.1 ((hmem v).1 wed_100).2
  have hsub : ∀ F ∈ 𝓗, F ∈ 𝓜 := fun F hF => ⟨0, F, hF, fun v _ => by simp⟩
  have hinv : ∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜 := fun k hk =>
    ⟨1, _, finset_prod_mem (𝒰.erase k) fun j => h_loc_3150 M j, fun v wed_100 => by
      simp only [pow_one, hθ, ← Finset.mul_prod_erase _ _ hk, inv_mul_cancel_left₀ (eva_108 v wed_100 k hk)]⟩
  have t1 : ∀ F ∈ 𝓗, SublatticeShiftAndTailConditions U F := fun F hF β hβ => by
    obtain ⟨-, C, n, h⟩ := (hH F).1 hF
    obtain ⟨C', h1, h2⟩ := reduction_to_complete_local_rings g r _ U hU β hβ
    exact entire_of_exponential_bound C C' n (by linarith) fun u a b => h _ (hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))) _
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b)
  have t2 : ∀ k ∈ 𝒰, SublatticeShiftAndTailConditions U fun v => (co M (sym v) k)⁻¹ := fun k hk β hβ => by
    obtain ⟨C, n, h⟩ := h_arg_11743 g M 𝒯 hG.field_tower_polynomial_criterion
    obtain ⟨C', h1, h2⟩ := reduction_to_complete_local_rings g r _ U hU β hβ
    refine entire_of_norm_le_mul (bounded_sum_of_polynomial_growth (φ := fun v => (((2 + ‖U.x v‖) ^ (𝒰.card + 1) : ℝ) : ℂ)) 1 (𝒰.card + 1) zero_le_one
      (fun v _ => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]) β hβ)
      (entire_of_exponential_bound (F := fun u => ((‖number_field_evaluation_estimate M (local_component_lifting (sym (β u)))‖⁻¹ : ℝ) : ℂ)) C C' n (by linarith) fun u a b => ?_) fun u hu => ?_
    · have hm := hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))
      have h0 : sym (scalar_tower_polynomial_comparison (local_component_lifting (sym (β u)))) = local_component_lifting (sym (β u)) := sym_of_symmetric hm.2.1
      have := h (scalar_tower_polynomial_comparison (local_component_lifting (sym (β u)))) (by show sym _ ∈ exi_130 g; rw [h0]; exact hm.2) _
        (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b).1
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← h0]
    · have wed_100 := hβ.2.1 hu
      obtain ⟨j, hj⟩ := h_loc_15676.2 none
      have h3 : 0 < ‖number_field_evaluation_estimate M (local_component_lifting (sym (β u)))‖ := norm_pos_iff.2 fun h0 => eva_108 _ wed_100 _ hj (by rw [coeff_none_eq_eval, h0]; rfl)
      have h4 : ‖number_field_evaluation_estimate M (local_component_lifting (sym (β u)))‖ ≤ ‖co M (sym (β u))‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => coeff_none_eq_eval M _ j ▸ norm_le_pi_norm _ _
      have h5 := (theta_norm_bounds (X := theta_coordinate_value_pow_four_transform g r) (θ := co M) (T := sym (β u)) hc₀ ((hmem _).1 wed_100)).2 k hk
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ (norm_pos_iff.2 (eva_108 _ wed_100 k hk)), mul_comm, hx]
      exact h4.trans h5
  have matrix_submodule_bound_combined : ∀ φ ψ, SublatticeShiftAndTailConditions U φ → SublatticeShiftAndTailConditions U ψ → SublatticeShiftAndTailConditions U (φ * ψ) := fun φ ψ h h' β hβ =>
    entire_of_norm_le_mul (h β hβ) (h' β hβ) fun u _ => norm_mul_le _ _
  have integral_base_of_positive_level : SublatticeShiftAndTailConditions U (∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) := Finset.prod_induction _ _ matrix_submodule_bound_combined (t1 1 𝓗.one_mem) t2
  have valuation_of_lie_reduction_1 : ∀ φ ∈ 𝓜, SublatticeShiftAndTailConditions U φ := by
    rintro φ ⟨k, F, hF, h⟩ β hβ
    have h1 : SublatticeShiftAndTailConditions U ((∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) ^ k) := by
      clear h
      induction k with
      | zero => exact t1 1 𝓗.one_mem
      | succ k ih => rw [pow_succ]; exact matrix_submodule_bound_combined _ _ ih integral_base_of_positive_level
    refine entire_of_norm_le_mul (t1 F hF β hβ) (h1 β hβ) fun u hu => le_of_eq ?_
    rw [← norm_mul, ← h _ (hβ.2.1 hu), Pi.pow_apply, Finset.prod_apply, Finset.prod_inv_distrib, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ ((hmem _).1 (hβ.2.1 hu)).2)]
  refine ⟨𝓜, fun F hF => hsub F ((hH F).2 hF), hinv, fun φ hφ => ⟨valuation_of_lie_reduction_1 φ hφ, ?_⟩, fun P f hP ⟨v1, hv1, hch⟩ =>
    ⟨han, ?_, fun p => ⟨hsub _ (co_mul_vec_eq_map_of_real_mul_vec p), hx ▸ 𝓜.mul_mem (hsub _ (h_loc_3150 M (f p))) (hinv _ hc₀)⟩,
      fun φ hφ hi => (invariant_analytic_descent _ _ U P _ hP hU.conn).2 v1 hv1 hch φ (han φ hφ) hi (valuation_of_lie_reduction_1 φ hφ), (invariant_analytic_descent _ _ U P _ hP hU.conn).1⟩⟩
  · obtain ⟨k, F, hF, h⟩ := hφ
    convert analytic_finite_family_condition_1 _ _ (θ * F) pri_108 h_le_1258 ((hH _).1 (𝓗.mul_mem h_loc_11688 hF)).1 using 1
    ext v
    refine ⟨fun wed_100 => ⟨((hmem v).1 wed_100.1).1, mul_ne_zero ((hmem v).1 wed_100.1).2
      (h v wed_100.1 ▸ mul_ne_zero wed_100.2 (pow_ne_zero _ ((hmem v).1 wed_100.1).2))⟩, fun wed_100 => ?_⟩
    have h1 := (hmem v).2 ⟨wed_100.1, left_ne_zero_of_mul wed_100.2⟩
    exact ⟨h1, left_ne_zero_of_mul (h v h1 ▸ right_ne_zero_of_mul wed_100.2)⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (has_deriv_at_radial_eval F hF z) (hlo_148 k)) (𝓗.mul_mem hF (has_deriv_at_radial_eval _ (hlo_148 k) z)), fun v wed_100 => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds wed_100) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v wed_100).differentiableAt (h_mem_1900 _ (hlo_148 k) v wed_100).differentiableAt, ← h v wed_100]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring

end is_admissible_matrix.holds_for_admissible_forms
