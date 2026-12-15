import P.EvalComplexityBound_M23227
import P.IntegralLieBracketBasis_M19799
import P.ScaledMulMemFiltration_M32929
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.coordinate_relation_set
open Matrix finite_scale_index.L
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]
section
variable (u : (scaled_mul_mem_filtration L K).det ≠ 0)
include u
theorem rep (φ : complex_coordinate_condition n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = φ x := ⟨(scaled_mul_mem_filtration L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem faithful_killing_representation {y : complex_coordinate_condition n K} (h : ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem ad_int_cast_real {y : complex_coordinate_condition n K} (h : ad L K y = 0) : y = 0 := faithful_killing_representation u fun x => by rw [dot_killing_mul_vec_eq_trace_2, h, mul_zero, trace_zero]
theorem paired_bounds_of_parity_reduction {δ : transform_compatible n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ matrix_to_derivation_polynomial L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (exists_endomorphism_of_transcendence_basis fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, d, ad_mul_vec_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem exists_ad_sq_mul_vec_eq {e : complex_coordinate_condition n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := faithful_killing_representation u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, ad_skew_adjoint, ad_skew_adjoint, neg_neg] at this
  refine p ?_
  rw [← hy, dot_killing_mul_vec_eq_trace_2, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (nilpotent_mul_of_commuting_commutator K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [ad_mul_vec_eq_commutator, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, z, ad_zero_2])))).eq_zero
end
theorem exists_fixed_sl_triple (u : (scaled_mul_mem_filtration L K).det ≠ 0) {e : complex_coordinate_condition n K} (h : IsNilpotent (ad L K e)) {s : transform_compatible n K} (hs : SurjectiveParabolicLieEndomorphism L s)
    (is_semisimple_ad_of_commuting : Module.End.IsSemisimple (toLin' s)) (matrix_transform_bound_mono_1 : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.exists_integral_commutator_expansion, matrix_transform_bound_mono_1]
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := exists_ad_sq_mul_vec_eq u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_invariant_complement_to_kernel is_semisimple_ad_of_commuting (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := eva_104 (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (definable_formula_exists_arrays _ (sub_mem (bracket_quadratic_form_le w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, matrix_transform_bound_mono_1, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, determinant_product_equations_of_fintype]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, ad_mul_vec_eq_commutator, add_sub_cancel]
  rw [ht] at map_zeta_ratio_inv_action
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← ad_smul_of_comm_ring, sub_eq_add_neg, ← ad_neg_2, ← map_zeta_ratio_inv_action, ad_mul_vec_eq_commutator, add_sub_cancel]
  have add_le_mul_add_div : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (pow_succ_mul_commutator r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, mixed_anticommutator_eq_scaled_delta⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [add_le_mul_add_div, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [add_le_mul_add_div, ht, ad_mul_vec_self_1]⟩
  have mixed_anticommutator_eq_scaled_delta : ad L K e *ᵥ y = 0 := mixed_anticommutator_eq_scaled_delta
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, mixed_anticommutator_eq_scaled_delta, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [ad_mul_vec_eq_neg_swap, map_zeta_ratio_inv_action, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.exists_integral_commutator_expansion t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev OrbitChartFamily (n : ℕ) (K : Type) [Field K] := complex_coordinate_condition n K →ₗ[K] transform_compatible n K
def left_mul_linear_map : transform_compatible n K →ₗ[K] Module.End K (OrbitChartFamily n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def mem_theta_addition_law_iff : transform_compatible n K →ₗ[K] Module.End K (OrbitChartFamily n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def ad_commutes_with_local_operators : transform_compatible n K →ₗ[K] Module.End K (OrbitChartFamily n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem left_mul_apply (A : transform_compatible n K) (β x) : left_mul_linear_map A β x = A * β x := rfl
theorem right_mul_apply (A : transform_compatible n K) (β x) : mem_theta_addition_law_iff A β x = β x * A := rfl
theorem matrix_pullback_apply (A : transform_compatible n K) (β x) : ad_commutes_with_local_operators A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem eq_of_agree_on_eigenspaces {a b : Module.End K (OrbitChartFamily n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem minimal_polynomial_matrix_identity : CommutingMultiplicative (left_mul_linear_map (n := n) (K := K)) := ⟨eq_of_agree_on_eigenspaces fun _ _ => by rw [left_mul_apply, one_mul]; rfl, fun _ => eq_of_agree_on_eigenspaces fun _ _ => by
  simp only [Module.End.mul_apply, left_mul_apply, mul_assoc]⟩
theorem differential_matrix_identity_1 : CommutingMultiplicative (mem_theta_addition_law_iff (n := n) (K := K)) := ⟨eq_of_agree_on_eigenspaces fun _ _ => by rw [right_mul_apply, mul_one]; rfl, fun c => eq_of_agree_on_eigenspaces fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, right_mul_apply, mul_assoc]⟩
theorem matrix_difference_condition : CommutingMultiplicative (ad_commutes_with_local_operators (n := n) (K := K)) := ⟨eq_of_agree_on_eigenspaces fun _ _ => by rw [matrix_pullback_apply, one_mulVec]; rfl, fun c => eq_of_agree_on_eigenspaces fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrix_pullback_apply, mulVec_mulVec]⟩
theorem left_mul_commutes_with_right_action (a b : transform_compatible n K) : Commute (left_mul_linear_map a) (ad_commutes_with_local_operators b) :=
  show left_mul_linear_map a * ad_commutes_with_local_operators b = ad_commutes_with_local_operators b * left_mul_linear_map a from eq_of_agree_on_eigenspaces fun _ _ => by simp only [Module.End.mul_apply, left_mul_apply, matrix_pullback_apply]
theorem left_mul_commutes_with_matrix_operator (a b : transform_compatible n K) : Commute (left_mul_linear_map a) (mem_theta_addition_law_iff b) :=
  show left_mul_linear_map a * mem_theta_addition_law_iff b = mem_theta_addition_law_iff b * left_mul_linear_map a from eq_of_agree_on_eigenspaces fun _ _ => by simp only [Module.End.mul_apply, left_mul_apply, right_mul_apply, mul_assoc]
theorem local_operators_commute (a b : transform_compatible n K) : Commute (ad_commutes_with_local_operators a) (mem_theta_addition_law_iff b) :=
  show ad_commutes_with_local_operators a * mem_theta_addition_law_iff b = mem_theta_addition_law_iff b * ad_commutes_with_local_operators a from eq_of_agree_on_eigenspaces fun _ _ => by simp only [Module.End.mul_apply, right_mul_apply, matrix_pullback_apply]
theorem exists_semisimple_nilpotent_decomposition {g : transform_compatible n K} (hg : Lie.ProductFieldAutomorphism L g) : ∃ s N : transform_compatible n K, Lie.ProductFieldAutomorphism L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, dot_product_singleton_words, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, ad_cube_apply_eq_ad_apply, rfl⟩ := k m m1
  obtain ⟨s, mul_vec_eq_zero_of_det_ne_zero, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := dot_product_singleton_words
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self ad_cube_apply_eq_ad_apply
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute mul_vec_eq_zero_of_det_ne_zero c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_nilpotent_log_of_unipotent j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [power_growth_estimate_of_le_pow, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := polynomial_bound_by_sixth_power s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := commuting_nilpotent_derivation_reduction (minimal_polynomial_matrix_identity (n := n) (K := K)) matrix_difference_condition differential_matrix_identity_1
    left_mul_commutes_with_right_action
    left_mul_commutes_with_matrix_operator
    local_operators_commute s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := matrix_to_derivation_polynomial L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, mul_vec_eq_zero_of_det_ne_zero, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply] at this

theorem witt_lift_condition_holds : witt_coordinate_lift_condition := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration L S).det = ((scaled_mul_mem_filtration L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm
  have u : (scaled_mul_mem_filtration L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := exists_semisimple_nilpotent_decomposition hg
  obtain ⟨y, rfl⟩ := paired_bounds_of_parity_reduction u a7
  have auxiliary_polynomial_substitution_1 : s *ᵥ y = y := sub_eq_zero.1 (ad_int_cast_real u (by rw [ad_sub_1, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans iterate_ack_le_higher_ack)))
  obtain ⟨h, f, r⟩ := exists_fixed_sl_triple u le_one_sub_inv_mul a1.2 a2 auxiliary_polynomial_substitution_1
  exact ⟨s, y, h, f, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, auxiliary_polynomial_substitution_1, r⟩

end finite_scale_index.growth_subalgebra.coordinate_relation_set
