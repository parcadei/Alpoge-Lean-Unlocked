import P.ExistsUniformAdjointResidualBound_M47487
import P.ContDiffClmApplyOfContDiff_M00685

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace weierstrass_series_ideal
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem algebraic_independent_of_adjoin_eq_top {P : V → Prop} (h0 : P G.inner_monomial_action) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (cont_diff_at_smul_fderiv_apply : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => cont_diff_at_smul_fderiv_apply c a⟩ h0 he).ge Submodule.mem_top

theorem finrank_le_sum_local_contributions (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.gamma_intertwines A ξ) u

theorem contract_wedge (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.embed_doubled_index ξ X) u)

theorem eval_product_coeff_relation (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.eval_product_coeff_relation ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.inner_monomial_action = T G.inner_monomial_action) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (algebraic_independent_of_adjoin_eq_top G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem exists_column_submatrix_factorization (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.fixed_point_1, G.vanish_at_distinguished_index, G.vanish_at_distinguished_index, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [contract_wedge, map_sub, map_smul, finrank_le_sum_local_contributions, finrank_le_sum_local_contributions, contract_wedge, h]
    rfl

def det_scaled_evaluations_eq_smul {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.inner_monomial_action

theorem initial_coordinate_weight (ξ : Fin 0 → E n →L[ℝ] ℂ) : det_scaled_evaluations_eq_smul G ξ = G.inner_monomial_action := by
  rw [det_scaled_evaluations_eq_smul, List.ofFn_zero]
  rfl

theorem iterated_action_succ {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : det_scaled_evaluations_eq_smul G ξ = G.e (ξ 0) (det_scaled_evaluations_eq_smul G fun j => ξ j.succ) := by
  rw [det_scaled_evaluations_eq_smul, List.ofFn_succ]
  rfl

theorem linear_coeff_vector_map (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (det_scaled_evaluations_eq_smul G ξ) = det_scaled_evaluations_eq_smul G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [initial_coordinate_weight, initial_coordinate_weight, G.fixed_point_1]
  | succ m ih => exact fun ξ => by rw [iterated_action_succ, iterated_action_succ, finrank_le_sum_local_contributions, ih]

theorem linear_coeff_change_of_basis_det {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    det_scaled_evaluations_eq_smul G ζ = C.det • det_scaled_evaluations_eq_smul G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (prod_linear_combinations_eq_det_smul G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.eval_product_coeff_relation x x))) ξ C) G.inner_monomial_action

theorem mem_span_linear_coeff_vectors (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = det_scaled_evaluations_eq_smul G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = det_scaled_evaluations_eq_smul G ξ})
    (Submodule.subset_span ⟨0, 0, (initial_coordinate_weight G _).symm⟩) fun ζ v wed_100 => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = det_scaled_evaluations_eq_smul G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = det_scaled_evaluations_eq_smul G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (iterated_action_succ G (Fin.cons ζ ξ)).symm⟩)
  exact le wed_100

theorem inner_monomial_action (A : E n →L[ℝ] E n) (v : V) : G.q G.inner_monomial_action (G.Γ A v) = (A.det : ℝ) * G.q G.inner_monomial_action v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := exists_dual_coordinate_expansion (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (det_scaled_evaluations_eq_smul G ξ)) = (r : ℂ) • det_scaled_evaluations_eq_smul G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [initial_coordinate_weight, G.vanish_at_distinguished_index]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [iterated_action_succ]
      simp only [contract_wedge, map_sub, map_smul, fun k => eval_product_coeff_relation G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.inner_monomial_action (det_scaled_evaluations_eq_smul G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.inner_monomial_action) (num r ξ)
    have b : ∀ k u, G.q G.inner_monomial_action (G.e (η k) (G.i (X k) u)) = G.q G.inner_monomial_action u := fun k u => by
      have c := G.real_coordinate (X k) G.inner_monomial_action (G.e (η k) u)
      rw [G.vanish_at_distinguished_index, map_zero, ContinuousLinearMap.zero_apply, contract_wedge, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.inner_monomial_action).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.inner_monomial_action).toLinearMap) ?_ (mem_span_linear_coeff_vectors G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.inner_monomial_action (G.Γ A (det_scaled_evaluations_eq_smul G ξ)) = (A.det : ℝ) * G.q G.inner_monomial_action (det_scaled_evaluations_eq_smul G ξ)
  rw [linear_coeff_vector_map]
  by_cases e : r = m
  · subst e
    rw [linear_coeff_change_of_basis_det G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, linear_coeff_change_of_basis_det G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem exi_114 (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine algebraic_independent_of_adjoin_eq_top G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.fixed_point_1, inner_monomial_action]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [finrank_le_sum_local_contributions, G.matrix_intertwines_complexification, G.matrix_intertwines_complexification, ← a, finrank_le_sum_local_contributions]
    rfl

end weierstrass_series_ideal

open weierstrass_series_ideal in
theorem continuous_of_continuous_differential : smooth_map_condition → smooth_antirepresentation_and_pullback_laws := by
  intro opposite_eigenvalues_mul_eq_one n V _ _ _ G
  refine ⟨ext G (G.fixed_point_1 _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, jacobian_common_zero _ fun u => ?_, exists_column_submatrix_factorization G, exi_114 G,
    fun A hA => ⟨(linear_coeff_vector_map G A n derivation_eq_on_transcendence_basis).trans (linear_coeff_change_of_basis_det G derivation_eq_on_transcendence_basis _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((opposite_eigenvalues_mul_eq_one n).1 A hA).1,
      fun w => ?_, fun B g _ => (((opposite_eigenvalues_mul_eq_one n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [finrank_le_sum_local_contributions, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.fixed_point_1, G.fixed_point_1, G.fixed_point_1]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [finrank_le_sum_local_contributions, finrank_le_sum_local_contributions, finrank_le_sum_local_contributions, h]
    rfl
  · refine algebraic_independent_of_adjoin_eq_top G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.fixed_point_1]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [finrank_le_sum_local_contributions]
      exact con_101 G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((opposite_eigenvalues_mul_eq_one n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [ExteriorOperatorData.exists_uniform_adjoint_residual_bound, ExteriorOperatorData.exists_uniform_adjoint_residual_bound, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, exists_column_submatrix_factorization, exists_column_submatrix_factorization]

end ProjectiveVarieties_1.centralizes_rational_vector
