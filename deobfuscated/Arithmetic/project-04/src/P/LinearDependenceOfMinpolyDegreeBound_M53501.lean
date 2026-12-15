import P.IterateGrowthBounds_M33989
import P.MRingComplexityFiltration_M06916
set_option autoImplicit false

namespace UniformPoints_1.PolynomialSubstitution.W
open MvPolynomial UniformPoints_1.PolynomialSubstitution.IntegralFieldRealization
open Fintype (card)

theorem linear_dependence_of_minpoly_degree_bound (lin : UniformPoints_1.intermediate_field_elimination_condition_1) : UniformPoints_1.W.valuation_extension_condition_17 := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => UniformPoints_1.W.has_normalized_inverse_data.mono (j := 4)
    (.mul .exists_exponential_counting_parameters (.mul (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.resolution_step_of_smooth .measure_singleton_eq_zero)) (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.resolution_step_of_smooth .measure_singleton_eq_zero)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have frame_residual : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have mixed_anticommutator_eq_scaled_delta : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have norm_sq_mul_pow_le_sum_of_squares : ∀ t, (exists_subst_hom_preserving_constant t N).totalDegree ≤ n ∧ ∀ α, ((exists_subst_hom_preserving_constant t N).coeff α).totalDegree ≤ n := fun t => nested_polynomial_degree_bound.polynomial_intertwine_of_linear (by
    rintro (i | i | i)
    exacts [total_degree_X_and_coeff_le_one i, tot_100 _ (totalDegree_X i).le, tot_100 _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (exists_subst_hom_preserving_constant t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (exists_partial_specialization_lift a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → exists_subst_hom_preserving_constant t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (exists_subst_hom_preserving_constant t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (norm_sq_mul_pow_le_sum_of_squares t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (norm_sq_mul_pow_le_sum_of_squares t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := mat_100 (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', h_le_5460, h_le_1653⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨evr_100, blm_100⟩ := exists_exponential_counting_parameters frame_residual (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (mixed_anticommutator_eq_scaled_delta _ _ le_rfl (by omega)))
    (h_le_5460.trans (mixed_anticommutator_eq_scaled_delta _ _ hδ (by omega))) (g1.trans (mixed_anticommutator_eq_scaled_delta _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := support_bound_of_total_degree_le N F F' G hN (fun β => (f2 β).1) (fun β m => ((h_le_1653 β).1 m).trans hδ) (fun β => (g2 β).1) evr_100 blm_100
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), exists_subst_hom_preserving_constant t N = C (exists_generic_point_of_prime F c) * exists_generic_point_of_prime G (fun α => exists_generic_point_of_prime F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = finrank_le_sum_local_contributions F c z * finrank_le_sum_local_contributions G (fun α => finrank_le_sum_local_contributions F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (exists_generic_point_of_prime F c) * exists_generic_point_of_prime G fun α => exists_generic_point_of_prime F' (P α)) = finrank_le_sum_local_contributions F c z * finrank_le_sum_local_contributions G (fun α => finrank_le_sum_local_contributions F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, aeval_generic_polynomial_1]
      exact congrArg₂ (· * finrank_le_sum_local_contributions G · a) (aeval_generic_polynomial_1 (RingHom.id k) c z) (funext fun α => aeval_generic_polynomial_1 (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => exists_endomorphism_of_transcendence_basis fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, coefficient_degree_condition δ (exists_generic_point_of_prime G fun α => exists_generic_point_of_prime F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * finrank_le_sum_local_contributions F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * finrank_le_sum_local_contributions F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((exists_generic_point_of_prime G fun α => exists_generic_point_of_prime F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (coeff_single_one_mul_2 _ ⟨α, m⟩)).trans_le (total_degree_le_of_support_sum_le _ fun β => (h_le_1653 β).1)
      · simp [eq_zero_of_recursive_divisibility _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (exists_bounded_degree_coefficients (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (eq_zero_of_recursive_divisibility _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [flat_step_of_bounded_projectors, coeff_single_one_mul_2, aeval_generic_polynomial_1, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨exists_generic_point_of_prime F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← coeff_single_one_mul_2 c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (exists_generic_point_of_prime G fun α => exists_generic_point_of_prime F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (exists_generic_point_of_prime G) (funext fun α => sum_coeff_eq_of_support_subset fun β b => (h_le_1653 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (sum_coeff_eq_of_support_subset fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, sum_coeff_eq_of_support_subset s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end UniformPoints_1.PolynomialSubstitution.W
