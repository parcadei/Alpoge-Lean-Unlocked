import P.Core_M46214
import P.ExistsUniformTraceBound_M44118
import P.MemWeightFiltrationMono_M01690
import P.WeightSingle_M81211

noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

namespace MvPolynomialCoefficientRing

variable {K : Type} [Field K] {m : ℕ}

def tower_relation_index {m : ℕ} (v : Fin 3) (w : RelationTerm (exponent_vector 2 (m + 1))) : RelationTerm fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def bivariate_to_trivariate_substitution (m : ℕ) (j : Fin 2) (v : Fin 3) : Pol_101 K (exponent_vector 2 (m + 1)) →ₐ[K] Pol_101 K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (tower_relation_index v w) else 0

theorem eval_single_witt_coordinate {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : WittCoordinateLift p (Fin 3) S)
    (Q : Pol_101 K (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (Pi.single j (y v) : WittCoordinateLift p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (bivariate_to_trivariate_substitution m j v Q) := by
  have h : (ev K (exponent_vector 2 (m + 1)) (Pi.single j (y v) : WittCoordinateLift p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (bivariate_to_trivariate_substitution m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, ev_variable, bivariate_to_trivariate_substitution, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, ev_variable]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem coordinate_substitution_on_adjoint_span (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : Mat_100 (exponent_vector 2 (m + 1))) :
    bivariate_to_trivariate_substitution (K := K) m j v (monomial I 1) ∈ weighted_polynomial_subspace p (fun _ : Fin 3 => m + 1) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show finrank_adjoin_le_card_of_galois_labels p 1 (0 : Mat_100 (exponent_vector 2 (m + 1))) = 0 from map_zero _]
    simpa using pow_mem_weighted_polynomial_subspace (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : Pol_101 K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, support_partial_degree_add, MultivariatePolynomials_1.weight_single_1]
    refine mul_mem_filtration_add ?_ ih
    rw [bivariate_to_trivariate_substitution, aeval_X]
    split_ifs with hw
    · have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (tower_relation_index v w) n
      have h_loc_17015 : exists_monic_division_degree_bound p (tower_relation_index v w) = exists_monic_division_degree_bound p w := rfl
      simpa [h_loc_17015] using h
    · rw [zero_pow hn]
      exact zero_mem _

end MvPolynomialCoefficientRing
open MvPolynomialCoefficientRing

theorem polynomial_extension_hypothesis_holds : polynomial_extension_hypothesis := by
  classical
  intro to_homogeneous_elimination_data exists_weighted_homogeneous_monic_relation p _ K _ r m N G k v e g P hk hP wed_100 hg
  obtain ⟨ψ, h_loc_18362, h_loc_2922, h_loc_18912⟩ := to_homogeneous_elimination_data p K r m v e
  obtain ⟨h_loc_18111, h_le_3676⟩ := exists_weighted_homogeneous_monic_relation p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have h_loc_23798 : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have h_loc_15795 : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : Pol_101 K fun _ : bid_100 r => m + 1} {γ γ' : ℝ}, Q ∈ weight_filtration_1 p _ K 1 γ → γ ≤ γ' →
      Q ∈ weight_filtration_1 p _ K 1 γ' := fun h hγ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ
  have hI0 : ∀ I : Mat_100 (exponent_vector 2 (m + 1)), 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := fun I => degree_nonneg_of_effective
      (fun _ => zero_le_one) I
  rw [h_loc_18912 P, exists_eval_sub_eq_sum _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← map_coordinate_eval ψ, eval_single_witt_coordinate (![0, 1, 0] v) v (triple_witt_coordinates p K r m)]
  have h_loc_19178 : D p K I P ∈ weight_filtration_1 p _ K 1 N :=
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hP) a ha).trans (by linarith [hI0 I])
  have h_mem_1346 := h_loc_18111 v ((e : ℕ) + 1) N (D p K I P) hN h_loc_19178
  have h_loc_24475 := coordinate_substitution_on_adjoint_span (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I
  · by_cases hIN : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ N
    · have h_loc_13536 : ev K _ (triple_witt_coordinates p K r m) (bivariate_to_trivariate_substitution m (![0, 1, 0] v) v (monomial I 1)) ∈
          associated_submodule_2 p K (m + 1) k (triple_witt_coordinates p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (triple_witt_coordinates p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h_loc_24475 a ha).symm ▸ h1
        · refine mem_iff_support_weight_le.2 fun a ha => ?_
          rw [mem_weighted_polynomial_subspace_iff.1 h_loc_24475 a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right h_loc_13536)
        (mono (h_loc_2922 _ _ (by positivity) h_mem_1346) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra eva_108
        obtain ⟨a, ha⟩ := support_nonempty.2 eva_108
        have h2 := mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (joint_or_coordinate_function p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (relation_term_value m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m :=
        mem_iff_derivative_eval_bounds.1 wed_100 I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (relation_term_value m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := MultivariatePolynomials_1.x_pow_dvd_of_support hM
    have h_loc_23105 : R ∈ weight_filtration_1 p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine mem_iff_support_weight_le.2 fun b hb => ?_
      have hs : Finsupp.single (relation_term_value m) (p ^ m * G) + b ∈
          (ev K _ (joint_or_coordinate_function p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := mem_iff_support_weight_le.1 h_mem_1346 _ hs
      rw [support_partial_degree_add] at h5
      linarith [degree_nonneg_of_effective (p := p) (dep := exponent_vector 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (relation_term_value m) (p ^ m * G))]
    have h_loc_22652 : ev K _ (triple_witt_coordinates p K r m) (bivariate_to_trivariate_substitution m (![0, 1, 0] v) v (monomial I 1)) ∈
        weight_filtration_1 p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      h_le_3676 1 _ zero_le_one (mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h_loc_24475 a ha).le.trans h1.le)
    have hU : disjoint_average_norm_dist_bounds p (fun _ : bid_100 r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, disjoint_average_norm_dist_bounds, aeval_X]
      simp [exists_universal_support_polynomial, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, h_loc_18362, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mul_mem_weight_filtration_add_2 (h_loc_2922 _ R (by positivity) h_loc_23105) h_loc_22652) hbound)

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
