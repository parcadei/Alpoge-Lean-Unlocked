import P.ShiftedEntryEqDiagonalEntry_M23768
import P.WeightSingle_M81211

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem variable_image_mem_weight_filtration_2 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (X l) ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω b := by
  have e : disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, ← X_pow_eq_monomial]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine mem_iff_support_weight_le.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (MultivariatePolynomials_1.weight_single_1 (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem one_mem_weight_filtration : (1 : Pol_101 K fun _ : σ => m + 1) ∈ weight_filtration_1 p
    (fun _ : σ => m + 1) K ω 0 := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [finrank_adjoin_le_card_of_galois_labels]

private theorem pow_mem_weight_filtration_3 {Q : Pol_101 K fun _ : σ => m + 1} {a : ℝ}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_filtration
  | succ n ih =>
    rw [pow_succ]
    have h := mul_mem_weight_filtration_add_2 ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem prod_mem_weight_filtration_2 {ι : Type} (s : Finset ι) (f : ι → Pol_101 K fun _ : σ => m + 1)
    (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_filtration
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_filtration_add_2 (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem product_weight_estimate {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weight_filtration_1 p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prod_mem_weight_filtration_2 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_3 (variable_image_mem_weight_filtration_2 _ le_rfl) T)
          (pow_mem_weight_filtration_3 (variable_image_mem_weight_filtration_2 _ le_rfl) κ)
  exact mem_iff_support_weight_le.2 fun x hx => (mem_iff_support_weight_le.1 h x hx).trans hb

section deg_101
variable (N q d t u : ℕ)

theorem recursive_degree_bound_eq : ∀ j, recursive_degree_bound d (packing_polynomial_dimension_bound N q d t) (pairing_polynomial_bound N q d t u) j = recursive_packing_growth_bound N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [recursive_degree_bound, recursive_packing_growth_bound, recursive_degree_bound_eq (j + 1)]
    rfl

theorem one_le_pairing_bound_1 : 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  unfold self_pairing_eq_one_of_not_isomorphic
  exact Nat.one_le_pow _ _ (by omega)

private theorem kappa_lower_bounds (hd : 1 ≤ d) :
    N * (kappa9_1 N q t + kappa8_1 N q) ≤ kappa11_1 N q d t ∧ d * N ≤ kappa11_1 N q d t ∧ 1 ≤ kappa9_1 N q t + kappa8_1 N q := by
  have hs : 1 ≤ kappa8_1 N q := by unfold kappa8_1; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (kappa9_1 N q t + kappa8_1 N q)) :=
        Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (kappa9_1 N q t + kappa8_1 N q)) =
        2 * d * N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := by ring
    unfold kappa11_1
    omega
  unfold kappa11_1
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (kappa9_1 N q t + kappa8_1 N q) h1
  omega

theorem auxiliary_variable_weight_nonneg (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : auxiliary_variable_index_1 N q d) :
    0 ≤ auxiliary_variable_weight_2 N q d t c h' x := by
  obtain ⟨hA, h_le_1245, hls⟩ := kappa_lower_bounds N q d t hd
  have hA' : (N : ℝ) * (kappa9_1 N q t + kappa8_1 N q) ≤ kappa11_1 N q d t := by exact_mod_cast hA
  have h_loc_8957 : (d : ℝ) * N ≤ kappa11_1 N q d t := by exact_mod_cast h_le_1245
  have h_loc_2276 : (1 : ℝ) ≤ kappa9_1 N q t + kappa8_1 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have lie_103 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * lie_derivation_defects N q d t) := by positivity
  have hl : (0 : ℝ) ≤ kappa9_1 N q t := by positivity
  have hs : (0 : ℝ) ≤ kappa8_1 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [auxiliary_variable_weight_2]; norm_num
  · simp only [auxiliary_variable_weight_2]; positivity
  · simp only [auxiliary_variable_weight_2]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * kappa11_1 N q d t := by nlinarith
    linarith
  · simp only [auxiliary_variable_weight_2]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (kappa9_1 N q t : ℝ) * ∑ i, c ρ i ≤ kappa9_1 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [auxiliary_variable_weight_2]; positivity
  · simp only [auxiliary_variable_weight_2]; positivity
  · simp only [auxiliary_variable_weight_2]; positivity
  · fin_cases k <;> simp [auxiliary_variable_weight_2] <;> positivity

end deg_101

theorem prime_matrix_polynomial_estimate_1 (hR : witt_shifted_entry_membership_condition) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type)
    [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.dependent_of_analytic_membership, i) * X (auxiliary_variable_index_1.a, i) + X (auxiliary_variable_index_1.adjoint_relation_of_comparison, i) * X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i) - C (M₀ : PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
  have h := hR N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
      (one_le_pairing_bound_1 N q d t u)
  have hx : auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X auxiliary_variable_index_1.dependent_of_analytic_membership * X auxiliary_variable_index_1.a + X auxiliary_variable_index_1.adjoint_relation_of_comparison * X auxiliary_variable_index_1.block_mem_lie_algebra_iff - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem polynomial_matrix_estimate_3 : polynomial_lifting_condition_5 := by
  intro hS hC h_loc_20711 hR N q d t u hN hd p _ hp R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ h_loc_15441 hj hM h_loc_3537 dif_105 c h' hc hh
  obtain ⟨h, δ, h_arg_515, hF⟩ := hS N q d t u hN hd p hp R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ h_loc_15441 hj hM h_loc_3537 dif_105 c
      h' hc hh
  obtain ⟨h_le_515, hk⟩ := h_loc_20711 N q d t u hN hd
  have hwa : auxiliary_variable_weight_2 N q d t c h' auxiliary_variable_index_1.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : auxiliary_variable_weight_2 N q d t c h' auxiliary_variable_index_1.block_mem_lie_algebra_iff = (1 + 1 / (4 * d)) * h' := rfl
  have h_loc_6566 : auxiliary_variable_weight_2 N q d t c h' auxiliary_variable_index_1.exists_bounded_degree_map =
      (2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t := rfl
  have h_loc_7995 : auxiliary_variable_weight_2 N q d t c h' auxiliary_variable_index_1.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (auxiliary_variable_index_1 N q d) (polynomial_block_index_type N q d) d (packing_count N q t) (self_pairing_eq_one_of_not_isomorphic N q d t u)
    (half_auxiliary_pairing_bound N q d t u) (packing_polynomial_dimension_bound N q d t) (d * (packing_degree_bound_1 N q d t + packing_polynomial_dimension_bound N q d t))
    (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) auxiliary_index_rec (auxiliary_variable_weight_2 N q d t c h')
        (recursive_packing_degree_estimate N q d t u h')
    (iterated_packing_bound N q d t u) (pairing_polynomial_bound N q d t u) auxiliary_variable_index_1.a auxiliary_variable_index_1.block_mem_lie_algebra_iff auxiliary_variable_index_1.dependent_of_analytic_membership auxiliary_variable_index_1.adjoint_relation_of_comparison M₀ (shifted_entry_eq_diagonal_entry p N q d t)
    (d * (packing_degree_bound_1 N q d t * ((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) +
      packing_polynomial_dimension_bound N q d t * N)) h δ hd (by simp [auxiliary_variable_index_1.a, auxiliary_variable_index_1.block_mem_lie_algebra_iff, auxiliary_variable_index_1.tendsto_of_flat_valuation_transfer]) h_loc_3537
    (auxiliary_variable_weight_nonneg N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, recursive_degree_bound_eq]
      exact le_rfl)
    (by rw [recursive_degree_bound_eq]; exact h_le_515) hk
    (fun i => prime_matrix_polynomial_estimate_1 hR p N q d t u R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i) h_arg_515
    (product_weight_estimate _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (product_weight_estimate _ _ _ _ _ (by
      simp only [h_loc_6566, h_loc_7995, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
