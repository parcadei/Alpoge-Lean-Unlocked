module
public import P.ExistsMarkedCurveFamily_M13905

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace MatrixPolynomials
open int_102.Sub Fin_101 PolynomialMatrixAction
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem map_le_map_map_of_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [int_102.Sub.ring_map_comp_compatible, h]
  have : arithmeticAction_1 M.W u x = c⁻¹ • arithmeticAction_1 M.W (c • u) x := by rw [matrix_action_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem binary_monomial_row_mul_linear_form (p : K × K) (α β : K) (e : ℕ) :
    binary_monomial_row p (e + 1) * linear_form_mul_matrix α β e = (α * p.1 + β * p.2) • binary_monomial_row p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [linear_form_matrix_entry, binary_monomial_row, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem binary_monomial_row_smul (c : K) (p : K × K) (e : ℕ) : binary_monomial_row (c • p) e = c ^ (e - 1) • binary_monomial_row p e := by
  ext _ ⟨i, hi⟩
  simp only [binary_monomial_row, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem linear_form_preimage_bot {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : exi_108 (linear_form_mul_matrix α β e) (⊥ : M.Sub _) = ⊥ := by
  refine affine_matrix_eq_coeff_matrix α β e ▸ polynomial_matrix_map_bound (fun hq => h ?_) e 1 (nat_degree_linear_factor_le_one α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem rotated_pair_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem bounded_multiplier_invariant {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    eta_100 A = eta_100 (M := M) (A.map (binary_monomial_row p (e + 1))) + eta_100 (M := M) (A.exi_108 (linear_form_mul_matrix p.2 (-p.1) e)) := by
  have hL := weight_eq_map_add_inf_ker (linear_form_mul_matrix p.2 (-p.1) e) (A.exi_108 (linear_form_mul_matrix p.2 (-p.1) e))
  rw [linear_form_preimage_bot (rotated_pair_ne_zero hp), inf_bot_eq, bottom_weight_eq_zero, add_zero, int_102.Sub.map_inf_preimage_eq, inf_comm,
    ← binary_monomial_bound_of_ne_zero hp] at hL
  rw [hL]
  exact weight_eq_map_add_inf_ker _ A

theorem binary_monomial_map_le {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.exi_108 (linear_form_mul_matrix α β e)).map (binary_monomial_row p e) ≤ A.map (binary_monomial_row p (e + 1)) :=
  (map_le_map_map_of_mul h (binary_monomial_row_mul_linear_form p α β e) _).trans (map_monomial_1 _ ((int_102.Sub.map_comap_galois_connection _).l_u_le A))

theorem eval_mem_complexity_filtration_1 {a : Inv_100 M} (h : a.divisor_degree_bound) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (binary_monomial_row p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (map_le_map_map_of_mul hαβ (binary_monomial_row_mul_linear_form p α β e) _).trans (map_monomial_1 _ (h α β e))

theorem projective_cross_difference_ne_zero {s s' : OnePoint K} (h : s' ≠ s) : (field_range_le_of_ratios_generate s).2 * (field_range_le_of_ratios_generate s').1 + -(field_range_le_of_ratios_generate s).1 * (field_range_le_of_ratios_generate s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [field_range_le_of_ratios_generate, ← sub_eq_add_neg, sub_eq_zero]

theorem ratio_linear_combination_ne_zero {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (field_range_le_of_ratios_generate s).1 + β * (field_range_le_of_ratios_generate s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun eva_108 => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := projective_cross_difference_ne_zero eva_108
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (field_range_le_of_ratios_generate s').2 * hs - (field_range_le_of_ratios_generate s).2 * hs'
  · linear_combination (field_range_le_of_ratios_generate s).1 * hs' - (field_range_le_of_ratios_generate s').1 * hs

private theorem linear_form_coefficient_matrix_mul {α β : K} {q : K[X]} {m : ℕ} (hq : LinearFactorProduct q m) {e : ℕ} :
    rectangular_polynomial_matrix ((C α * X + C β) * q) e (e + (m + 1)) = linear_form_mul_matrix α β (e + m) * rectangular_polynomial_matrix q e (e + m) := by
  rw [affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul (e' := e + m) _ (by have := hq.minpoly_nat_degree_le_of_size; omega)]
  rfl

theorem LinearFactorProduct.monomial_row_map_mono {q : K[X]} {m : ℕ} (h : LinearFactorProduct q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.exi_108 (rectangular_polynomial_matrix q e (e + m))).map (binary_monomial_row (field_range_le_of_ratios_generate s) e) ≤ A.map (binary_monomial_row (field_range_le_of_ratios_generate s) (e + m)) := by
  induction h generalizing e with
  | one => simp [coefficient_matrix_one_diag]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (ratio_linear_combination_ne_zero h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [linear_form_coefficient_matrix_mul hq, ← matrix_pullback_comp]
    exact (hs _).trans (binary_monomial_map_le hl A)

theorem coeff_mem_of_eval_mem (T : Finset (OnePoint K)) : ∃ q, LinearFactorProduct q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), eta_100 A ≤ ∑ s ∈ T, eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) e')) +
      eta_100 (M := M) (A.exi_108 (rectangular_polynomial_matrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [coefficient_matrix_one_diag]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (rotated_pair_ne_zero (one_point_factor_ne_zero s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, bounded_multiplier_invariant (one_point_factor_ne_zero s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact subspace_measure_strict_mono.monotone (binary_monomial_map_le (projective_cross_difference_ne_zero (ne_of_mem_of_not_mem ht hs)) A)
    · rw [matrix_pullback_comp, ← linear_form_coefficient_matrix_mul hq]

theorem subspace_weight_empty_eq_zero (A : M.Sub (Fin 0)) : eta_100 A = 0 :=
  le_antisymm ((subspace_measure_strict_mono.monotone le_top).trans (by simp [rank_top_eq_card])) ENNReal.toReal_nonneg

theorem invariant_family_rank_sum (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    eta_100 A ≤ ∑ s ∈ T, eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) T.card)) := by
  obtain ⟨q, -, H⟩ := coeff_mem_of_eval_mem (M := M) T
  simpa [subspace_weight_empty_eq_zero] using H 0 _ (zero_add _).symm A

theorem rank_bound_of_cofinite_evaluations [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ) : eta_100 A ≤ e * ρ := by
  have hi : {s | eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (invariant_family_rank_sum T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem siegel_family_linear_bound [Infinite K] {a : Inv_100 M} (h : a.divisor_degree_bound) {ρ : ℝ}
    (exi_115 : ∀ s e, eta_100 (M := M) ((a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ) (e : ℕ) : eta_100 (a.transform_siegel_family e) ≤ e * ρ := by
  rw [transform_eq_supremum_family]
  exact bound_i_sup_of_uniform_bound (directed_marked_curve_family h e) fun x => rank_bound_of_cofinite_evaluations ((x.2.monomial_row_map_mono e).mono
    fun s hs => (subspace_measure_strict_mono.monotone (hs _)).trans (exi_115 s _))

theorem tendsto_zero_of_bounded_finite_sums {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem siegel_family_affine_bound {a : Inv_100 M} (h : a.divisor_degree_bound) {ρ C : ℝ}
    (exi_115 : ∀ s e, eta_100 (M := M) ((a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ eta_100 (a e)) :
    Tendsto (fun s => eta_100 (M := M) (⨆ e, (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e))) cofinite (𝓝 ρ) := by
  have hV s := bound_i_sup_of_uniform_bound (M := M) (eval_mem_complexity_filtration_1 h (one_point_factor_ne_zero s)).directed_le (exi_115 s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - eta_100 (M := M) (⨆ e, (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (invariant_family_rank_sum T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      subspace_measure_strict_mono.monotone (le_iSup (fun e => (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (tendsto_zero_of_bounded_finite_sums (fun s => sub_nonneg.2 (hV s)) hT)

end MatrixPolynomials
end weighted_atlas_transform
end Ari_102
