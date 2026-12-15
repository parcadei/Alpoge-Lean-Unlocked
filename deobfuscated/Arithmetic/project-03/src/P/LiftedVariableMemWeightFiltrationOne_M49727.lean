module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem mem_unit_weight_filtration_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep}
    {γ γ' : ℝ} (h : Q ∈ weight_filtration_1 p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

private theorem lifted_variable_mem_weight_filtration_one {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
  have h := homogeneous_transform_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (PrimeLocalAnalysis.padic_matrix_set_transform p) l)
  exact mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).trans_le (by norm_num)

private theorem eval_prime_coordinate {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r (disjoint_average_norm_dist_bounds p (fun _ : κ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X j)) ^ l ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r := by
  have h := homogeneous_transform_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (PrimeLocalAnalysis.padic_matrix_set_transform p) j).pow l)
  refine Submodule.mem_map.2 ⟨disjoint_average_norm_dist_bounds p (fun _ : κ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine mem_filtration_iff_support.2 fun a ha => ?_
    rw [mem_weighted_polynomial_subspace_iff.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine mem_iff_support_weight_le.2 fun a ha => ?_
    rw [mem_weighted_polynomial_subspace_iff.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem eval_prime_variable {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_index R => n) (bivariate_witt_lift p n R F)
        (disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_index R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 1))) =
      disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 1)) -
        disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 3)) *
          disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : bivariate_witt_lift p n R F (Sum.inl 1) =
      exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 1) -
        exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 3) *
          exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 4) := by
    simp [bivariate_witt_lift, level_polynomial]
  have hX : (exists_universal_support_polynomial p (fun _ : level_polynomial_index R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : RelationTerm fun _ : level_polynomial_index R => n) := by
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h0, dite_true]
    rfl
  have exi_115 : ∀ q : ℕ, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_index R => n) (bivariate_witt_lift p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : RelationTerm fun _ : level_polynomial_index R => n) ^ q) =
        WittVector.constantCoeff (bivariate_witt_lift p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (ev_variable _ _))
  simp only [disjoint_average_norm_dist_bounds, aeval_X]
  rw [hX]
  refine (exi_115 _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem eval_prime_polynomial_data {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n} (hn : 1 ≤ n) (h_le_2489 : K ≤ k)
    (hB : B ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k - K : ℕ) : ℝ)) :
    disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 3)) ^ K} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F)) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
  set y := disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 1)) with hy
  set a := disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 3)) with ha
  set b := disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 4)) with hb
  set ρ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_index R => n) (bivariate_witt_lift p n R F)
    (disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_index R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 1))) with hρ
  have h_loc_17569 : ρ = y - a * b := eval_prime_variable hn F
  have hab : a * b = -ρ + y := by
    rw [h_loc_17569]
    ring
  have local_valuation_transfer_of_variable_family : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [local_valuation_transfer_of_variable_family]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (mem_unit_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have h_loc_22619 := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (eval_prime_coordinate hn (bivariate_witt_lift p n R F) (Sum.inl 1) (by omega) (by omega)))
      (mem_unit_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem multivariate_estimate : witt_power_mul_filtered_membership := by
  intro p _ n k R K F B hn h_le_2489 hB
  simp only [MvPolynomial.map_X]
  exact eval_prime_polynomial_data F hn h_le_2489 hB

end w_arith.Roth_1
