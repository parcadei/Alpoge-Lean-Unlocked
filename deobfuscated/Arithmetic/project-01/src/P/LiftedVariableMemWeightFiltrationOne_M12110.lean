module
public import P.UniformWeightedNonvanishing_M24331

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

private theorem weight_filtration_mono {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem null_of_index_le (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → Pol_101 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : weight_filtration_1 p (fun _ : ι => n) K 1 k ≤ weight_filtration_1 p (fun _ : ι => n) K 1 k' :=
      weight_filtration_mono (by exact_mod_cast hk)
    have h0 : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
      unfold associated_submodule_2
      exact Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono (by exact_mod_cast hk)))
    have ih := null_of_index_le p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (weight_filtration_mono (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem lifted_variable_mem_weight_filtration_one (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
  classical
  have := Fintype.ofFinite ι
  have h := homogeneous_transform_mem (p := p) (dep := fun _ : ι => 2) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun _ => by norm_num) (isHomogeneous_X (PrimeLocalAnalysis.padic_matrix_set_transform p) u)
  exact mem_iff_support_weight_le.2 fun a ha => by rw [mem_weighted_polynomial_subspace_iff.1 h a ha]; norm_num

private theorem negligible_height_variable {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (blo_104 : 0 ≤ J) (u : ι) :
    has_negligible_height K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [derivation_finset_prod] using blo_104

private theorem arithmetic_product_le_degree_bound {x : ℤ} {N : ℕ} (h : |x| ≤ N) : derivation_finset_prod x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold derivation_finset_prod
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem jacobian_bound_mono {ι : Type} [Fintype ι] [DecidableEq ι] {V : JacobianSystem ι}
    {N N' : ℕ} (h : V.jacobian_level_condition N) (hN : N ≤ N') : V.jacobian_level_condition N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def iteration_bound_of_binary_functions (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def iteration_bound_affine_cutoff (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (iteration_bound_of_binary_functions T k₁ N) + 1) * (n + 1) + 1

private def combined_polynomial_complexity_bound (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (iteration_bound_of_binary_functions T k₁ N) (iteration_bound_affine_cutoff C₀ T k₁ N n) + iteration_bound_affine_cutoff C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (iteration_bound_of_binary_functions T k₁ N) + 2 * N + 2

private def auxiliary_bound_mul_succ_add_one (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (combined_polynomial_complexity_bound T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem computable_bounds_of_coordinate_transform {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (coordinate_transform : Computable B) (eq_zero_of_forall_lie_eq_zero : Computable₂ T) (h_arg_6535 : Computable₂ k₁)
    (h_arg_10182 : Computable₂ p₀) (h_arg_10385 : Computable C₀) (h_arg_268 : Computable p₁) (h_arg_6736 : Computable₂ k') :
    Computable₂ (auxiliary_bound_mul_succ_add_one B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := add_residue_representatives hN (computable_const_nat 1)
  have hS : Computable fun q : ℕ × ℕ => iteration_bound_of_binary_functions T k₁ q.1 :=
    add_residue_representatives (add_residue_representatives hN1 (eq_zero_of_forall_lie_eq_zero.comp hN hN1)) (h_arg_6535.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => iteration_bound_affine_cutoff C₀ T k₁ q.1 q.2 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives (h_arg_10385.comp hS) (computable_const_nat 1)) (add_residue_representatives hn (computable_const_nat 1))) (computable_const_nat 1)
  have hK : Computable fun q : ℕ × ℕ => combined_polynomial_complexity_bound T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives hN (h_arg_6736.comp hS ha)) ha) (h_arg_10182.comp hN hN1))
      (h_arg_268.comp hS)) (coeff_mul_sub_extremes_mem (computable_const_nat 2) hN)) (computable_const_nat 2)
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (coordinate_transform.comp hK) hN1) (computable_const_nat 1)

theorem polynomial_bounds_computable : polynomial_germ_condition_1 := by
  intro B coordinate_transform h_loc_4318 h_arg_8552 h_arg_2418
  obtain ⟨T, k₁, p₀, eq_zero_of_forall_lie_eq_zero, h_arg_6535, h_arg_10182, blo_104⟩ := h_arg_8552
  obtain ⟨C₀, p₁, k', h_arg_10385, h_arg_268, h_arg_6736, hT⟩ := h_arg_2418
  refine ⟨auxiliary_bound_mul_succ_add_one B T k₁ p₀ C₀ p₁ k',
    computable_bounds_of_coordinate_transform coordinate_transform eq_zero_of_forall_lie_eq_zero h_arg_6535 h_arg_10182 h_arg_10385 h_arg_268 h_arg_6736, ?_⟩
  intro ι _ _ V N k n hprim hV hk h_loc_21313 J z τ u γ M hJ₀ hτ hz hzu hγ hM h_loc_19723 h_loc_9014 hP
  set N' := iteration_bound_of_binary_functions T k₁ N with hN'
  set a := iteration_bound_affine_cutoff C₀ T k₁ N n with ha
  set K := combined_polynomial_complexity_bound T k₁ p₀ C₀ p₁ k' N n with hK
  have h_loc_17467 : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have h_loc_17518 : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have h_loc_10744 : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have h_le_2507 : ((auxiliary_bound_mul_succ_add_one B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [auxiliary_bound_mul_succ_add_one, hK]; push_cast; ring
  rw [h_le_2507] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have h_le_5569 : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have h_le_1731 : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [h_loc_17518, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have h_loc_13168 : (B K : ℝ) ≤ J := by nlinarith
  have h_loc_3512 : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := h_loc_4318 ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have h_loc_11949 : ∀ i, has_negligible_height K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * derivation_finset_prod ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (arithmetic_product_le_degree_bound ((hV.2.1 i).2 m)) hB0
      _ ≤ J := h_loc_3512
  have h_le_8204 : derivation_finset_prod (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_loc_12721 : a * γ + C + 1 / (K : ℝ) ≤ a * (derivation_finset_prod (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < derivation_finset_prod (z u) / J := by rw [lt_div_iff₀ h_loc_16021]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (derivation_finset_prod (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_loc_18412, h_loc_8746, h_loc_13536⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M h_loc_13168 (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) h_loc_11949
    (fun j _ => ⟨fun _ => ⟨negligible_height_variable K (B K) (by omega) h_loc_16021.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using h_le_8204⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_loc_12721⟩)
    hM (h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) h_loc_16021.le))
  have h_loc_7360 : (k : ℝ) ≤ N := by exact_mod_cast h_loc_21313
  obtain ⟨P, R, h_loc_6280, h_loc_23653, h_loc_2914, hPz, hPR⟩ := hP p (by omega) h_loc_18412
  have hA : P - disjoint_average_norm_dist_bounds p _ _ (X u) * R ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (weight_filtration_mono (by push_cast; linarith) h_loc_6280) ?_
    exact weight_filtration_mono (by push_cast; linarith) (mul_mem_weight_filtration_add_2 (lifted_variable_mem_weight_filtration_one p u) h_loc_23653)
  obtain ⟨B', hB', h_loc_24726⟩ := blo_104 ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_loc_18412 (h.trans h_loc_19723)
  obtain ⟨P', hP', h_loc_13607⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (jacobian_bound_mono hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (weight_filtration_mono (by exact_mod_cast h_loc_21313) h_loc_6280) (weight_filtration_mono (by exact_mod_cast h_loc_21313) h_loc_23653)
    h_loc_2914 hB' h_loc_24726 z hz hΔ hPz
  apply h_loc_13607
  apply h_loc_13536
  have hmono := null_of_index_le p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 (show k' N' a ≤ K by omega) (V.witt_constraint_polynomials p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end w_arith.AbelianHeights_1
