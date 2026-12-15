import P.MatrixFamilyWittCoordinateLift_M05012
import P.CoordinatePowerWeightOne_M63321
import P.WittConditionUniversalPolynomial_M61139
import P.MemWeightFiltrationMono_M38499
import P.WeightFiltrationOneMono_M92587

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weight_filtration_mono_nat {a b : ℝ} (h : a ≤ b) : weight_filtration_1 p dep K 1 a ≤ weight_filtration_1 p dep K 1 b :=
  fun _ hQ => mem_iff_support_weight_le.2 fun c hc => (mem_iff_support_weight_le.1 hQ c hc).trans h

private theorem unit_weight_filtration_mul_le (a b : ℝ) : weight_filtration_1 p dep K 1 a * weight_filtration_1 p dep K 1 b ≤
    weight_filtration_1 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weight_filtration_add_2 hx hy

private theorem weight_filtration_le_sup (v : Pol_101 K dep) (J : Submodule K (Pol_101 K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p dep K 1 D ≤
      Submodule.span K {v} * weight_filtration_1 p dep K 1 D' ⊔ J * weight_filtration_1 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (weight_filtration_mono_nat p h)) (mul_le_mul' le_rfl (weight_filtration_mono_nat p h))

private theorem witt_variable_eq_coordinate_pow (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (coordinate_relation_term_2 m l) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem lifted_variable_mem_weight_filtration_one (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p _ K 1 1 := by
  rw [witt_variable_eq_coordinate_pow, X_pow_eq_monomial, mem_iff_support_weight_le]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), coordinate_power_weight_one]
end sub

section num
private theorem packing_degree_le_witt_degree (N q d t : ℕ) :
    (lie_representation_prod N q t + 1) * (polynomial_family_index_bound N q d t + 1) + (packing_scale N q t + 1) * packing_degree_bound_1 N q d
             t * (1 + packing_scale N q t * pairing_count N q t) +
      packing_degree_bound_1 N q d t ≤ witt_degree_bound N q d t := by
  unfold witt_degree_bound
  have hr : lie_representation_prod N q t + 1 ≤ packing_degree_bound_1 N q d t := by
    unfold packing_degree_bound_1
    nlinarith [Nat.zero_le ((4 * packing_count N q t + 3) * (packing_count N q t + 1) * (lie_representation_prod N q t + 1)),
        Nat.zero_le (packing_count N q t)]
  set T := packing_degree_bound_1 N q d t
  set derivative_transformed_section := polynomial_family_index_bound N q d t
  set integral_and_residue_independent := pairing_count N q t
  set x := packing_scale N q t
  set e := lie_derivation_defects N q d t
  set B := T * (e + 1) + derivative_transformed_section + integral_and_residue_independent + x + 4 with hB
  have h_loc_17789 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : integral_and_residue_independent + 1 ≤ B := by omega
  have h_loc_15222 : derivative_transformed_section + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have finite_module_eq : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (lie_representation_prod N q t + 1) * (derivative_transformed_section + 1) ≤ B ^ 3 * (derivative_transformed_section + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_loc_17789).trans finite_module_eq)
  have h2 : (x + 1) * T * (1 + x * integral_and_residue_independent) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * integral_and_residue_independent ≤ (x + 1) * (integral_and_residue_independent + 1) := by nlinarith
    have e2 : T * ((x + 1) * (integral_and_residue_independent + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_loc_17789 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * integral_and_residue_independent) ≤ (x + 1) * (T * ((x + 1) * (integral_and_residue_independent + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_loc_17789.trans finite_module_eq
  calc (lie_representation_prod N q t + 1) * (derivative_transformed_section + 1) + (x + 1) * T * (1 + x * integral_and_residue_independent) + T
      ≤ B ^ 3 * (derivative_transformed_section + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (derivative_transformed_section + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h_loc_15222
    _ = B ^ 4 := by ring

private theorem polynomial_index_le_common_bound (N q d t u : ℕ) : polynomial_family_index_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  unfold self_pairing_eq_one_of_not_isomorphic
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_pairing_bound_1 (N q d t u : ℕ) : 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  unfold self_pairing_eq_one_of_not_isomorphic
  exact Nat.one_le_pow _ _ (by omega)

end num


def packing_polynomial_space (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
  ∏ k, disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.u g k, i)) ^ fueter_polya_count N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem witt_eval_mul_prod :
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_scaled_comparison_maps, i)) -
            disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) *
              ∏ g, packing_polynomial_space p N q d t i g ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
  have h := multivariate_degree_condition_holds N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inl 1))) i
      (one_le_pairing_bound_1 N q d t u)
  convert h using 1
  simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, auxiliary_variable_polynomial_1, packing_polynomial_space, map_sub, map_mul, map_prod, map_pow]

private theorem witt_eval_prod_erase :
    (∑ g : Fin q, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.A g, i)) * ∏ g' ∈ Finset.univ.erase g, packing_polynomial_space p N q d t i g') -
        C ((M : PrimeLocalAnalysis.padic_matrix_set_transform p) ^ pairing_count N q t) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
  have h := multivariate_degree_condition_holds N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_pairing_bound_1 N q d t u)
  convert h using 1
  simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, auxiliary_variable_polynomial_1, packing_polynomial_space, auxiliary_variable_polynomial, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem filtered_relation_of_sub_mem (J : Submodule K (Pol_101 K dep)) {φ' ψ' V : Pol_101 K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ weight_filtration_1 p dep K 1 1) (hψ : ψ' ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : Pol_101 K dep}
    (int_109 : Z ∈ Submodule.span K {V ^ T} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weight_filtration_1 p dep K 1 (D + T * (1 + S)) ⊔
      J * weight_filtration_1 p dep K 1 (D + T * (1 + S)) := by
  have adj_101 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h_loc_2522 : ψ' ^ T ∈ weight_filtration_1 p dep K 1 T := by simpa using pow_mem_weight_filtration_4 hψ T
  have h_loc_24468 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weight_filtration_1 p dep K 1
      (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hφ j) (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 hψ hV) (T - 1 - j))
    refine weight_filtration_mono_nat p ?_ h1
    have h_loc_10535 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weight_filtration_1 p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel h_loc_24468
  have hlo_136 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weight_filtration_1 p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weight_filtration_1 p dep K 1 (D + T * (1 + S)) ⊔ J * weight_filtration_1 p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weight_filtration_1 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weight_filtration_1 p dep K 1 (T * (1 + S))) * weight_filtration_1 p dep K 1 D :=
            mul_le_mul' hlo_136 le_rfl
        _ = Submodule.span K {φ' ^ T} * weight_filtration_1 p dep K 1 D ⊔
              J * (weight_filtration_1 p dep K 1 (T * (1 + S)) * weight_filtration_1 p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (weight_filtration_mono_nat p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (unit_weight_filtration_mul_le p _ _).trans (weight_filtration_mono_nat p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weight_filtration_1 p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * weight_filtration_1 p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weight_filtration_1 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (unit_weight_filtration_mul_le p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h_loc_2522
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weight_filtration_mono_nat p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) int_109)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)

private theorem eval_matrix_substitution (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_family_witt_coordinate_lift p N q d t σ B M i g a) Q =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
          (fun k => exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t * indexed_witt_lift p N q d t M i g a k)
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N (map_matrix_witt p N q d σ B i g))
            Q) := by
  rw [matrix_family_witt_coordinate_lift]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← map_coordinate_eval]

private theorem fin_prod_mem_weight_filtration_mul {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1}
    (h : ∀ x, f x ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c) :
    ∏ x ∈ s, f x ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one p (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t)
        (auxiliary_variable_index_1.exists_bounded_degree_map, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact mul_mem_weight_filtration_add_2 (h g) ih

private theorem pairing_weight_bound (i : Fin d) (g : Fin q) :
    packing_polynomial_space p N q d t i g ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (pairing_count N q t) := by
  refine weight_filtration_mono_nat p ?_ (fin_prod_mem_weight_filtration_mul p N q d t i _ fun k => pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold pairing_count; ring)

private theorem matrix_polynomial_evaluation (exists_chart_for_parameter_fiber : prime_independence_condition_1) (h_finite_24 : witt_matrix_weight_bound_after_derivation) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) (γ : ℝ) (hP : P ∈ weighted_polynomial_subspace p _ _ 1 γ)
    (h_ne_zero_669 : 0 ≤ γ) (hγ : γ ≤ self_pairing_eq_one_of_not_isomorphic N q d t u)
    (h_loc_11950 : ∀ f j, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N
        (map_matrix_witt p N q d σ B i f)) P ∈
      weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (kappa9_1 N q t * packing_degree_bound_1 N q d t + 1)) (g : Fin q) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P ∈
      Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {packing_polynomial_space p N q d t i g ^ packing_degree_bound_1 N q d t} * weight_filtration_1 p _ _ 1
          ((lie_representation_prod N q t + 1) * (γ + 1)) ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) * weight_filtration_1 p _ _ 1
              ((lie_representation_prod N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  have hr0 : (0 : ℝ) ≤ (lie_representation_prod N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (lie_representation_prod N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_family_witt_coordinate_lift p N q d t σ B M i g a + witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (ev_eq_of_truncate_eq fun j => exists_nondegenerate_witt_packing p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ hM dif_105
        i g a j) P
  have hsplit := witt_coordinate_lift_evaluation (k := self_pairing_eq_one_of_not_isomorphic N q d t u) P hP hγ hr0
    (matrix_family_witt_coordinate_lift p N q d t σ B M i g a) (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a)
    (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) (twisted_witt_lift p N q d t σ B M i g a)
    (fun j l hl => packed_vector_coeff_bound p N q d t σ B M i g a j hl)
    (fun j l hl => packed_matrix_coeff_bound p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_family_witt_coordinate_lift p N q d t σ B M i g a +
    witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) P)
        (∑ I ∈ (eventually_distance_bound_of_rationality p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) P).support with finrank_adjoin_le_card_of_galois_labels p 1 I < 1,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_family_witt_coordinate_lift p N q d t σ B M i g a) (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I P) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weight_filtration_mono_nat p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : finrank_adjoin_le_card_of_galois_labels p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have h_loc_16964 : packing_count N q t ≤ lie_representation_prod N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have h_le_3407 := witt_substitution_weight_bound (fun _ : Fin N => packing_count N q t + 1)
      (fun _ : Fin N => packing_count N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using matrix_coeff_mem_weight_filtration p N (map_matrix_witt p N q d σ B i g) k hl)
    (mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 (derivative_mem_weighted_subspace I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', h_mem_2422, hQ'⟩ := exists_chart_for_parameter_fiber p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ N _ _ (kappa9_1 N q t * packing_degree_bound_1 N q d t)
      (fun k => (auxiliary_variable_index_1.u g k, i)) _ _ _ h_loc_16964
    (fun k l hl => scaled_auxiliary_coeff_mem_filtration p N q d t M i g a k hl) h_le_3407 fun k => by
      simpa using h_finite_24 p (PrimeLocalAnalysis.padic_matrix_set_transform p) N _ _ P _ 1
        (mapped_witt_det_constant_ne_zero (p := p) (N := N) (q := q) (d := d) σ B dif_105 i g)
            (h_loc_11950 g) I hI1.le k
  have hbase : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_family_witt_coordinate_lift p N q d t σ B M i g a) (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I P) =
      packing_polynomial_space p N q d t i g ^ packing_degree_bound_1 N q d t * Q' := by
    rw [eval_matrix_substitution, hQ', packing_polynomial_space, ← Finset.prod_pow]
    simp only [← pow_mul, fueter_polya_count, mul_assoc]
  have h_loc_17384 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) (monomial I 1) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (lie_representation_prod N q t + 1) := by
    have h_monic_17 : (monomial I (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈ weight_filtration_1 p (fun _ : Fin N => packing_count N q t + 1)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (finrank_adjoin_le_card_of_galois_labels p 1 I) := mem_iff_support_weight_le.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := witt_substitution_weight_bound (fun _ : Fin N => packing_count N q t + 1)
      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) hr0
      (fun j l hl => witt_minor_specialization p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j hl) h_monic_17
    exact weight_filtration_mono_nat p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact weight_filtration_mono_nat p (by nlinarith) (mul_mem_weight_filtration_add_2 h_mem_2422 h_loc_17384)
end frame


section top

theorem prime_matrix_minor_estimate : polynomial_specialization_condition_114 := by
  intro exists_chart_for_parameter_fiber h_finite_24 N q d t u hN hd p _ hkp R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ hM dif_105 i a P γ hP hγ h_loc_11950
  classical
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, witt_polynomial_substitution, map_zero, mul_zero]
    exact zero_mem _
  have h_ne_zero_669 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_weighted_polynomial_subspace_iff.1 hP b (mem_support_iff.2 hb)]
    exact degree_nonneg_of_effective (fun _ => zero_le_one) b
  have h_loc_9386 : γ ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := hγ.trans (by exact_mod_cast polynomial_index_le_common_bound N q d t u)
  have hr0 : (0 : ℝ) ≤ (lie_representation_prod N q t : ℝ) := Nat.cast_nonneg _
  set J := associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
    (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) with blo_104
  set D : ℝ := ((lie_representation_prod N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P ∈ weight_filtration_1 p _
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D := by
    have hle_118 : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 hP b hb).le
    have h := witt_substitution_weight_bound (fun _ : Fin N => packing_count N q t + 1)
      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
      (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using auxiliary_coeff_mem_weight_filtration p N q d t i a j hl) hle_118
    refine weight_filtration_mono_nat p ?_ h
    nlinarith
  have hc : ((M : PrimeLocalAnalysis.padic_matrix_set_transform p) ^ pairing_count N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p M).1 h)
  have h4 := filtered_submodule_expansion p J (packing_polynomial_space p N q d t i)
    (fun g => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.A g, i)))
    (fun _ => pairing_count N q t) (packing_degree_bound_1 N q d t) _ hc (pairing_weight_bound p N q d t i) (fun g => lifted_variable_mem_weight_filtration_one p _ _)
    (witt_eval_prod_erase p N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i) hPx
    (fun g => matrix_polynomial_evaluation p N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ exists_chart_for_parameter_fiber h_finite_24
        (by omega) hM dif_105 i a P γ hP h_ne_zero_669 h_loc_9386 h_loc_11950 g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * pairing_count N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_ne_zero_9 : (0 : ℝ) ≤ D + q * packing_degree_bound_1 N q d t * (1 + q * pairing_count N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := filtered_relation_of_sub_mem p J (packing_degree_bound_1 N q d t) hS0 h_ne_zero_9 (lifted_variable_mem_weight_filtration_one p _ _)
      (lifted_variable_mem_weight_filtration_one p _ _)
    (by simpa using fin_prod_mem_weight_filtration_mul p N q d t i Finset.univ (pairing_weight_bound p N q d t i))
    (witt_eval_mul_prod p N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine weight_filtration_le_sup p _ _ ?_ h5
  have hq : (q : ℝ) ≤ packing_scale N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have h_le_7875 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (pairing_count N q t))
  have h_loc_11972 : (((lie_representation_prod N q t + 1) * (polynomial_family_index_bound N q d t + 1) + (packing_scale N q t + 1) * packing_degree_bound_1 N q d t *
      (1 + packing_scale N q t * pairing_count N q t) + packing_degree_bound_1 N q d t : ℕ) : ℝ) ≤ witt_degree_bound N q d t := by
    exact_mod_cast packing_degree_le_witt_degree N q d t
  push_cast at h_loc_11972
  rw [hD]
  have hT : (0 : ℝ) ≤ packing_degree_bound_1 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ packing_scale N q t := Nat.cast_nonneg _
  have h1 : ((lie_representation_prod N q t : ℝ) + 1) * (γ + 1) ≤ ((lie_representation_prod N q t : ℝ) + 1) * (polynomial_family_index_bound N q d t + 1) := by
    have : γ ≤ polynomial_family_index_bound N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * packing_degree_bound_1 N q d t * (1 + q * pairing_count N q t) ≤
      packing_scale N q t * packing_degree_bound_1 N q d t * (1 + packing_scale N q t * pairing_count N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (packing_degree_bound_1 N q d t : ℝ) * (1 + q * pairing_count N q t) ≤
      packing_degree_bound_1 N q d t * (1 + packing_scale N q t * pairing_count N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
