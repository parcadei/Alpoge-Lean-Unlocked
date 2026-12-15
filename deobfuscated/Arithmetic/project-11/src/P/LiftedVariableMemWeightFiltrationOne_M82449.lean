import P.IndexedWittLift_M88134
import P.PrimeMatrixConditionHolds_M61058
import P.IsUnitMappedDet_M47878
import P.MemWeightFiltrationMono_M38499
import P.WeightFiltrationOneMono_M57126
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section exists_chart_for_parameter_fiber
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem distinguished_variable_factorization (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : Pol_101 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ weighted_atlas_submodule p K m N s) (hγ : Q ∈ weight_filtration_1 p _ K 1 γ) :
    ∃ Q' : Pol_101 K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ weight_filtration_1 p _ K 1 (γ - G) := by
  classical
  set v₀ : RelationTerm fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : Mat_100 fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases wed_100 : v = v₀
    · subst wed_100
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ projection_intertwines_matrix] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => wed_100 h.symm)]
      exact Nat.zero_le _
  have h_le_521 : finrank_adjoin_le_card_of_galois_labels p 1 s₀ = G := by
    simp only [s₀, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, exists_monic_division_degree_bound]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [mem_iff_support_weight_le]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (mem_iff_support_weight_le.1 hγ) a ha
    rw [hsum, support_partial_degree_add, h_le_521] at this
    linarith
end exists_chart_for_parameter_fiber


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weight_filtration_mono_nat {a b : ℝ} (h : a ≤ b) : weight_filtration_1 p dep K 1 a ≤ weight_filtration_1 p dep K 1 b :=
  fun _ hQ => mem_iff_support_weight_le.2 fun c hc => (mem_iff_support_weight_le.1 hQ c hc).trans h

private theorem unit_weight_filtration_mul_le (a b : ℝ) : weight_filtration_1 p dep K 1 a * weight_filtration_1 p dep K 1 b ≤ weight_filtration_1 p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weight_filtration_add_2 hx hy

private theorem weight_filtration_le_sup (v : Pol_101 K dep) (J : Submodule K (Pol_101 K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p dep K 1 D ≤
      Submodule.span K {v} * weight_filtration_1 p dep K 1 D' ⊔ J * weight_filtration_1 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (weight_filtration_mono_nat p h)) (mul_le_mul' le_rfl (weight_filtration_mono_nat p h))

omit [Fact p.Prime] in
private theorem witt_variable_eq_coordinate_pow (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (coordinate_relation_term_2 m l) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem lifted_variable_mem_weight_filtration_one (m : ℕ) (l : ι) : disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X
    l) ∈ weight_filtration_1 p _ K 1 1 := by
  rw [witt_variable_eq_coordinate_pow, X_pow_eq_monomial, mem_iff_support_weight_le]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), coordinate_power_weight_one]
end sub

section num
private theorem kappa_le_polynomial_degree_estimate (N q d t : ℕ) :
    (kappa5_1 N t + 1) * (kappa14_1 N q d t + 1) + (kappa20_1 N q t + 1) * kappa12_1 N q d t * (1 + kappa20_1 N q t *
        kappa15_1 N q t) +
      kappa12_1 N q d t ≤ kappa_sum_fourth_power N q d t := by
  unfold kappa_sum_fourth_power
  have hr : kappa5_1 N t + 1 ≤ kappa12_1 N q d t := by
    unfold kappa12_1
    nlinarith [Nat.zero_le ((4 * kappa10_1 N q t + 3) * (kappa10_1 N q t + 1) * (kappa5_1 N t + 1)), Nat.zero_le
        (kappa10_1
        N q t)]
  set T := kappa12_1 N q d t
  set derivative_transformed_section := kappa14_1 N q d t
  set integral_and_residue_independent := kappa15_1 N q t
  set x := kappa20_1 N q t
  set e := kappa13_1 N q d t
  set B := T * (e + 1) + derivative_transformed_section + integral_and_residue_independent + x + 4 with hB
  have h_loc_17789 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : integral_and_residue_independent + 1 ≤ B := by omega
  have h_loc_15222 : derivative_transformed_section + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have finite_module_eq : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (kappa5_1 N t + 1) * (derivative_transformed_section + 1) ≤ B ^ 3 * (derivative_transformed_section + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_loc_17789).trans finite_module_eq)
  have h2 : (x + 1) * T * (1 + x * integral_and_residue_independent) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * integral_and_residue_independent ≤ (x + 1) * (integral_and_residue_independent + 1) := by nlinarith
    have e2 : T * ((x + 1) * (integral_and_residue_independent + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_loc_17789 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * integral_and_residue_independent) ≤ (x + 1) * (T * ((x + 1) * (integral_and_residue_independent + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_loc_17789.trans finite_module_eq
  calc (kappa5_1 N t + 1) * (derivative_transformed_section + 1) + (x + 1) * T * (1 + x * integral_and_residue_independent) + T
      ≤ B ^ 3 * (derivative_transformed_section + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (derivative_transformed_section + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h_loc_15222
    _ = B ^ 4 := by ring

private theorem kappa_le_global_bound (N q d t u : ℕ) : kappa14_1 N q d t ≤ kappa22_1 N q d t u := by
  unfold kappa22_1
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_kappa_twenty_two (N q d t u : ℕ) : 1 ≤ kappa22_1 N q d t u := by
  unfold kappa22_1
  exact Nat.one_le_pow _ _ (by omega)

private theorem packing_index_count_le (N q t : ℕ) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) : packing_index_count N q t g ≤ kappa15_1 N
    q t := by
  unfold packing_index_count kappa15_1
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * kappa5_1 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, kappa5_1 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5_1 N t := by simp
  calc kappa9_1 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8_1 N q ≤ kappa9_1 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9_1 N q t * (N * kappa5_1 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = kappa9_1 N q t * N * kappa5_1 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem witt_eval_mul_prod :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_scaled_comparison_maps,
            i)) -
            disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) *
              ∏ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.u g,
                  i)) ^ packing_index_count N q t g ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
        (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) := by
  have h := prime_matrix_condition_holds N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inl
      1))) i (one_le_kappa_twenty_two N q d t u)
  convert h using 1
  simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, map_sub, map_mul, map_prod, map_pow]

private theorem witt_eval_prod_erase :
    (∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
        (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (polynomial_index_family_1.A g, i)) * ∏ g' ∈ Finset.univ.erase g, disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.u g',
            i)) ^ packing_index_count N q t g') -
        C ((M : PrimeLocalAnalysis.padic_matrix_set_transform p) ^ kappa15_1 N q t) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
        (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) := by
  have h := prime_matrix_condition_holds N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_kappa_twenty_two N q d t u)
  convert h using 1
  simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, indexed_mv_polynomial, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem filtered_relation_of_sub_mem (J : Submodule K (Pol_101 K dep)) {φ' ψ' V : Pol_101 K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (h_arg_7859 : 0 ≤ D) (hφ : φ' ∈ weight_filtration_1 p dep K 1 1) (hψ : ψ' ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : Pol_101 K dep}
    (int_109 : Z ∈ Submodule.span K {V ^ T} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weight_filtration_1 p dep K 1 (D + T * (1 + S)) ⊔
      J * weight_filtration_1 p dep K 1 (D + T * (1 + S)) := by
  have adj_101 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h_loc_2522 : ψ' ^ T ∈ weight_filtration_1 p dep K 1 T := by simpa using pow_mem_weight_filtration_4 hψ T
  have h_loc_24468 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weight_filtration_1 p dep K 1 (T * (1 +
      S)) := by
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
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weight_filtration_1 p dep K 1 (D + T * (1 + S)) ⊔ J * weight_filtration_1 p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weight_filtration_1 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weight_filtration_1 p dep K 1 (T * (1 + S))) * weight_filtration_1 p dep K 1 D :=
            mul_le_mul' hlo_136 le_rfl
        _ = Submodule.span K {φ' ^ T} * weight_filtration_1 p dep K 1 D ⊔
              J * (weight_filtration_1 p dep K 1 (T * (1 + S)) * weight_filtration_1 p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (weight_filtration_mono_nat p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (unit_weight_filtration_mul_le p _ _).trans (weight_filtration_mono_nat p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weight_filtration_1 p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        weight_filtration_1 p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weight_filtration_1 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (unit_weight_filtration_mul_le p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h_loc_2522
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weight_filtration_mono_nat p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) int_109)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)

private theorem matrix_witt_lift_filtration (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (a : Fin (N - 1) →
    WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => kappa10_1 N q t + 1) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinate_lift p N q d t σ B M i g a) Q =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (indexed_witt_lift_3 p N q d t M i g a)
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N fun k => (g.2 k : ℕ))
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i
              g.1)) Q)) := by
  rw [matrix_witt_coordinate_lift]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← map_coordinate_eval, ← map_coordinate_eval]

private theorem indexed_witt_lift_distinguished (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => kappa10_1 N q t + 1) (indexed_witt_lift_3 p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (kappa10_1 N q t)⟩) = X (coordinate_relation_term_2 (kappa10_1 N q t) (polynomial_index_family_1.u g, i)) := by
  refine (ev_variable (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin (N + 1) => kappa10_1 N q t + 1) _ _).trans ?_
  simp [indexed_witt_lift_3, exists_universal_support_polynomial, coordinate_relation_term_2]

private theorem packing_power_mem_filtration (i : Fin d) (s : Finset (fin_prod_bounded_multiindex N q (kappa5_1 N t))) :
    (∏ g ∈ s, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
        (polynomial_index_family_1.u g, i)) ^
        packing_index_count N q t g) ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (∑ g ∈ s, (packing_index_count N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one p (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_index_family_1 N q d (kappa5_1 N t) × Fin
        d) (kappa10_1 N q t)
      (polynomial_index_family_1.exists_bounded_degree_map, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one p (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d)
        (kappa10_1 N q t)
      (polynomial_index_family_1.u g, i)) (packing_index_count N q t g)
    rw [mul_one] at h
    exact mul_mem_weight_filtration_add_2 h ih

private theorem witt_matrix_polynomial_family (h_le_532 : weighted_atlas_submodule_membership) (hM : ¬ (p : ℤ) ∣ M)
    (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => kappa10_1 N q t + 1) (γ : ℝ) (hP : P ∈ weighted_polynomial_subspace p _ _ 1 γ)
    (h_ne_zero_669 : 0 ≤ γ) (hγ : γ ≤ kappa22_1 N q d t u)
    (h_loc_11950 : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5_1 N t) →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N e)
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i
              f)) P) ∈
        weighted_atlas_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N ((kappa9_1 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8_1 N q) *
            kappa12_1 N q d t +
          (kappa10_1 N q t + 1) * (kappa5_1 N t + 1)))
    (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a) P ∈
      Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
              (polynomial_index_family_1.u g, i)) ^
            (packing_index_count N q t g * kappa12_1 N q d t)} * weight_filtration_1 p _ _ 1 ((kappa5_1 N t + 1) * (γ + 1)) ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) * weight_filtration_1 p _ _ 1 ((kappa5_1 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  have hr0 : (0 : ℝ) ≤ (kappa5_1 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (kappa5_1 N t : ℝ) := Nat.cast_nonneg _
  have hle_118 : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 hP b hb).le
  have hPx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i
      a) P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
    have h := witt_substitution_weight_bound (fun _ : Fin N => kappa10_1 N q t + 1)
      (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
      (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_weight_filtration_2 p N q d t i a j hl) hle_118
    simpa using h
  by_cases hG : packing_index_count N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (weight_filtration_mono_nat p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with h_arg_13085
  have h_le_6149 : ∀ k, e k ≤ kappa5_1 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have h_loc_10555 : packing_index_count N q t g = kappa9_1 N q t * ((∑ k, e k) - 1) - kappa8_1 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [h_loc_10555, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have h_le_7763 : kappa8_1 N q ≤ kappa9_1 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [h_loc_10555]; omega)
  have h_loc_4305 : ((packing_index_count N q t g * kappa12_1 N q d t : ℕ) : ℝ) =
      (kappa9_1 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8_1 N q) * kappa12_1 N q d t := by
    rw [h_loc_10555, Nat.cast_mul, Nat.cast_sub h_le_7763, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a) P =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinate_lift p N q d t σ B M i g a + witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (ev_eq_of_truncate_eq fun j => witt_pair_of_coprime p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ hM
        dif_105 i g a j) P
  have hsplit := witt_coordinate_lift_evaluation (k := kappa22_1 N q d t u) P hP hγ hr0
    (matrix_witt_coordinate_lift p N q d t σ B M i g a) (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a)
    (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) (witt_coordinate_lift_of_maps p N q d t σ B M i g a)
    (fun j l hl => witt_transform_weight_bound p N q d t σ B M i g a j hl)
    (fun j l hl => witt_image_coeff_bound p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinate_lift p N q d t σ B M i g a +
    witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) P) (∑ I ∈ (eventually_distance_bound_of_rationality p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) P).support
        with finrank_adjoin_le_card_of_galois_labels p 1 I < 1,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinate_lift p N q d t σ B M i g a) (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I P) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weight_filtration_mono_nat p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : finrank_adjoin_le_card_of_galois_labels p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have h_loc_1310 := h_le_532 p (PrimeLocalAnalysis.padic_matrix_set_transform p) N (kappa5_1 N t) (kappa10_1 N q t) 1 (witt_matrix_image p N q d σ B i g.1) e P _
    (witt_image_det_coeff_zero_ne_zero (p := p) (N := N) (q := q) (d := d) σ B dif_105 i g.1) h_le_6149 (h_loc_11950 g.1
        e he0 h_le_6149) I
    (by exact_mod_cast hI1.le)
  have h_loc_24133 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N e)
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i g.1))
        (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I P)) ∈
      weighted_atlas_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N ((packing_index_count N q t g * kappa12_1 N q d t : ℕ) : ℝ) := by
    rw [h_loc_4305]
    convert h_loc_1310 using 2
    push_cast
    ring
  have h_le_3407 := weight_filtration_transfer (p := p) (N := N) (t := t) (kappa10_1 N q t) e h_le_6149 (witt_matrix_image p N q d
      σ B i g.1)
    (mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 (derivative_mem_weighted_subspace I hP) b hb).le)
  obtain ⟨Q', hQ', h_le_3299⟩ := distinguished_variable_factorization p (kappa10_1 N q t) N (packing_index_count N q t g *
      kappa12_1 N q d t)
    le_rfl h_loc_24133 h_le_3407
  have hbase : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinate_lift p N q d t σ B M i g a) (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I P) =
      disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.u
              g, i)) ^
              (packing_index_count N q t g * kappa12_1 N q d t) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (indexed_witt_lift_3 p N q d t M i g a) Q' := by
    rw [matrix_witt_lift_filtration, hQ', map_mul, map_pow, indexed_witt_lift_distinguished, witt_variable_eq_coordinate_pow, ← pow_mul]
  have h_mem_2422 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (indexed_witt_lift_3 p N q d t M i g a) Q' ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((kappa5_1 N t + 1) * γ) := by
    have h := witt_substitution_weight_bound (fun _ : Fin (N + 1) => kappa10_1 N q t + 1)
      (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (indexed_witt_lift_3 p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using indexed_lift_coeff_mem p N q d t M i g a k hl) h_le_3299
    refine weight_filtration_mono_nat p ?_ h
    have : (0 : ℝ) ≤ ((packing_index_count N q t g * kappa12_1 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_loc_17384 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) (monomial I 1) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (kappa5_1 N t + 1) := by
    have h_monic_17 : (monomial I (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈ weight_filtration_1 p (fun _ : Fin N => kappa10_1 N q t +
        1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (finrank_adjoin_le_card_of_galois_labels p 1 I) := mem_iff_support_weight_le.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := witt_substitution_weight_bound (fun _ : Fin N => kappa10_1 N q t + 1)
      (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103
          j₁ j₂ i g a) hr0
      (fun j l hl => witt_pair_lift_identity p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j hl) h_monic_17
    exact weight_filtration_mono_nat p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact weight_filtration_mono_nat p (by nlinarith) (mul_mem_weight_filtration_add_2 h_mem_2422 h_loc_17384)
end type


section top

theorem prime_matrix_filtration_estimate : polynomial_degree_condition_10 := by
  intro h_le_532 N q d t u hN hd p _ hkp R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ hM dif_105 i a P γ hP hγ h_loc_11950
  classical
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, padic_polynomial_family, map_zero, mul_zero]
    exact zero_mem _
  have h_ne_zero_669 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_weighted_polynomial_subspace_iff.1 hP b (mem_support_iff.2 hb)]
    exact degree_nonneg_of_effective (fun _ => zero_le_one) b
  have h_loc_9386 : γ ≤ kappa22_1 N q d t u := hγ.trans (by exact_mod_cast kappa_le_global_bound N q d t u)
  have hr0 : (0 : ℝ) ≤ (kappa5_1 N t : ℝ) := Nat.cast_nonneg _
  set J := associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
    (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) with blo_104
  set D : ℝ := ((kappa5_1 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i
      a) P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D := by
    have hle_118 : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 hP b hb).le
    have h := witt_substitution_weight_bound (fun _ : Fin N => kappa10_1 N q t + 1)
      (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
      (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_weight_filtration_2 p N q d t i a j hl) hle_118
    refine weight_filtration_mono_nat p ?_ h
    nlinarith
  have hc : ((M : PrimeLocalAnalysis.padic_matrix_set_transform p) ^ kappa15_1 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p M).1 h)
  have h4 := weight_filtration_combination p J
    (fun g => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
        (polynomial_index_family_1.u g, i)))
    (fun g => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
        (polynomial_index_family_1.A g, i)))
    (packing_index_count N q t) (kappa12_1 N q d t) _ hc (fun g => lifted_variable_mem_weight_filtration_one p _ _) (fun g => lifted_variable_mem_weight_filtration_one p _ _)
    (witt_eval_prod_erase p N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i) hPx
    (fun g => witt_matrix_polynomial_family p N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ h_le_532 hM dif_105 i a P γ hP h_ne_zero_669
        h_loc_9386 h_loc_11950 g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (packing_index_count N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have h_ne_zero_9 : (0 : ℝ) ≤ D + Fintype.card (fin_prod_bounded_multiindex N q (kappa5_1 N t)) * kappa12_1 N q d t *
      (1 + ∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (packing_index_count N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := filtered_relation_of_sub_mem p J (kappa12_1 N q d t) hS0 h_ne_zero_9 (lifted_variable_mem_weight_filtration_one
      p _ _) (lifted_variable_mem_weight_filtration_one p _ _)
    (packing_power_mem_filtration p N q d t i Finset.univ) (witt_eval_mul_prod p N q d t u σ B h_loc_13883 M M₀
        sec_103 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine weight_filtration_le_sup p _ _ ?_ h5
  have hcard : (Fintype.card (fin_prod_bounded_multiindex N q (kappa5_1 N t)) : ℝ) = kappa20_1 N q t := by
    simp [fin_prod_bounded_multiindex, kappa20_1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h_le_7875 : ∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (packing_index_count N q t g : ℝ) ≤ kappa20_1 N q t * kappa15_1 N q t := by
    calc ∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (packing_index_count N q t g : ℝ) ≤ ∑ _g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (kappa15_1
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast packing_index_count_le N q t g
      _ = kappa20_1 N q t * kappa15_1 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have h_loc_11972 : (((kappa5_1 N t + 1) * (kappa14_1 N q d t + 1) + (kappa20_1 N q t + 1) * kappa12_1 N q d t *
      (1 + kappa20_1 N q t * kappa15_1 N q t) + kappa12_1 N q d t : ℕ) : ℝ) ≤ kappa_sum_fourth_power N q d t := by
    exact_mod_cast kappa_le_polynomial_degree_estimate N q d t
  push_cast at h_loc_11972
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ kappa12_1 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ kappa20_1 N q t := Nat.cast_nonneg _
  have h1 : ((kappa5_1 N t : ℝ) + 1) * (γ + 1) ≤ ((kappa5_1 N t : ℝ) + 1) * (kappa14_1 N q d t + 1) := by
    have : γ ≤ kappa14_1 N q d t := hγ
    nlinarith
  have h2 : (kappa20_1 N q t : ℝ) * kappa12_1 N q d t * (1 + ∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (packing_index_count N q t g
      : ℝ)) ≤
      kappa20_1 N q t * kappa12_1 N q d t * (1 + kappa20_1 N q t * kappa15_1 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (kappa12_1 N q d t : ℝ) * (1 + ∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (packing_index_count N q t g : ℝ)) ≤
      kappa12_1 N q d t * (1 + kappa20_1 N q t * kappa15_1 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds_1.EffectiveSubspace_1
