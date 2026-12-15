module
public import P.CoeffAddPowMemSpan_M84126
public import P.WittConditionUniversalPolynomial_M69819

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section log_estimate_eq
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem universal_support_polynomial_coeff {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : RelationTerm fun _ : ι => n) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem eval_relation_variable {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : WittCoordinateLift p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : RelationTerm fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem weighted_coordinate_mem_subspace {dep : ι → ℕ} (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (exists_monic_division_degree_bound p v) := by
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
  simp

private theorem fin_prod_mem_weight_filtration_mul {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → Pol_101 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weight_filtration_1 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [finrank_adjoin_le_card_of_galois_labels]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_filtration_add_2 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem prod_mem_weighted_subspace {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → Pol_101 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ weighted_polynomial_subspace p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weighted_polynomial_subspace p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [finrank_adjoin_le_card_of_galois_labels]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_filtration_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem mem_binary_padic_weight_filtration_of_le {dep : ι → ℕ} {Q : Pol_101 K dep} {γ γ' : ℝ} (h : Q ∈ weight_filtration_1 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_filtration_1 p dep K 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

private def relation_fiber_equiv_fin (n : ℕ) (l : ι) : {v : RelationTerm (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem prod_relation_terms_split [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : RelationTerm (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : RelationTerm (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : RelationTerm (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (relation_fiber_equiv_fin n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sum_split_relation_fiber [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : RelationTerm (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : RelationTerm (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : RelationTerm (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (relation_fiber_equiv_fin n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem weighted_relation_eq_sum [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem unit_monomial_eq_variable_product [Fintype ι] {dep : ι → ℕ} (a : Mat_100 dep) :
    (monomial a (1 : K) : Pol_101 K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem prod_coeff_powers_split [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : Mat_100 fun _ : ι => n) :
    (monomial a (1 : K) : Pol_101 K fun _ : ι => n) =
      (∏ j : Fin n, (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : RelationTerm (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [unit_monomial_eq_variable_product, prod_relation_terms_split n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [universal_support_polynomial_coeff l j.2]
  exact rfl

private theorem relation_term_weight_eq_1 {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    exists_monic_division_degree_bound p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end log_estimate_eq

private theorem pow_succ_div_pow_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem adjoint_span_weight_bound (hW : polynomial_specialization_condition_9) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (h_loc_8860 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : Mat_100 fun _ : level_polynomial_data R => n) (h_mem_2379 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ E) (h_le_4758 : (g : ℝ) + 1 ≤ finrank_adjoin_le_card_of_galois_labels p (level_height R) a) :
    (monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (level_polynomial_data R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F)) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inr (e, 1)) with h_loc_14994
  set ρ := exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 2) - W with h_loc_19799
  have hrel : bivariate_witt_lift p n R F (Sum.inr e) = ρ := by
    rw [h_loc_19799, h_loc_14994]
    simp [bivariate_witt_lift, level_polynomial]
  have h_lt_1233 : W + ρ = exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 2) := by
    rw [h_loc_19799]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with h_loc_22791
  set hypersurface_presentation_inr : ℝ := ∑ v : {v : RelationTerm (fun _ : level_polynomial_data R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * exists_monic_division_degree_bound p v.1
    with h_arg_3487
  have h_mem_1729 : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * exists_monic_division_degree_bound p (dep := fun _ : level_polynomial_data R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [h_loc_22791]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [relation_term_weight_eq_1 hn]; ring
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + hypersurface_presentation_inr := by
    rw [weighted_relation_eq_sum, sum_split_relation_fiber n (Sum.inl 2), ← h_mem_1729, h_arg_3487]
    simp
  have h_le_2241 : finrank_adjoin_le_card_of_galois_labels p (level_height R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [weighted_relation_eq_sum, sum_split_relation_fiber n (Sum.inl 2), ← h_mem_1729]
    have h2 : ∑ v : {v : RelationTerm (fun _ : level_polynomial_data R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (level_height R v.1.1.1 * exists_monic_division_degree_bound p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [level_height, v.2]
    rw [h2, add_zero]
    simp [level_height]
  have hdR : 0 ≤ hypersurface_presentation_inr := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (monic_division_degree_bound_pos (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + hypersurface_presentation_inr ≤ E := exists_weighted_homogeneous_monic_relation ▸ h_mem_2379
  have h_loc_11898 : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := h_le_2241 ▸ h_le_4758
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have h_loc_1940 : 0 ≤ E := by linarith
  have h_le_274 : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + hypersurface_presentation_inr) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans h_loc_8860
  have h_le_6941 : E ≤ k := by nlinarith
  have h_loc_19305 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 h_loc_11898
    exact_mod_cast h1
  have h_mem_1522 : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => pow_mem_weight_filtration_4 (coeff_mem_weight_filtration_3 n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, pow_succ_div_pow_eq hn]
    ring
  have h_loc_22769 : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => pow_mem_weight_filtration_4 (product_coeff_weight_bound n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, pow_succ_div_pow_eq hn]
    ring
  set valuation_filtration_piece := ∏ v : {v : RelationTerm (fun _ : level_polynomial_data R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) ^ a v.1 with h_arg_9770
  have h_loc_15205 : valuation_filtration_piece ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 hypersurface_presentation_inr :=
    fin_prod_mem_weight_filtration_mul _ _ _ fun v _ => pow_mem_weight_filtration_4 (mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 (weighted_coordinate_mem_subspace v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * valuation_filtration_piece := by
    rw [h_lt_1233, h_arg_9770]
    exact prod_coeff_powers_split n (Sum.inl 2) a
  have hlo_136 := coeff_add_pow_mem_span (K := PrimeLocalAnalysis.padic_matrix_set_transform p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have height_cons_one_le_sum : 0 < n := by omega
  have h_loc_16210 : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (level_polynomial_data R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), height_cons_one_le_sum⟩ : RelationTerm fun _ : level_polynomial_data R => n) ^ p ^ (n - 1) := by
    simp only [disjoint_average_norm_dist_bounds, map_X, aeval_X]
    rw [universal_support_polynomial_coeff (Sum.inr (e, 0)) height_cons_one_le_sum] <;> exact rfl
  rw [h_loc_16210, hmono]
  revert hlo_136
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [h_loc_22791, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * valuation_filtration_piece =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * valuation_filtration_piece) := by
      rw [Finset.prod_mul_distrib]; ring
    have h_lt_877 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * valuation_filtration_piece ∈
        weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
      rw [hsplit]
      refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (h_loc_22769 c) (mul_mem_weight_filtration_add_2 (h_mem_1522 b) h_loc_15205)) ?_
      refine le_trans ?_ h_le_274
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + hypersurface_presentation_inr) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + hypersurface_presentation_inr := by
        rw [← hN', add_div]; ring
      have h3 : hypersurface_presentation_inr ≤ ((e : ℕ) + 1 : ℝ) * hypersurface_presentation_inr := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set monomial_exponent_array := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : RelationTerm fun _ : level_polynomial_index R => n) :
          Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_index R => n) ^ c i with h_arg_5975
        have exi_115 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_index R => n) (bivariate_witt_lift p n R F) monomial_exponent_array =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [h_arg_5975, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, eval_relation_variable, hrel]
        have hrm := prod_mem_weighted_subspace (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          RelationTerm fun _ : level_polynomial_index R => n) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_index R => n) ^ c i)
          (fun i => (c i : ℝ) * exists_monic_division_degree_bound p (dep := fun _ : level_polynomial_index R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => pow_mem_weighted_polynomial_subspace (weighted_coordinate_mem_subspace _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * exists_monic_division_degree_bound p (dep := fun _ : level_polynomial_index R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [relation_term_weight_eq_1 hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have hle_103 : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have has_independent_restrictions : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right hle_103 hs0.le
          linarith
        rw [← exi_115]
        refine Submodule.mem_map_of_mem (f := (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_index R => n)
          (bivariate_witt_lift p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact mem_filtration_iff_support.2 fun x hx => by rw [mem_weighted_polynomial_subspace_iff.1 hrm x hx, hγ]; exact has_independent_restrictions
        · exact mem_iff_support_weight_le.2 fun x hx => by rw [mem_weighted_polynomial_subspace_iff.1 hrm x hx, hγ]; exact hle
      · refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (h_mem_1522 b) h_loc_15205) ?_
        refine le_trans ?_ h_le_274
        have h_le_3292 : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right h_le_3292 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : hypersurface_presentation_inr ≤ ((e : ℕ) + 1 : ℝ) * hypersurface_presentation_inr := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : RelationTerm (fun _ : level_polynomial_data R => n) := ⟨(Sum.inr (e, 0), 0), height_cons_one_le_sum⟩ with h_arg_14501
      have hdvd : (X v0 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (level_polynomial_data R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * valuation_filtration_piece =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * valuation_filtration_piece) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine mem_filtration_of_monomial_mul (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact h_lt_877

theorem polynomial_condition_of_prime (hW : polynomial_specialization_condition_9) : witt_level_weight_filtered_membership := by
  intro p _ n k R F g e E P hn h_loc_8860 hP
  classical
  obtain ⟨h_ne_zero_828, h_le_6047⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (adjoint_span_weight_bound hW F g e E hn h_loc_8860 a (mem_iff_support_weight_le.1 h_ne_zero_828 a ha) (mem_filtration_iff_support.1 h_le_6047 a ha))

end w_arith.Roth_1
