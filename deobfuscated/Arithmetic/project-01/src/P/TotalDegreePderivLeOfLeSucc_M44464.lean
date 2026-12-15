module
public import P.LocalReconstructionWeight_M55670
public import P.CoreCondition_M32452
public import P.MapAevalInt_M27647
public import P.ExistsBoundedCounterexampleCondition_M37490

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith MultivariatePolynomials_2

namespace PolynomialVariables_3

private theorem total_degree_pderiv_le_of_le_succ {σ : Type} (f : MvPolynomial σ ℤ) (j : σ) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hc : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h1 := le_totalDegree (mem_support_iff.mpr hc)
  have e : (m + Finsupp.single j 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  simp only [e] at h1
  omega

private theorem total_degree_det_le_card_mul_2 {σ n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a b, (M a b).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a, (M (σ' a) a).totalDegree ≤ ∑ _a : n, D := Finset.sum_le_sum fun a _ => h _ _
    _ = Fintype.card n * D := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι)

omit [Fintype ι] in
private theorem jacobian_factor_degree_bound :
    ∃ q : MvPolynomial ι ℤ,
      V.Δ = (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det * q ∧
        q.totalDegree ≤ V.Δ.totalDegree := by
  obtain ⟨q, hq⟩ := V.mul_right_compatibility
  by_cases hM : (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0
  · exact ⟨0, by rw [hq, hM, zero_mul, mul_zero], by simp⟩
  by_cases tan_101 : q = 0
  · exact ⟨0, by rw [hq, tan_101], by simp⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, totalDegree_mul_of_isDomain hM tan_101]
  omega

private def dependent_coordinate_atlas : V.dependent → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) :=
  fun j => X (binary_relation_term_2 (j : ι))

private theorem binary_relation_mem_weight_space {s : ℕ} (hs : V.jacobian_level_condition s) :
    ∃ E : ℕ, E ≤ polynomial_size_cutoff_1 s ∧ ∀ (p : ℕ) [Fact p.Prime] (l : ι),
    ∃ L, local_value_condition p V 1 (p * E) L ∧
      V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l) - nested_polynomial_hom _ L ∈ weight_sublevel_set p V E := by
  obtain ⟨q, hq, h_loc_14663⟩ := jacobian_factor_degree_bound V
  set bounded_coordinate_condition := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_loc_5860
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (bounded_coordinate_condition.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, ?_, ?_⟩
  · have hn : Fintype.card V.dependent ≤ s := by
      rw [Fintype.card_coe]
      exact V.dependent.card_le_univ.trans hs.1
    have hm : Fintype.card ι ≤ s := hs.1
    have h_le_6942 : V.Δ.totalDegree ≤ s := hs.2.2.1
    have hpd : ∀ i (j : ι), (pderiv j (V.eqn i)).totalDegree ≤ s := fun i j =>
      (total_degree_pderiv_le_of_le_succ _ _).trans (hs.2.1 i).1
    have hadj : ∀ d i, (bounded_coordinate_condition.adjugate d i).totalDegree ≤ Fintype.card V.dependent * s := by
      intro d i
      rw [Matrix.adjugate_apply]
      refine total_degree_det_le_card_mul_2 _ _ fun a b => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hb : b = d
        · subst hb
          simp
        · simp [hb]
      · simpa [h_loc_5860] using hpd a b
    have h1 : ∑ d, ∑ i, (bounded_coordinate_condition.adjugate d i).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card V.dependent * (Fintype.card V.dependent * s)) :=
      calc ∑ d, ∑ i, (bounded_coordinate_condition.adjugate d i).totalDegree
          ≤ ∑ _d : V.dependent, ∑ _i : V.dependent, Fintype.card V.dependent * s :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => hadj d i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card ι * s) :=
      calc ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree
          ≤ ∑ _i : V.dependent, ∑ _j : ι, s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpd i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : ∑ i, (V.eqn i).totalDegree ≤ Fintype.card V.dependent * s :=
      calc ∑ i, (V.eqn i).totalDegree ≤ ∑ _i : V.dependent, s :=
            Finset.sum_le_sum fun i _ => (hs.2.1 i).1
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have g1 := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul_right s hn))
    have g2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right s hm)
    have lift_compatibility_of_intertwining := Nat.mul_le_mul_right s hn
    have hqs : q.totalDegree ≤ s := h_loc_14663.trans h_le_6942
    have hle_121 : E ≤ s + s * (s * (s * s)) + s * (s * s) + s * s + s := by
      rw [hE]
      omega
    refine hle_121.trans ?_
    simp only [polynomial_size_cutoff_1]
    nlinarith [Nat.zero_le (s * (s * (s * s))), Nat.zero_le (s * (s * s)), Nat.zero_le (s * s)]
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p) :=
      (frobenius (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) g ^ p := fun g => rfl
    have h_le_8803 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (bivariate_total_degree_map_le _ g))
    let ψ : MvPolynomial ι ℤ →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) :=
      (quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = disjoint_average_norm_dist_bounds p _ _ (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) g) := fun g => by
      rw [frobenius_map_eq_pow]
      rfl
    choose h h_le_6853 hrel using fun i => exists_dependent_partial_relation p V i
    let h_loc_11461 : V.dependent → MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (bounded_coordinate_condition.adjugate d i)) * h_loc_11461 i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have root_relations : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hS2 : ∀ i, (bounded_coordinate_condition.adjugate d i).totalDegree ≤
          ∑ d', ∑ i', (bounded_coordinate_condition.adjugate d' i').totalDegree := fun i =>
        (Finset.single_le_sum (f := fun i' => (bounded_coordinate_condition.adjugate d i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun d' => ∑ i', (bounded_coordinate_condition.adjugate d' i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
      have h_loc_10561 : ∀ i, local_value_condition p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (h_loc_11461 i) := by
        intro i
        refine local_value_condition.add p V (local_value_condition.pol_100 p V _ _ fun j hj => ?_) ?_
        · refine local_value_condition.mono p V (local_value_condition.mul p V (local_value_condition_constant p V _)
            (local_value_variable_of_independent p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (h_le_8803 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine local_value_condition.mono p V (local_value_condition_constant p V _) (Nat.zero_le _) ?_
          have := (h_le_6853 i).trans (Nat.mul_le_mul_left p (root_relations i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have h_loc_16756 : local_value_condition p V 1 (p * (∑ d', ∑ i', (bounded_coordinate_condition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (bounded_coordinate_condition.adjugate d i)) * h_loc_11461 i) := by
        refine local_value_condition.pol_100 p V _ _ fun i _ => ?_
        refine local_value_condition.mono p V (local_value_condition.mul p V (local_value_condition_constant p V _) (h_loc_10561 i)) le_rfl ?_
        have := (h_le_8803 (bounded_coordinate_condition.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine local_value_condition.mono p V (local_value_condition.exi_106 p V
        (local_value_condition.mul p V (local_value_condition_constant p V (φ q)) h_loc_16756)) le_rfl ?_
      have hq' := h_le_8803 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (bounded_coordinate_condition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * bounded_coordinate_condition.adjugate d i), fun i => ?_, ?_⟩
      · refine mem_binary_padic_weight_filtration_of_le (quadratic_map_mem_filtration p _ (φ (q * bounded_coordinate_condition.adjugate d i))) ?_
        have hS2 : (bounded_coordinate_condition.adjugate d i).totalDegree ≤
            ∑ d', ∑ i', (bounded_coordinate_condition.adjugate d' i').totalDegree :=
          (Finset.single_le_sum (f := fun i' => (bounded_coordinate_condition.adjugate d i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d' => ∑ i', (bounded_coordinate_condition.adjugate d' i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
        have le_one_sub_inv_mul : q.totalDegree + (bounded_coordinate_condition.adjugate d i).totalDegree ≤ E := by rw [hE]; omega
        have iterate_two_pow_le_ack : (φ (q * bounded_coordinate_condition.adjugate d i)).totalDegree ≤ p * E :=
          (h_le_8803 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans le_one_sub_inv_mul))
        have iterate_ack_le_higher_ack : ((φ (q * bounded_coordinate_condition.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast iterate_two_pow_le_ack
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix bounded_coordinate_condition with h_le_3085
        have hadj : ∀ i, ψ (bounded_coordinate_condition.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [h_le_3085, ← RingHom.map_adjugate]
          rfl
        have dif_105 : V.quadratic_polynomial_atlas p = Mat.det * ψ q := by
          rw [JacobianSystem.quadratic_polynomial_atlas, ← hψ, hq, map_mul, RingHom.map_det]
        have h_mem_588 : ∀ i, (V.witt_constraint_polynomials p i).coeff 1 =
            Matrix.mulVec Mat (dependent_coordinate_atlas p V) i + nested_polynomial_hom _ (h_loc_11461 i) := fun i => by
          rw [hrel i]
          simp only [h_loc_11461, map_add, map_sum, map_mul, nested_polynomial_hom_const, Matrix.mulVec, dotProduct,
            dependent_coordinate_atlas, h_le_3085, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_loc_5860]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [nested_polynomial_hom, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : nested_polynomial_hom _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => nested_polynomial_hom _ (h_loc_11461 i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, nested_polynomial_hom_const, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * bounded_coordinate_condition.adjugate d i) * (V.witt_constraint_polynomials p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.witt_constraint_polynomials p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.witt_constraint_polynomials p i).coeff 1) =
            Matrix.mulVec Mat (dependent_coordinate_atlas p V) + (fun i => nested_polynomial_hom _ (h_loc_11461 i))
              from funext h_mem_588,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, dif_105]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dependent_coordinate_atlas, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine local_value_condition.mono p V (local_value_condition.mul p V (local_value_condition_constant p V _) (local_value_variable_of_independent p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (bivariate_total_degree_map_le _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l) -
          nested_polynomial_hom _ (C (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, nested_polynomial_hom_const, quadratic_atlas_eq_frobenius, map_pow]
        simp [nested_polynomial_hom]
      rw [e]
      exact zero_mem_weight_space p V _

omit [Fintype ι] in
private theorem binary_exponent_weight_bound (N₀ : ℕ) (infinite_place_bounds_1 : ℝ) (h_ne_zero_697 : 0 ≤ infinite_place_bounds_1) (k : ℕ)
    (hL : ∀ l, ∃ L, local_value_condition p V 1 (p * N₀) L ∧
      V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l) - nested_polynomial_hom _ L ∈ weight_sublevel_set p V infinite_place_bounds_1)
    (a : Mat_100 (fun _ : ι => 2)) (ha : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k) :
    quadratic_atlas_bound p V (adjoint_degree a) (binary_weight a + adjoint_degree a * (p * N₀))
      ((binary_weight a : ℝ) / p +
        adjoint_degree a * (infinite_place_bounds_1 + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [binary_weight, adjoint_degree] using quadratic_bound_one p V
  | single_add v e a _ _ ih =>
    have h1 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e + a) = finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e) + finrank_adjoin_le_card_of_galois_labels p 1 a :=
      map_add _ _ _
    have module_condition_of_valuation_and_aut : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e) := degree_nonneg_of_effective (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := weight_one_eq_binary_div_add_degree p (Finsupp.single v e + a)
    have e1 : adjoint_degree (Finsupp.single v e + a) = e * v.1.2 + adjoint_degree a := by
      rw [adjoint_degree, adjoint_degree, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : binary_weight (Finsupp.single v e + a) = e * (1 - v.1.2) + binary_weight a := by
      rw [binary_weight, binary_weight, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := quadratic_atlas_bound.quadratic_bound_mul_coordinate_pow p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine quadratic_atlas_bound.hei_100 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, h_ne_zero_1086, h_loc_6367⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have h_loc_8439 : (0 : ℝ) ≤ (binary_weight a : ℝ) / p := by positivity
      have hR : ((binary_weight a + adjoint_degree a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (adjoint_degree a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have lie_weight_generator : ((e + adjoint_degree a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have integral_linear_independence : (binary_weight a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + adjoint_degree a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right lie_weight_generator (by positivity)
        push_cast at lie_weight_generator hN ⊢
        rw [add_div, add_div]
        have : ((adjoint_degree a : ℝ) * (p * N₀)) / p = adjoint_degree a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (binary_weight a : ℝ) / p +
          adjoint_degree a * (infinite_place_bounds_1 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := quadratic_atlas_bound.quadratic_bound_linear_substitution p V iha hκ h_ne_zero_697 l L h_ne_zero_1086 h_loc_6367 e hR
      rw [show e + adjoint_degree a = adjoint_degree a + e by ring]
      refine quadratic_atlas_bound.hei_100 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

private theorem exists_uniform_witt_degree_bounds {s : ℕ} (hs : V.jacobian_level_condition s) (k : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)), A ∈ weight_filtration_1 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)))
      (B : V.dependent → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * separating_element_degree_bound s k) ∧
      (∀ i, B i ∈ weight_filtration_1 p _ _ 1 (polynomial_variable_bound s k)) ∧
      V.quadratic_polynomial_atlas p ^ k * A = nested_polynomial_hom _ Q + ∑ i, B i * (V.witt_constraint_polynomials p i).coeff 1 := by
  obtain ⟨N₀, hN₀, hL⟩ := binary_relation_mem_weight_space V hs
  have h_le_6942 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hc : k + N₀ * k + k * V.Δ.totalDegree ≤ separating_element_degree_bound s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_le_6942
    simp only [separating_element_degree_bound]
    nlinarith
  have hk₂ : k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree ≤
      polynomial_variable_bound s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_le_6942
    have inner : N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k) ≤
        polynomial_size_cutoff_1 s + s + 1 + separating_element_degree_bound s k + k := by
      simp only [separating_element_degree_bound]
      nlinarith
    have c2 := Nat.mul_le_mul_right k inner
    simp only [polynomial_variable_bound]
    omega
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_loc_5629 : ∀ a ∈ A.support, quadratic_atlas_bound p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := (mem_iff_support_weight_le.1 hA) a ha
    have hc := weight_one_eq_binary_div_add_degree p a
    have h_loc_8439 : (0 : ℝ) ≤ (binary_weight a : ℝ) / p := by positivity
    have hs : (adjoint_degree a : ℝ) ≤ k := by linarith
    have integral_linear_independence : (binary_weight a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ adjoint_degree a := by positivity
      linarith
    have hz' : binary_weight a ≤ p * k := by
      have : (binary_weight a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at integral_linear_independence
        linarith
      exact_mod_cast this
    have hs' : adjoint_degree a ≤ k := by exact_mod_cast hs
    have h1 := binary_exponent_weight_bound p V N₀ N₀ (by positivity) k (hL p) a hda
    have h2 := quadratic_atlas_bound.quadratic_bound_weaken p V h1 (k - adjoint_degree a)
    rw [show adjoint_degree a + (k - adjoint_degree a) = k by omega] at h2
    have h3 := quadratic_atlas_bound.bound_const_mul p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine quadratic_atlas_bound.hei_100 p V h3 ?_ ?_
    · have a1 : adjoint_degree a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - adjoint_degree a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have galois_compatibility_of_surjective_hom : ((k - adjoint_degree a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have evr_100 : (adjoint_degree a : ℝ) * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have blm_100 : ((k - adjoint_degree a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right galois_compatibility_of_surjective_hom (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (Mat_100 (fun _ : ι => 2)), s ⊆ A.support →
      quadratic_atlas_bound p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using quadratic_bound_zero p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact quadratic_atlas_bound.add p V (h_loc_5629 a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  have h_loc_18766 : ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k +
      k * V.Δ.totalDegree : ℕ) : ℝ) ≤ (polynomial_variable_bound s k : ℝ) := by exact_mod_cast hk₂
  have h_loc_13710 := quadratic_atlas_bound.hei_100 p V hfin (Nat.mul_le_mul_left p hc) h_loc_18766
  obtain ⟨Q, hQ, B, hB, hBe⟩ := h_loc_13710
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => hB i, ?_⟩
  rw [← hBe]
  ring

end PolynomialVariables_3

open PolynomialVariables_3

theorem polynomial_degree_estimate_2 : bounded_polynomial_family_4 := by
  intro T C hM ι _ _ V s k hs p _ _ A hA h_mem_816
  obtain ⟨Q, B, hQ, hB, h_loc_5482⟩ := exists_uniform_witt_degree_bounds V hs k p A hA
  set c := separating_element_degree_bound s k with hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h_le_6942 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have h_le_3407 : ∀ m, (Q.coeff m).totalDegree ≤ p * c := fun m => by
    by_cases hm : m ∈ Q.support
    · exact (hQ m hm).2.2
    · rw [notMem_support_iff.1 hm, totalDegree_zero]
      exact Nat.zero_le _
  have hQp : ∀ m, (Q.coeff m).totalDegree + 1 ≤ p * (c + 1) := fun m => by
    have := h_le_3407 m
    rw [Nat.mul_succ]
    omega
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p),
      (∀ i, (c' i).totalDegree ≤ C s * ((Q.coeff m).totalDegree + 1)) ∧
      map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ ^ (T s * ((Q.coeff m).totalDegree + 1)) *
          Q.coeff m = ∑ i, c' i * map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) (V.eqn i) :=
    fun m => hM ι V s hs (PrimeLocalAnalysis.padic_matrix_set_transform p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      vanishing_derivative_bound p V A h_mem_816 k Q B (fun m hm => (hQ m hm).1) h_loc_5482 m S x hx hΔ)
  choose c' h_le_3739 h_arg_14373 using hm
  set Δ' := map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ with h_loc_21985
  set N := p * (T s * (c + 1)) with hN
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ m, T s * ((Q.coeff m).totalDegree + 1) ≤ N := fun m => by
    calc T s * ((Q.coeff m).totalDegree + 1) ≤ T s * (p * (c + 1)) :=
          Nat.mul_le_mul_left _ (hQp m)
      _ = N := by rw [hN]; ring
  have key : ∀ m, V.quadratic_polynomial_atlas p ^ (T s * (c + 1)) * quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (Q.coeff m) =
      ∑ i, quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i) *
          (V.witt_constraint_polynomials p i).coeff 0 := by
    intro m
    rw [quadratic_atlas_eq_frobenius, ← pow_mul, ← map_pow, ← map_mul]
    have e : Δ' ^ (p * (T s * (c + 1))) * Q.coeff m =
        Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) *
          (Δ' ^ (T s * ((Q.coeff m).totalDegree + 1)) * Q.coeff m) := by
      rw [← mul_assoc (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))), ← pow_add,
        Nat.sub_add_cancel (parabolic_lie_automorphism_exp_of_nilpotent_ad m)]
    rw [e, h_arg_14373 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mapped_equation_eq, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, quadratic_monomial (PrimeLocalAnalysis.padic_matrix_set_transform p) m *
        quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
    else V.quadratic_polynomial_atlas p ^ (T s * (c + 1)) * B i, ?_, ?_⟩
  · intro i j
    have hk₂ : (0 : ℝ) ≤ (polynomial_variable_bound s k : ℝ) := by positivity
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_loc_17958 => ?_
      have h1 := monomial_mem_degree_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p) m
      have h2 := quadratic_map_mem_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
      refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 h1 h2) ?_
      have exists_weighted_homogeneous_monic_relation : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree ≤
          p * ((c + 1) * (s * T s + C s)) := by
        have a1 := totalDegree_mul (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))) (c' m i)
        have a2 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))).totalDegree ≤
            (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (bivariate_total_degree_map_le _ _))
        have a3 : (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree ≤ N * s :=
          Nat.mul_le_mul (Nat.sub_le _ _) h_le_6942
        have le_one_sub_inv_mul : (c' m i).totalDegree ≤ C s * (p * (c + 1)) :=
          (h_le_3739 m i).trans (Nat.mul_le_mul_left _ (hQp m))
        have iterate_two_pow_le_ack : N * s + C s * (p * (c + 1)) = p * ((c + 1) * (s * T s + C s)) := by
          rw [hN]; ring
        omega
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_loc_17958).2.1
      have hq : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
          ℝ) / p ≤ ((c + 1) * (s * T s + C s) : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
            ℝ) ≤ (p : ℝ) * (((c + 1) * (s * T s + C s) : ℕ) : ℝ) := by exact_mod_cast exists_weighted_homogeneous_monic_relation
        linarith
      simp only [two_function_iteration_bound, ← hc]
      push_cast at hq ⊢
      have : (0 : ℝ) ≤ s := by positivity
      linarith
    · simp only [hj, ite_false]
      have h1 : V.quadratic_polynomial_atlas p ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 V.Δ.totalDegree := by
        rw [quadratic_atlas_eq_frobenius]
        refine mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (quadratic_map_mem_filtration p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast bivariate_total_degree_map_le _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h1 (T s * (c + 1))) (hB i)) ?_
      have log_height_nat_cast_le_finrank_mul : T s * (c + 1) * V.Δ.totalDegree + polynomial_variable_bound s k ≤
          two_function_iteration_bound T C s k := by
        have a := Nat.mul_le_mul_left (T s * (c + 1)) h_le_6942
        simp only [two_function_iteration_bound, ← hc]
        nlinarith
      have hr : (((T s * (c + 1) * V.Δ.totalDegree + polynomial_variable_bound s k : ℕ)) : ℝ) ≤
          (two_function_iteration_bound T C s k : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
      push_cast at hr ⊢
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [show iterated_degree_bound_of_nat_map T s k = T s * (c + 1) + k by
      simp only [iterated_degree_bound_of_nat_map, ← hc]; ring]
    rw [pow_add, mul_assoc, h_loc_5482, mul_add, quadratic_map_eq_coeff_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end w_arith.AbelianHeights_1

