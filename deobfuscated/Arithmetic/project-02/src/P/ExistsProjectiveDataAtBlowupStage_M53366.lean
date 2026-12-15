import P.Count_M51156
import P.ResidueCongrMul_M48751
import P.ExistsRealizationWithPrescribedBasis_M15831
import P.ExistsHomogeneousDotProduct_M64458
import P.PolynomialSizeSumLe_M91104
import P.EffectiveFormBoundMono_M83746
import P.CoefficientHeightMonomialLe_M28704

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2 (coefficient_height_neg coefficient_height_add_le coefficient_height_sum_le_2 coefficient_height_mul_le coefficient_height_prod_le
  coefficient_height_monomial_le)
open Fintype (card)

namespace number_field_polynomial_of_abs_integrality

theorem alg_of_size_map_iff {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    Alg_102 (size L) y x ↔ Sized_1 2 L y x := Iff.rfl

theorem exists_bounded_nested_representation {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : Bounded_1 g P) :
    projective_point_field_condition 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem sized_of_algebraic_size {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : Alg_102 g y x) : Sized_1 2 L y x :=
  alg_of_size_map_iff.1 (alg_111 hg h)

theorem alg_of_size_add_1 (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem size_le_sq_of_lt_before {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [integral_abs_value_condition.size_succ]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem exists_projective_data_at_blowup_stage (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, one_add_sum_pos_and_ge g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, size_le_sq_of_lt_before fun k hk => Nat.find_min ex hk⟩

theorem size_add_le_span_bound {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ finrank_span_aeval_le a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [alg_of_size_add_1, finrank_span_aeval_le]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem alg_of_size_of_sized {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : Sized_1 2 (L + c) y x) :
    Alg_102 (finrank_span_aeval_le a g) y x :=
  alg_111 (size_add_le_span_bound hL hc) (alg_of_size_map_iff.2 h)

theorem genus_bound_one (a : ℕ) : submodule_dimension_bound_of_span (a + 3) 1 = 1000 * (a + 4) := by
  unfold submodule_dimension_bound_of_span
  ring

theorem sq_add_four_le_pow_two (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem le_pow_of_le_sq {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (sq_add_four_le_pow_two a))

theorem coefficient_height_X {ι : Type} (i : ι) : coefficient_height (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, coefficient_height_monomial_le]
  rfl

theorem coefficient_height_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    coefficient_height (rename f P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem unit_scaling_preserves_height_and_degree {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    coefficient_height (u • P) = coefficient_height P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, coefficient_height_neg, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem det_coefficient_bound {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, coefficient_height (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    coefficient_height M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (coefficient_height_sum_le_2 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, coefficient_height (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(unit_scaling_preserves_height_and_degree _ _).1]
          exact (coefficient_height_prod_le _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(unit_scaling_preserves_height_and_degree _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem sized_coordinate {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : Sized_1 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (two_le_twice_floor_exp_add_one L))
  · rw [sub_eq_add_neg]
    refine (coefficient_height_add_le _ _).trans ?_
    rw [coefficient_height_neg, coefficient_height_X, coefficient_height_X]
    exact (Nat.pow_le_pow_right (by norm_num) (two_le_twice_floor_exp_add_one L)).trans' (by norm_num)

theorem sized_inv {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : Sized_1 2 L y v) :
    Sized_1 2 (L + 1) y v⁻¹ := by
  refine alg_of_size_map_iff.1 (alg_111 ?_ (Pol_100.alg_size_arithmetic_closure.alg_of_size_inv_1 y (size L) v (alg_of_size_map_iff.2 h)))
  rw [integral_abs_value_condition.size_succ]
  exact Nat.mul_le_mul_right _ (two_le_twice_floor_exp_add_one L)

theorem sized_sum_of_card_le (hS : absolute_value_integrality_condition_1) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (h_ne_zero_72 : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, Sized_1 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : projective_point_field_condition 2 (size L) A) (hB : projective_point_field_condition 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    Sized_1 2 (L + 2 * submodule_dimension_bound_of_span a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs h_ne_zero_72 le_rfl hι hw
  have hu := law.1 A hA
  have wed_100 := sized_inv (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, Sized_1 2 (L + submodule_dimension_bound_of_span a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact integral_abs_value_condition.sized_mono (by norm_num) (by omega) hu
    · exact wed_100
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have exists_bounded_block_normal_form := hS a 2 (L + submodule_dimension_bound_of_span a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have eval2_smul_of_is_homogeneous : projective_point_field_condition 2 (size (L + submodule_dimension_bound_of_span a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact two_le_twice_floor_exp_add_one _
    · refine (coefficient_height_mul_le _ _).trans ?_
      rw [coefficient_height_X, coefficient_height_X]
      exact Nat.one_le_two_pow
  have h := exists_bounded_block_normal_form.1 _ eval2_smul_of_is_homogeneous
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact integral_abs_value_condition.sized_mono (by norm_num) (by omega) h

end number_field_polynomial_of_abs_integrality

open number_field_polynomial_of_abs_integrality in
theorem polynomial_height_bound_15 : LogarithmicHeights_1.number_field_polynomial_of_abs_integrality := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨h_loc_19327, hg, h_lt_325⟩ := exists_projective_data_at_blowup_stage g
    have h_mem_2490 : g ≤ size (h_loc_19327 + (a + 3)) := hg.trans (polynomial_size_bounds_mono_2 (by omega))
    have h := sized_sum_of_card_le hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_loc_19327 + (a + 3))
      (le_pow_of_le_sq hι) (fun l => sized_of_algebraic_size h_mem_2490 (hw l)) (exists_bounded_nested_representation h_mem_2490 hA)
      (exists_bounded_nested_representation h_mem_2490 hB) hB0 hx
    rw [genus_bound_one, show h_loc_19327 + (a + 3) + 2 * (1000 * (a + 4)) + 1 = h_loc_19327 + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact alg_of_size_of_sized h_lt_325 (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨h_loc_19327, hg, h_lt_325⟩ := exists_projective_data_at_blowup_stage g
    have h_mem_2490 : g ≤ size (h_loc_19327 + (a + 3)) := hg.trans (polynomial_size_bounds_mono_2 (by omega))
    have hc := integral_span_lift.elliptic_relation_descent hz hy
    have law := hS (a + 3) 2 (h_loc_19327 + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (le_pow_of_le_sq (by nlinarith)) (fun l => sized_of_algebraic_size h_mem_2490 (hyg l))
    have h := law.2 x (sized_of_algebraic_size h_mem_2490 hx) hy halg
    rw [genus_bound_one, show h_loc_19327 + (a + 3) + 1000 * (a + 4) = h_loc_19327 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact alg_of_size_of_sized h_lt_325 (by omega) h
  ·
    intro g M hM
    obtain ⟨h_loc_19327, hg, h_lt_325⟩ := exists_projective_data_at_blowup_stage g
    have h_mem_2490 : g ≤ size (h_loc_19327 + (a + 3)) := hg.trans (polynomial_size_bounds_mono_2 (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := det_coefficient_bound P fun i j => by simp only [P, Matrix.of_apply, coefficient_height_X, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (h_loc_19327 + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (one_add_sum_pos_and_ge n) (one_add_sum_pos_and_ge n)
        _ = size (n + 1) := (integral_abs_value_condition.size_succ n).symm
        _ ≤ size (h_loc_19327 + (a + 3)) := polynomial_size_bounds_mono_2 (by omega)
    have eval2_smul_of_is_homogeneous : projective_point_field_condition 2 (size (h_loc_19327 + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((one_add_sum_pos_and_ge n).trans (polynomial_size_bounds_mono_2 (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (h_loc_19327 + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact le_pow_of_le_sq ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (h_loc_19327 + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => sized_of_algebraic_size h_mem_2490 (hM p.1 p.2))
    have h := law.1 _ eval2_smul_of_is_homogeneous
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, genus_bound_one, show h_loc_19327 + (a + 3) + 1000 * (a + 4) = h_loc_19327 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact alg_of_size_of_sized h_lt_325 (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨h_loc_19327, hg, h_lt_325⟩ := exists_projective_data_at_blowup_stage g
    have h_mem_2490 : g ≤ size (h_loc_19327 + (a + 3)) := hg.trans (polynomial_size_bounds_mono_2 (by omega))
    obtain ⟨Q, hQ, h_ne_zero_368, h_loc_3705⟩ := integral_abs_value_condition.exists_polynomial_of_sized hz.1 (le_refl 2) (sized_of_algebraic_size h_mem_2490 hx)
    set S := size (h_loc_19327 + (a + 3) + 1) with h_loc_17124
    have hS2 : 2 ≤ S := two_le_twice_floor_exp_add_one _
    have hnS : n ≤ S := (by omega : n ≤ h_loc_19327 + (a + 3) + 1).trans (one_add_sum_pos_and_ge _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ coefficient_height (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using integral_abs_value_condition.iterate_pderiv_degree_height_bound o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have h_le_5357 : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := integral_abs_value_condition.derivation_mv_polynomial_aeval D (fun o : Option (Fin n) => o.elim x z) Q
    rw [h_ne_zero_368, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [h_le_5357, huB]
      linear_combination -hchain
    have hw : ∀ j, Sized_1 2 (h_loc_19327 + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact sized_of_algebraic_size (h_mem_2490.trans (polynomial_size_bounds_mono_2 (by omega))) hx
      · exact sized_coordinate z i
      · exact sized_of_algebraic_size (h_mem_2490.trans (polynomial_size_bounds_mono_2 (by omega))) (hDz i)
    have hBs : projective_point_field_condition 2 (size (h_loc_19327 + (a + 3) + 1 + 1)) B := by
      refine integral_abs_value_condition.mul_108 ⟨(hR none).1.trans (polynomial_size_bounds_mono_2 (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using integral_abs_value_condition.iterate_product_le_iterate (L := h_loc_19327 + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : projective_point_field_condition 2 (size (h_loc_19327 + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, integral_abs_value_condition.size_succ (h_loc_19327 + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [coefficient_height_neg]
        refine (coefficient_height_sum_le_2 _ _).trans ?_
        calc ∑ i, coefficient_height (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (coefficient_height_mul_le _ _).trans (by
                rw [coefficient_height_X, mul_one, coefficient_height_rename Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (h_loc_19327 + (a + 3) + 1 + 1) := integral_abs_value_condition.iterate_product_le_iterate (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact le_pow_of_le_sq (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact h_loc_3705
    have h := sized_sum_of_card_le hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_loc_19327 + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [genus_bound_one, show h_loc_19327 + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = h_loc_19327 + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact alg_of_size_of_sized h_lt_325 (by omega) h

end w_arith.LogarithmicHeights_1
