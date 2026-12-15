module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

private def filtered_polynomial_mul {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) (h : Monotone (filtered_polynomial_submodule F) ∧ (1 : A[X]) ∈ filtered_polynomial_submodule F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ filtered_polynomial_submodule F m → H ∈ filtered_polynomial_submodule F n →
        G * H ∈ filtered_polynomial_submodule F (m + n)) : AlgebraFiltration k A[X] where
  level := filtered_polynomial_submodule F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem prod_flat_map_eq_prod_map {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    polynomial_of_list (l.flatMap f) = (l.map fun x => polynomial_of_list (f x)).prod := by
  induction l with
  | nil => simp [polynomial_of_list]
  | cons x l ih => simp_all [polynomial_of_list]

private theorem map_list_polynomial {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (polynomial_of_list L).map f = polynomial_of_list (L.map f) := by
  simp [polynomial_of_list, Polynomial.map_list_prod, Function.comp_def]

private theorem witt_sub_coeff_zero {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem indexed_coefficient_poly_ne_zero {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : indexed_coefficient_poly r T i j l ≠ 0 := by
  unfold indexed_coefficient_poly
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem absolute_value_prime_polynomial_bound : number_field_place_condition_6 := by
  intro h_exists_185 _ h_loc_17384 h_loc_2669 h_arg_12065 h_loc_14542 height_bound_prod ten_101 h_arg_4853 hsplit h_loc_6490 h_loc_84 p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ valuation_polynomial_data hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := h_arg_12065 k (Ω → k) F
  have hC := (h_loc_14542 k (Ω → k) F).2.1
  let indexed_substitution_condition := filtered_polynomial_mul F (h_arg_12065 k (Ω → k) F)
  have h_loc_20503 : compare_local_sections p (X - 1 : (Ω → k)[X]) 1 ∈ filtered_polynomial_submodule F p := by
    have h := (h_loc_14542 k (Ω → k) F).2.2.1 p _ ((h_exists_185 p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (h_exists_185 p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → AnalyticLocalSection Q T i j → quadruple_pair_condition Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (witt_vector_polynomial p (a j ω) - witt_vector_polynomial p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, h_le_7775, h_loc_11510⟩ := hG T i j hch
    obtain ⟨hij, h_mem_2404, -, combine_arithmetic_bounds, hout⟩ := hch
    let valuation_algebra_map : ι × ι × ι × ι → Ω → k := fun q ω => cross_ratio (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => valuation_algebra_map (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let place_specialization_with_period_witness : (Ω → k)[X] := ∏ l ∈ A'ᶜ, indexed_coefficient_poly valuation_algebra_map T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then valuation_algebra_map (j, i, l, l') else valuation_algebra_map (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have h_loc_14909 : ∀ ω l, (indexed_coefficient_poly valuation_algebra_map T i j l).map (ev ω) =
        indexed_coefficient_poly (cross_ratio fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (h_loc_84 ι).1 _ _ (ev ω) valuation_algebra_map T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (combine_arithmetic_bounds l (hA hl))
    have hQp : place_specialization_with_period_witness ∈ filtered_polynomial_submodule F (2 * r) := by
      have h := (h_loc_2669 k (Ω → k)[X] indexed_substitution_condition).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (h_loc_84 ι).2.2.2 k (Ω → k) F valuation_algebra_map T i j l (fun h => hQ _ (combine_arithmetic_bounds l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (h_loc_2669 k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then valuation_algebra_map (j, i, l, l') else valuation_algebra_map (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have scaled_root_bound : ∀ l ∈ A', ν l * place_specialization_with_period_witness.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (place_specialization_with_period_witness.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [h_loc_14909, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (h_loc_84 ι).2.1 k _ T i j l l' (hinj ω) hij h_mem_2404 (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := height_bound_prod k (Ω → k) F ι A' β ν place_specialization_with_period_witness r (2 * r) r (Finset.card_le_univ _)
      hQp hν scaled_root_bound
    obtain ⟨V', hV', h_loc_24136⟩ := ten_101 p k (Ω → k) F P place_specialization_with_period_witness V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * witt_coordinate p (a j ω - a i ω)) + C ub * compare_local_sections p (X - 1) 1
    have hW : W ∈ filtered_polynomial_submodule F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ valuation_polynomial_data) h_loc_20503)
    let MinimalPole : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have h_mem_897 : ∀ b ∈ MinimalPole, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have h_loc_16680 : polynomial_of_list MinimalPole = P ^ (p + 1) := by
      rw [prod_flat_map_eq_prod_map, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [polynomial_of_list, List.map_replicate, List.prod_replicate]
    have hPQ : witt_auxiliary_polynomial_1 valuation_algebra_map T i j = P * place_specialization_with_period_witness := by
      rw [witt_auxiliary_polynomial_1, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have h_le_3987 := h_arg_4853.1 k (Ω → k) F MinimalPole (G * W * V') _ h_mem_897
      (hmul _ _ _ _ (hmul _ _ _ _ h_le_7775 hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle h_le_3987 using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := h_loc_6490 k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have h_loc_11871 := h_loc_11510 ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with h_loc_19799
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with h_arg_9986
    have h_loc_17704 : aeval (t ω) (witt_vector_polynomial p (a j ω) - witt_vector_polynomial p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (witt_coordinate p (a j ω - a i ω)) +
          aeval x (compare_local_sections p (X - 1 : k[X]) 1)) := by
      have h := h_loc_17384 p k (a i ω) (a j ω - a i ω) (by rwa [witt_sub_coeff_zero])
      rw [add_sub_cancel, witt_sub_coeff_zero, ← h_loc_19799] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : witt_auxiliary_polynomial_1 (cross_ratio fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * place_specialization_with_period_witness.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, witt_auxiliary_polynomial_1, witt_auxiliary_polynomial_1, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (h_loc_14909 ω l).symm
    have h_ne_zero_382 : aeval x (P.map (ev ω)) * aeval x (place_specialization_with_period_witness.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [witt_auxiliary_polynomial_1]
      exact Finset.prod_ne_zero_iff.2 fun l _ => indexed_coefficient_poly_ne_zero _ T i j l
    obtain ⟨h_ne_107, h_ne_zero_983⟩ := mul_ne_zero_iff.1 h_ne_zero_382
    have h_loc_12512 : ∀ c ∈ MinimalPole.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have h_loc_7348 : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((place_specialization_with_period_witness ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (place_specialization_with_period_witness.eval (β l)) = 1 := congrFun (scaled_root_bound l hl) ω
      change ((place_specialization_with_period_witness ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have h_loc_24350 : polynomial_of_list (MinimalPole.map (ev ω)) ∣ 1 - V'.map (ev ω) * (place_specialization_with_period_witness ^ (p + 1)).map (ev ω) := by
      rw [← map_list_polynomial, h_loc_16680, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ h_loc_24136
    have h_loc_18202 := hsplit k (K ω) R' x _ hR' (MinimalPole.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((place_specialization_with_period_witness ^ (p + 1)).map (ev ω)) h_loc_12512 h_loc_7348 h_loc_24350
    have h_loc_5295 : divided_difference MinimalPole (G * W * V') ω =
        divided_difference (MinimalPole.map (ev ω)) ((G * W * V').map (ev ω)) :=
      h_arg_4853.2 _ _ (ev ω) MinimalPole _
    have h_loc_20839 : (compare_local_sections p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = compare_local_sections p (X - 1) 1 := by
      rw [← coe_mapRingHom, (h_exists_185 p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * witt_coordinate p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (compare_local_sections p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, h_loc_20839, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have h_loc_14445 : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [h_arg_9986, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [h_loc_5295, Polynomial.map_mul, ← h_loc_18202, ← h_loc_14445]
    congr 1
    rw [h_loc_17704, Polynomial.map_mul, map_mul (aeval x), hWx, ← map_list_polynomial, h_loc_16680,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← h_loc_11871, hΛ,
      map_mul (aeval x)]
    simp only [map_mul, mul_pow]
    field_simp
    ring
  intro T i hT
  induction hT with
  | leaf i =>
    convert (F.level N).zero_mem using 1
    funext ω
    simp
  | @node T A' i j hA _ _ hch hap _ _ ih₁ ih₂ =>
    convert add_mem (add_mem ih₁ ih₂) (cross T A' i j hA hch hap) using 1
    funext ω
    simp only [Pi.add_apply, ← mul_add]
    rw [← Finset.sum_sdiff hA, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add, ← mul_add, ← map_add, sub_add_sub_cancel]

end w_arith.scalar_extension_condition_1.FramePoleData
