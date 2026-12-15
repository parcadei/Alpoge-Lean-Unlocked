module
public import P.PolynomialDegreeCondition_M07693

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem total_degree_map_le_1 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem degree_of_map_lt {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem total_degree_le_mul_var_sub {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem aeval_map_int_cast_1 {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem total_degree_pow_le_mul {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem polynomial_degree_estimates (k e m s N : ℕ) (h_loc_21313 : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst h_loc_21313
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem polynomial_growth_of_degree_and_coeff_bounds : multivariate_degree_condition_14 := by
  intro h_loc_3778 h_arg_1264 h_loc_22050 ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, h_mem_1469, h_le_6955, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, scale_bound_1, polynomial_degree_scale]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have h_le_7129 : D.totalDegree ≤ s := hD ▸ (total_degree_map_le_1 _ _).trans h_le_6955
  obtain ⟨α, hα⟩ := P.map_dvd_left
  obtain ⟨β, hβ⟩ := P.map_dvd_right
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have h_loc_21159 : D = a * α' := by rw [← hD, hα, map_mul]
  have h_loc_20842 : D = δ * β' := by rw [← hD, hβ, map_mul]
  have h_le_2157 : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', h_loc_21159⟩ hD0).trans h_le_7129
  have h_le_63 : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', h_loc_20842⟩ hD0).trans h_le_7129
  have h_le_2565 : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [h_loc_21159, mul_comm]⟩ hD0).trans h_le_7129
  have h_le_6832 : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [h_loc_20842, mul_comm]⟩ hD0).trans h_le_7129
  set X' := V.dependent.erase P.tower_1 with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.exists_cleared_numerator x) with hnum
  have h_mem_1041 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.tower_1 := fun x hx v wed_100 =>
    P.substitution_identity_1 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ wed_100)
  have h_loc_16119 : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.polynomial_identity_7 ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have h_le_4695 : ∀ v ∈ δ.vars, v ∉ X' := fun v wed_100 h_le_8802 =>
    P.coefficient_identity v (vars_map _ _ wed_100) (Finset.mem_of_mem_erase h_le_8802)
  have h_mem_2085 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v wed_100 h_le_8802
    rcases h_mem_1041 x hx v wed_100 with h | h
    · exact h (Finset.mem_of_mem_erase h_le_8802)
    · exact Finset.ne_of_mem_erase h_le_8802 h
  have h_le_7509 : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun wed_100 => by
      rcases h_mem_1041 x hx x wed_100 with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          total_degree_le_mul_var_sub x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [h_loc_16119 x hx]
      _ ≤ s := (total_degree_map_le_1 _ _).trans (h_mem_1469 _).1
  obtain ⟨q₁, e, h_arg_4780, h_loc_5140, h_arg_10004, h_loc_14645⟩ :=
    h_loc_3778 ι K X' δ num s h_le_4695 h_mem_2085 h_le_63 h_le_7509 (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have h_loc_11510 : map (Int.castRingHom K) (V.eqn ⟨P.tower_1, P.mem_of_tower_constants⟩) =
      a * X P.tower_1 ^ P.degree + R₀ := by
    rw [P.polynomial_identity_2]
    simp [ha, hR₀]
  have h_le_8386 : (a * X P.tower_1 ^ P.degree + R₀).totalDegree ≤ s :=
    h_loc_11510 ▸ (total_degree_map_le_1 _ _).trans (h_mem_1469 _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.tower_1 := fun v wed_100 hvt =>
    P.polynomial_identity v (vars_map _ _ wed_100) (hvt ▸ P.mem_of_tower_constants)
  obtain ⟨Q, r, h_loc_16921, h_le_4856, h_le_3407, -, -, h_arg_13546⟩ :=
    h_arg_1264 ι K P.tower_1 a R₀ P.degree s (degree_of_map_lt _ P.degree_pos P.coefficient_identity_2)
      hav h_le_2157 h_le_8386 q₁
  have hr0 : r = 0 := by
    refine h_loc_22050 ι V P K r ?_ h_le_4856 (by rw [hD]; exact hD0) ?_
    · intro v wed_100
      rcases h_arg_13546 v wed_100 with wed_100 | wed_100
      · by_cases h_loc_15804 : v ∈ V.dependent
        · by_cases hvt : v = P.tower_1
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, h_loc_15804⟩) (h_arg_4780 v wed_100)
        · exact Or.inl h_loc_15804
      · rw [← h_loc_11510] at wed_100
        exact P.evaluation_identity v (vars_map _ _ wed_100)
    · intro S _ _ x hx
      have h_ne_zero_1114 : aeval x (a * X P.tower_1 ^ P.degree + R₀) = 0 := by
        rw [← h_loc_11510, aeval_map_int_cast_1]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← h_loc_16119 z hz, aeval_map_int_cast_1, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases hne_103 : aeval x V.Δ = 0
        · rw [map_mul, ← hD, aeval_map_int_cast_1, hne_103, zero_mul]
        · rw [map_mul, hf S x hx hne_103, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← h_loc_14645]
        ring
      have h_loc_9753 : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.tower_1 ^ P.degree + R₀) := by
        rw [h_loc_16921]
        ring
      rw [hr, map_sub, map_mul, map_mul, h_loc_9753, h_ne_zero_1114, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set eval_product_coeff_relation := q₁.totalDegree + 1 with hee
  have h_le_4818 : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right h_le_7129 _)
  have h_le_1011 : eval_product_coeff_relation ≤ m * (s + 1) + 1 := Nat.add_le_add_right h_loc_5140 1
  have hbound : eval_product_coeff_relation + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) h_le_4818
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (eval_product_coeff_relation + m + 1) with hk
  have h_loc_21313 : k + (eval_product_coeff_relation + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.tower_1 then D ^ k * α' ^ eval_product_coeff_relation * β' ^ m * Q
    else D ^ k * α' ^ eval_product_coeff_relation * β' ^ m * a ^ eval_product_coeff_relation * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have h_loc_18474 := total_degree_pow_le_mul k h_le_7129
    have h_loc_19945 := total_degree_pow_le_mul eval_product_coeff_relation h_le_2565
    have h_mem_307 := total_degree_pow_le_mul m h_le_6832
    have hae := total_degree_pow_le_mul eval_product_coeff_relation h_le_2157
    have h3 : (D ^ k * α' ^ eval_product_coeff_relation * β' ^ m).totalDegree ≤ k * s + eval_product_coeff_relation * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add h_loc_18474 h_loc_19945)) h_mem_307)
    have hA := polynomial_degree_estimates k eval_product_coeff_relation m s N h_loc_21313
    have h_loc_9582 : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [h_loc_9582]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ eval_product_coeff_relation * (s + 1) := h_le_3407
      calc (D ^ k * α' ^ eval_product_coeff_relation * β' ^ m * Q).totalDegree ≤ k * s + eval_product_coeff_relation * s + m * s + eval_product_coeff_relation * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ eval_product_coeff_relation * β' ^ m * a ^ eval_product_coeff_relation * e i).totalDegree
            ≤ k * s + eval_product_coeff_relation * s + m * s + eval_product_coeff_relation * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (h_arg_10004 _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have h_loc_6618 : F P.tower_1 = D ^ k * α' ^ eval_product_coeff_relation * β' ^ m * Q * (a * X P.tower_1 ^ P.degree + R₀) := by
      simp only [F, P.mem_of_tower_constants, ↓reduceDIte, c, ↓reduceIte, h_loc_11510]
    have h_ne_zero_818 : ∀ z ∈ X', F z = D ^ k * α' ^ eval_product_coeff_relation * β' ^ m * a ^ eval_product_coeff_relation * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, h_loc_16119 z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.mem_of_tower_constants, h_loc_6618, Finset.sum_congr rfl h_ne_zero_818,
      ← Finset.mul_sum, ← h_loc_14645]
    have h_loc_18705 : D ^ eval_product_coeff_relation = a ^ eval_product_coeff_relation * α' ^ eval_product_coeff_relation := by rw [h_loc_21159, mul_pow]
    have h_loc_21879 : D ^ m = δ ^ m * β' ^ m := by rw [h_loc_20842, mul_pow]
    have h_loc_18836 : a ^ eval_product_coeff_relation * q₁ = Q * (a * X P.tower_1 ^ P.degree + R₀) := by
      rw [hee, h_loc_16921, hr0, add_zero]
    rw [← h_loc_21313, pow_add, pow_add, pow_add, pow_one, h_loc_18705, h_loc_21879]
    linear_combination (D ^ k * α' ^ eval_product_coeff_relation * β' ^ m) * h_loc_18836

end w_arith.AbelianHeights_1
