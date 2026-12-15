import Mathlib
import P.DifferentialGeneratingSystem_M24674
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E

namespace PolynomialChart

open MvPolynomial residue_matrix_condition_6.G

section Deriv

variable {n : ℕ}

theorem add_single_mem_support_of_pderiv_3 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem vars_pderiv_subset_1 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, local_valuation_transfer_of_variable_family⟩ := hi
  refine ⟨d + Finsupp.single j 1, add_single_mem_support_of_pderiv_3 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at local_valuation_transfer_of_variable_family ⊢
  rw [Finsupp.add_apply]
  omega

theorem sum_add_single (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem total_degree_pderiv_le_of_le_succ (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (add_single_mem_support_of_pderiv_3 hd)
  rw [sum_add_single] at h
  omega

theorem partial_derivative_total_degree {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : polynomial_variable_condition j g)
    (h1 : 1 ≤ g.totalDegree) :
    polynomial_variable_condition j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨wed_100, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have exists_weighted_homogeneous_monic_relation : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (total_degree_pderiv_le_of_le_succ j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(vars_pderiv_subset_1 j g).trans wed_100, ?_⟩, exists_weighted_homogeneous_monic_relation⟩
  rw [exists_weighted_homogeneous_monic_relation]
  exact hc'

theorem iterate_pderiv_total_degree {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : polynomial_variable_condition j g) :
    ∀ k, k ≤ g.totalDegree →
      polynomial_variable_condition j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := iterate_pderiv_total_degree hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := partial_derivative_total_degree h1 (by omega)
    exact ⟨h3, by omega⟩

theorem coefficient_complexity_iterate_le (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    coefficient_complexity ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * coefficient_complexity g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := coefficient_complexity_iterate_le j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := polynomial_derivative_property (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * coefficient_complexity ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * coefficient_complexity g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * coefficient_complexity g := by ring

end Deriv

theorem effective_bound_of_prime_power_window (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem scale_estimate_of_bounds (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem large_power_product_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := scale_estimate_of_bounds δ hδ
  have h2 := effective_bound_of_prime_power_window (δ ^ 20000) (by omega)
  have h_loc_11812 : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem power_product_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := scale_estimate_of_bounds δ hδ
  have h2 := effective_bound_of_prime_power_window (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem exponential_dominates_polynomial_factor (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := scale_estimate_of_bounds δ hδ
  have h2 := effective_bound_of_prime_power_window (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have abv_100 : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aeval_bind_coordinate_substitution {F : Type} [Field F] (h1b : differential_system_valuation_condition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (triangular_coordinate_shear j c i)) (bind₁ (finite_polynomial_system_estimate j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (triangular_coordinate_shear j c i)) (finite_polynomial_system_estimate j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (triangular_coordinate_shear j c) (finite_polynomial_system_estimate j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem homogeneous_linear_bind {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem homogeneous_linear_system_form (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (finite_polynomial_system_estimate j c i).IsHomogeneous 1 := by
  unfold finite_polynomial_system_estimate
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem coordinate_substitution_homogeneous (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (triangular_coordinate_shear j c i).IsHomogeneous 1 := by
  unfold triangular_coordinate_shear
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem coefficient_complexity_variable_1 (i : Fin 10) : coefficient_complexity (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, WeierstrassCoordinates_2.coefficient_complexity_monomial]
  rfl

theorem differential_coordinate_system_zero {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    DifferentialCoordinateSystem 0 δ ξ := by
  intro G hG wed_100 _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := wed_100 hi
      simp [digit_indices] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem con_101 (h_le_8729 : differential_system_local_valuation_condition) (h1b : differential_system_valuation_condition) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : coordinate_polynomial_relations x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → coefficient_complexity (m j) ≤ 2 ^ δ)
    (hl : ∀ i, coefficient_complexity (lam i) ≤ 2 ^ δ ∧ coefficient_complexity (mu i) ≤ 2 ^ δ) (hng : ¬ DifferentialCoordinateSystem (z + 1) δ ξ) :
    ∃ (coordinate_values : Fin 10 → F) (h_loc_24045 mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      coordinate_polynomial_relations x z (δ ^ 50000) coordinate_values h_loc_24045 mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, coefficient_complexity (h_loc_24045 i) ≤ 2 ^ (δ ^ 50000) ∧ coefficient_complexity (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, h_le_3312, hlm, hml⟩, hx, h_loc_16003, h_mem_816⟩ := hS
  unfold DifferentialCoordinateSystem at hng
  push_neg at hng
  obtain ⟨G, hne_106, h_loc_10308, ⟨h_loc_19712, h_le_7775⟩, hGξ⟩ := hng
  have hT : reindexed_weighted_element δ = δ ^ 20000 := by unfold reindexed_weighted_element; rfl
  rw [hT] at h_loc_19712 h_le_7775
  have h_loc_4371 := scale_estimate_of_bounds δ hδ
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ eventually_eq_of_equal_invariants : Fin 10, eventually_eq_of_equal_invariants.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have h_loc_1919 : G.vars ⊆ rank_preserving_evaluation_bound eventually_eq_of_equal_invariants := by
    intro i hi
    have h := h_loc_10308 hi
    simp only [digit_indices, rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := h_le_8729 10 eventually_eq_of_equal_invariants G hne_106 h_loc_1919 ℚ 1 0 (Or.inl one_ne_zero)
  have h_le_7033 : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 eventually_eq_of_equal_invariants c (δ ^ 20000 + 1) h_le_7033
  obtain ⟨coordinate_values, h_loc_11991⟩ : ∃ coordinate_values : Fin 10 → F, coordinate_values = fun i => aeval ξ (triangular_coordinate_shear eventually_eq_of_equal_invariants c i) := ⟨_, rfl⟩
  have com_102 : ∀ P, aeval coordinate_values (bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) P) = aeval ξ P := by
    intro P
    rw [h_loc_11991]
    exact aeval_bind_coordinate_substitution h1b eventually_eq_of_equal_invariants c _ h_le_7033 ξ P
  set H := bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) G with h_arg_11003
  have h_loc_10253 : H.totalDegree = G.totalDegree := (E G).1
  have h_le_6175 : coefficient_complexity H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul h_le_7775 (Nat.pow_le_pow_right (by omega) h_loc_19712))
  have h_ne_zero_173 : aeval coordinate_values H = 0 := by rw [com_102]; exact hGξ
  have h_loc_22298 : aeval coordinate_values ((⇑(pderiv eventually_eq_of_equal_invariants))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := iterate_pderiv_total_degree hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval coordinate_values ((⇑(pderiv eventually_eq_of_equal_invariants))^[k] H) ≠ 0 := ⟨_, h_loc_22298⟩
  have h_loc_4482 := Nat.find_spec hex
  have h_le_6645 : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex h_loc_22298
  have h_ne_zero_1188 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h_loc_4482
    exact h_loc_4482 h_ne_zero_173
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have ultrafilter_prime_weight : ¬ (aeval coordinate_values ((⇑(pderiv eventually_eq_of_equal_invariants))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at ultrafilter_prime_weight
  rw [hk, Function.iterate_succ_apply'] at h_loc_4482
  obtain ⟨h_loc_21788, hdk⟩ := iterate_pderiv_total_degree hlead k (by omega)
  have h_le_2575 : coefficient_complexity ((⇑(pderiv eventually_eq_of_equal_invariants))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((coefficient_complexity_iterate_le eventually_eq_of_equal_invariants H k).1.trans ?_).trans (large_power_product_bound δ hδ)
    refine Nat.mul_le_mul ?_ h_le_6175
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = eventually_eq_of_equal_invariants then (⇑(pderiv eventually_eq_of_equal_invariants))^[k] H else bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) (m j) :=
    ⟨_, rfl⟩
  have h_ne_zero_258 : m' eventually_eq_of_equal_invariants = (⇑(pderiv eventually_eq_of_equal_invariants))^[k] H := by rw [hm']; simp
  have h_le_2904 : ∀ j, j ≠ eventually_eq_of_equal_invariants → m' j = bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ eventually_eq_of_equal_invariants → eventually_eq_of_equal_invariants < j ∧ z + 1 ≤ j.val := by
    intro j hj eva_108
    have : j.val ≠ z := fun h => eva_108 (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have h_le_5794 : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have h_le_3913 : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases eva_108 : j = eventually_eq_of_equal_invariants
    · rw [eva_108, h_ne_zero_258]
      exact h_le_2575
    · rw [h_le_2904 j eva_108]
      obtain ⟨-, hdj, -⟩ := h_loc_16003 j (hlt j hj eva_108).2
      refine ((E (m j)).2.2.1.trans ?_).trans (power_product_bound δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj eva_108).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, coefficient_complexity (bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      coefficient_complexity (bind₁ mu (triangular_coordinate_shear eventually_eq_of_equal_invariants c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (exponential_dominates_polynomial_factor δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (triangular_coordinate_shear eventually_eq_of_equal_invariants c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : coefficient_complexity (triangular_coordinate_shear eventually_eq_of_equal_invariants c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, coefficient_complexity_variable_1, one_mul, pow_one] at h
      have hsub := (effective_valuation_condition_holds (Fin 10) (Fin 10) (triangular_coordinate_shear eventually_eq_of_equal_invariants c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (exponential_dominates_polynomial_factor δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨coordinate_values, fun i => bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) (lam i), fun i => bind₁ mu (triangular_coordinate_shear eventually_eq_of_equal_invariants c i), m', ?_,
    hmn, hln⟩
  unfold coordinate_polynomial_relations polynomial_pair_degree_condition_1 IndicatorDecomposition
  refine ⟨by omega, ⟨fun i => ⟨homogeneous_linear_bind _ _ (hlh i).1 (homogeneous_linear_system_form eventually_eq_of_equal_invariants c), (hln i).1.trans hsq⟩,
    fun i => ⟨homogeneous_linear_bind _ _ (coordinate_substitution_homogeneous eventually_eq_of_equal_invariants c i) (fun k => (h_le_3312 k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) (lam k)) (mu k')) = finite_polynomial_system_estimate eventually_eq_of_equal_invariants c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (triangular_coordinate_shear eventually_eq_of_equal_invariants c k)) (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [com_102]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases eva_108 : j = eventually_eq_of_equal_invariants
      · rw [eva_108, h_ne_zero_258]
        exact ⟨h_loc_21788, by omega⟩
      · rw [h_le_2904 j eva_108]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := h_loc_16003 j (hlt j hj eva_108).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj eva_108).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases eva_108 : j = eventually_eq_of_equal_invariants
      · rw [eva_108, h_ne_zero_258, hdk]
        omega
      · rw [h_le_2904 j eva_108, (E (m j)).1]
        exact (h_loc_16003 j (hlt j hj eva_108).2).2.1.trans h_le_5794
  · intro j hj
    by_cases eva_108 : j = eventually_eq_of_equal_invariants
    · rw [eva_108, h_ne_zero_258]
      exact ⟨ultrafilter_prime_weight, h_loc_4482⟩
    · rw [h_le_2904 j eva_108, ((E (m j)).2.2.2.2.2.2 j (hlt j hj eva_108).1).2, com_102, com_102]
      exact h_mem_816 j (hlt j hj eva_108).2

theorem ten_variable_degree_induction (h_le_8729 : differential_system_local_valuation_condition) (h1b : differential_system_valuation_condition) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        coordinate_polynomial_relations x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m j) ≤ 2 ^ δ) →
        (∀ i, coefficient_complexity (lam i) ≤ 2 ^ δ ∧ coefficient_complexity (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            coordinate_polynomial_relations x z δ ξ lam mu m ∧ DifferentialCoordinateSystem z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m j) ≤ 2 ^ δ) ∧
              ∀ i, coefficient_complexity (lam i) ≤ 2 ^ δ ∧ coefficient_complexity (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ h_le_6700 hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, h_le_6700, hδ, ξ, lam, mu, m, hS, differential_coordinate_system_zero δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ h_le_6700 hδ ξ lam mu m hS hm hl
    by_cases hg : DifferentialCoordinateSystem (z + 1) δ ξ
    · exact ⟨z + 1, δ, h_le_6700, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨coordinate_values, h_loc_24045, mu', m', hS', hm', hl'⟩ :=
        con_101 h_le_8729 h1b x z δ hz (hK.trans h_le_6700) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (h_le_6700.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        coordinate_values h_loc_24045 mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end PolynomialChart

open MvPolynomial residue_matrix_condition_6.G

theorem double_block_equiv_of_polynomial_conditions (h_le_8729 : differential_system_local_valuation_condition) (h1b : differential_system_valuation_condition) : double_block_equiv := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine PolynomialChart.ten_variable_degree_induction h_le_8729 h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold coordinate_polynomial_relations polynomial_pair_degree_condition_1 IndicatorDecomposition
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [PolynomialChart.coefficient_complexity_variable_1]; exact hsq
    · rw [PolynomialChart.coefficient_complexity_variable_1]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [PolynomialChart.coefficient_complexity_variable_1]
    exact ⟨hK1, hK1⟩

end residue_matrix_condition_6.E
