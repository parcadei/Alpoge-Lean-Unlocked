import Mathlib
import P.DifferentialGeneratingSystem_M24674
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E

open MvPolynomial residue_matrix_condition_6.G

namespace IntegralPolynomial_5

variable {n : ℕ}

theorem homogeneous_linear_system_form (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (finite_polynomial_system_estimate j c i).IsHomogeneous 1 := by
  unfold finite_polynomial_system_estimate
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem coordinate_substitution_homogeneous (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (triangular_coordinate_shear j c i).IsHomogeneous 1 := by
  unfold triangular_coordinate_shear
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem coefficient_complexity_variable_1 (i : Fin n) : coefficient_complexity (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, WeierstrassCoordinates_2.coefficient_complexity_monomial]; rfl

theorem constant_mul_variable_eq_monomial (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem coefficient_complexity_shear_le (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    coefficient_complexity (finite_polynomial_system_estimate j c i) ≤ b + 1 := by
  unfold finite_polynomial_system_estimate
  split_ifs
  · calc coefficient_complexity (X i + C (c i : ℤ) * X j)
        ≤ coefficient_complexity (X i : MvPolynomial (Fin n) ℤ) + coefficient_complexity (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          WeierstrassCoordinates_2.coefficient_complexity_add_le_2 _ _
      _ ≤ b + 1 := by
          rw [coefficient_complexity_variable_1, constant_mul_variable_eq_monomial, WeierstrassCoordinates_2.coefficient_complexity_monomial, Int.natAbs_natCast]
          have := hc i; omega
  · rw [coefficient_complexity_variable_1]; omega

theorem coefficient_complexity_substitution_le (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    coefficient_complexity (triangular_coordinate_shear j c i) ≤ b + 1 := by
  unfold triangular_coordinate_shear
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc coefficient_complexity (X i + C (-(c i : ℤ)) * X j)
        ≤ coefficient_complexity (X i : MvPolynomial (Fin n) ℤ) +
            coefficient_complexity (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := WeierstrassCoordinates_2.coefficient_complexity_add_le_2 _ _
      _ ≤ b + 1 := by
          rw [coefficient_complexity_variable_1, constant_mul_variable_eq_monomial, WeierstrassCoordinates_2.coefficient_complexity_monomial, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [coefficient_complexity_variable_1]; omega

theorem inverse_substitution_after_substitution (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (finite_polynomial_system_estimate j c) (bind₁ (triangular_coordinate_shear j c) H) = H := by
  have h : (fun i => bind₁ (finite_polynomial_system_estimate j c) (triangular_coordinate_shear j c i)) = X := by
    funext i
    unfold triangular_coordinate_shear
    split_ifs with hi
    · simp [finite_polynomial_system_estimate, hi]
    · simp [finite_polynomial_system_estimate, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem substitution_after_inverse_substitution (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (triangular_coordinate_shear j c) (bind₁ (finite_polynomial_system_estimate j c) H) = H := by
  have h : (fun i => bind₁ (triangular_coordinate_shear j c) (finite_polynomial_system_estimate j c i)) = X := by
    funext i
    unfold finite_polynomial_system_estimate
    split_ifs with hi
    · simp [triangular_coordinate_shear, hi]
    · simp [triangular_coordinate_shear, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem total_degree_bind_eq (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (finite_polynomial_system_estimate j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (effective_valuation_condition_holds _ _ H _).2 (fun i => (homogeneous_linear_system_form j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (triangular_coordinate_shear j c) (bind₁ (finite_polynomial_system_estimate j c) H)).totalDegree := by
          rw [substitution_after_inverse_substitution]
      _ ≤ _ := (effective_valuation_condition_holds _ _ _ _).2 (fun i => (coordinate_substitution_homogeneous j c i).totalDegree_le)

theorem total_degree_coordinate_substitution (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (triangular_coordinate_shear j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (effective_valuation_condition_holds _ _ H _).2 (fun i => (coordinate_substitution_homogeneous j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (finite_polynomial_system_estimate j c) (bind₁ (triangular_coordinate_shear j c) H)).totalDegree := by
          rw [inverse_substitution_after_substitution]
      _ ≤ _ := (effective_valuation_condition_holds _ _ _ _).2 (fun i => (homogeneous_linear_system_form j c i).totalDegree_le)

theorem homogeneous_component_bind (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem eval_single_eq_coeff_of_homogeneous (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra eva_108
        simp only [not_exists, not_and, not_not] at eva_108
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), eva_108 i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact exists_weighted_homogeneous_monic_relation
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem pure_coeff_eq_eval_homogeneous_component (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [eval_single_eq_coeff_of_homogeneous j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem eval_bind_eq_eval (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem homogeneous_component_substitution (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (finite_polynomial_system_estimate j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (finite_polynomial_system_estimate j c i)) (homogeneousComponent D F) := by
  rw [pure_coeff_eq_eval_homogeneous_component, homogeneous_component_bind _ (homogeneous_linear_system_form j c), eval_bind_eq_eval]

theorem shear_fixes_coordinate_vector (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (finite_polynomial_system_estimate j c i)) = Pi.single j' 1 := by
  funext i
  unfold finite_polynomial_system_estimate
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem vars_inverse_substitution (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (finite_polynomial_system_estimate j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold finite_polynomial_system_estimate at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem shear_preserves_polynomial_condition (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : polynomial_variable_condition j' H) : polynomial_variable_condition j' (bind₁ (finite_polynomial_system_estimate j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (finite_polynomial_system_estimate j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases vars_inverse_substitution j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [total_degree_bind_eq, homogeneous_component_substitution, shear_fixes_coordinate_vector j j' hj c, ← pure_coeff_eq_eval_homogeneous_component]
    exact hL.2

theorem pderiv_bind_shear (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (finite_polynomial_system_estimate j c) H) = bind₁ (finite_polynomial_system_estimate j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (finite_polynomial_system_estimate j c k) = bind₁ (finite_polynomial_system_estimate j c) (pderiv j' (X k)) := by
      unfold finite_polynomial_system_estimate
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end IntegralPolynomial_5

open IntegralPolynomial_5 in
theorem polynomial_conversion_property_2 : differential_system_valuation_condition := by
  intro n j c b hc H
  exact ⟨total_degree_bind_eq j c H, total_degree_coordinate_substitution j c H,
    (effective_valuation_condition_holds _ _ H (finite_polynomial_system_estimate j c)).1 (b + 1) (by omega) (coefficient_complexity_shear_le j c b hc),
    (effective_valuation_condition_holds _ _ H (triangular_coordinate_shear j c)).1 (b + 1) (by omega) (coefficient_complexity_substitution_le j c b hc),
    inverse_substitution_after_substitution j c H, substitution_after_inverse_substitution j c H,
    fun j' hj => ⟨shear_preserves_polynomial_condition j j' hj c H, pderiv_bind_shear j j' hj c H⟩⟩


namespace IntegralPolynomial_5

variable {n : ℕ}

noncomputable def siegel_geometry_of_local_estimates (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def stable_under_fiber_extension {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def coordinate_linear_polynomial {L : Type} [Field L] (j : Fin n) (analytic_at_of_local_condition : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C analytic_at_of_local_condition + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem eval_linear_initial_segment {L : Type} [Field L] (j : Fin n) (analytic_at_of_local_condition : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (coordinate_linear_polynomial j analytic_at_of_local_condition l1) = analytic_at_of_local_condition + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [coordinate_linear_polynomial, map_sum]

theorem linear_form_ne_zero {L : Type} [Field L] (j : Fin n) (analytic_at_of_local_condition : L) (l1 : Fin n → L)
    (hl : analytic_at_of_local_condition ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : coordinate_linear_polynomial j analytic_at_of_local_condition l1 ≠ 0 := by
  have key : ∃ x, eval x (coordinate_linear_polynomial j analytic_at_of_local_condition l1) ≠ 0 := by
    by_cases h0 : analytic_at_of_local_condition = 0
    · rcases hl with h_loc_23187 | ⟨i, hi, hli⟩
      · exact absurd h0 h_loc_23187
      · refine ⟨Pi.single i 1, ?_⟩
        rw [eval_linear_initial_segment, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [eval_linear_initial_segment]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem total_degree_linear_form_le {L : Type} [Field L] (j : Fin n) (analytic_at_of_local_condition : L) (l1 : Fin n → L) :
    (coordinate_linear_polynomial j analytic_at_of_local_condition l1).totalDegree ≤ 1 := by
  unfold coordinate_linear_polynomial
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem matrix_entry_bound_of_scaled_inverse {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem cast_eval_eq_eval_map {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_map_homogeneous_component {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ rank_preserving_evaluation_bound j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have wed_100 : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG wed_100
  simpa [rank_preserving_evaluation_bound] using this

theorem eval_smul_of_homogeneous_2 {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem homogeneous_component_total_degree_ne_zero (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, exists_weighted_homogeneous_monic_relation⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have h_diff_20 : d.degree = G.totalDegree := by
    unfold totalDegree; rw [exists_weighted_homogeneous_monic_relation]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos h_diff_20]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem total_degree_coordinate_le (j : Fin n) (i : Fin n) : (siegel_geometry_of_local_estimates j i).totalDegree ≤ 1 := by
  unfold siegel_geometry_of_local_estimates
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem eval_coordinate_extension {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) P)) = eval (stable_under_fiber_extension j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (siegel_geometry_of_local_estimates j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [siegel_geometry_of_local_estimates, stable_under_fiber_extension]
  split_ifs <;> simp

theorem exists_natural_shear (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (hne_106 : G ≠ 0) (hG : G.vars ⊆ rank_preserving_evaluation_bound j)
    (L : Type) [Field L] [CharZero L] (analytic_at_of_local_condition : L) (l1 : Fin n → L)
    (hl : analytic_at_of_local_condition ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      analytic_at_of_local_condition + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      polynomial_variable_condition j (bind₁ (finite_polynomial_system_estimate j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have h_ne_zero_267 : homogeneousComponent D G ≠ 0 := by rw [hD]; exact homogeneous_component_total_degree_ne_zero G hne_106
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have h_ne_zero_368 : map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have szp_100 : ∀ x : Fin n → L,
        eval (stable_under_fiber_extension j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← eval_coordinate_extension, hQ, map_zero]
    have h_loc_18301 : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have aev_102 : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [aev_102]
          exact eval_smul_of_homogeneous_2 _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, eval_map_homogeneous_component j G hG D _ (stable_under_fiber_extension j ((x       j)⁻¹ • x)), szp_100, mul_zero, mul_zero]
        intro i hi
        simp only [stable_under_fiber_extension]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have h_loc_23519 : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp h_loc_18301).resolve_left (X_ne_zero j)
    apply h_ne_zero_267
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [h_loc_23519, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) (homogeneousComponent D G)) * coordinate_linear_polynomial j analytic_at_of_local_condition l1 ≠ 0 :=
    mul_ne_zero h_ne_zero_368 (linear_form_ne_zero j analytic_at_of_local_condition l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) (homogeneousComponent D G)) *
      coordinate_linear_polynomial j analytic_at_of_local_condition l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (total_degree_linear_form_le j analytic_at_of_local_condition l1))
    refine (matrix_entry_bound_of_scaled_inverse _).trans ?_
    refine ((effective_valuation_condition_holds _ _ _ _).2 (total_degree_coordinate_le j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, h_loc_17124⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [h_loc_17124, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have log_height_le_of_size_bound := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) (homogeneousComponent D G)) *
        coordinate_linear_polynomial j analytic_at_of_local_condition l1) ≠ 0 := by
    by_contra eva_108
    simp only [not_exists, not_and, not_not] at eva_108
    rw [Finset.filter_true_of_mem eva_108, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at log_height_le_of_size_bound
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) (homogeneousComponent D G)) *
        coordinate_linear_polynomial j analytic_at_of_local_condition l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have h_ne_zero_207 : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at log_height_le_of_size_bound h_ne_zero_207 ⊢
      rw [div_self h_ne_zero_207] at log_height_le_of_size_bound
      exact log_height_le_of_size_bound
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (siegel_geometry_of_local_estimates j) (homogeneousComponent D G)) *
        coordinate_linear_polynomial j analytic_at_of_local_condition l1).totalDegree := by exact_mod_cast h1
    omega
  have bracket_cartan_lowering : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [h_loc_17124, Finset.mem_image] at this
    obtain ⟨a, ha, period_pairing_add_left_1⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, period_pairing_add_left_1⟩
  choose c0 hc0 hcf using bracket_cartan_lowering
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨h_mem_1557, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [eval_linear_initial_segment] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (finite_polynomial_system_estimate j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases vars_inverse_substitution j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [total_degree_bind_eq, ← hD, homogeneous_component_substitution]
      intro hz
      apply h_mem_1557
      rw [eval_coordinate_extension]
      have wed_100 : stable_under_fiber_extension j f = fun i => (((fun i => eval (Pi.single j 1)
          (finite_polynomial_system_estimate j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [stable_under_fiber_extension, finite_polynomial_system_estimate]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [wed_100, ← cast_eval_eq_eval_map, hz, map_zero]

end IntegralPolynomial_5

open IntegralPolynomial_5 in
theorem complex_basic_locus_finite_and_descends : differential_system_local_valuation_condition := by
  intro n j G hne_106 hG L _ _ analytic_at_of_local_condition l1 hl
  exact exists_natural_shear j G hne_106 hG L analytic_at_of_local_condition l1 hl

end residue_matrix_condition_6.E
