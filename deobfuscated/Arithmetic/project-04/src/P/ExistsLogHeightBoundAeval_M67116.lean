import P.WedgeDerivativePullbackSmul_M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def exi_115 (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem homogenization_eval_of_ne_zero (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    exi_115 n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [exi_115, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem homogenization_eval_at_infinity (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    exi_115 n A v = A.coeff n * v 0 ^ n := by
  rw [exi_115, Finset.sum_eq_single n]
  · simp
  · intro t ht height_comparison_of_auxiliary_hypotheses
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem height_eval_mul (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : exi_115 (n + m) (A * B) v = exi_115 n A v * exi_115 m B v := by
  by_cases h1 : v 1 = 0
  · rw [homogenization_eval_at_infinity _ _ _ h1, homogenization_eval_at_infinity _ _ _ h1, homogenization_eval_at_infinity _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [homogenization_eval_of_ne_zero _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, homogenization_eval_of_ne_zero _ _ hA _ h1,
      homogenization_eval_of_ne_zero _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem homogeneous_eval_add (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : exi_115 n (A + B) v = exi_115 n A v + exi_115 n B v := by
  simp [exi_115, add_mul, Finset.sum_add_distrib]

theorem homogeneous_eval_const_mul (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : exi_115 n (C a * A) v = a * exi_115 n A v := by
  simp [exi_115, Finset.mul_sum, mul_assoc]

theorem homogeneous_eval_var_pow (n : ℕ) (v : Fin 2 → K) : exi_115 n (X ^ n) v = v 0 ^ n := by
  rw [exi_115, Finset.sum_eq_single n]
  · simp
  · intro t _ height_comparison_of_auxiliary_hypotheses; simp [coeff_X_pow, height_comparison_of_auxiliary_hypotheses]
  · intro h; simp at h

theorem homogeneous_eval_one (n : ℕ) (v : Fin 2 → K) : exi_115 n (1 : K[X]) v = v 1 ^ n := by
  rw [exi_115, Finset.sum_eq_single 0]
  · simp
  · intro t _ exc_101; simp [coeff_one, exc_101]
  · intro h; simp at h

def binary_monomial (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem homogeneous_coordinates_ne_zero (n : ℕ) {v : Fin 2 → K} (wed_100 : v ≠ 0) : binary_monomial n v ≠ 0 := by
  intro h
  apply wed_100
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev arithmetic_index (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev MonicPlaneModel (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def exists_siegel_step_lift (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : MonicPlaneModel n) : arithmetic_index n → K
  | none => if (i.2 : ℕ) = exists_siegel_step_lift n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def EventuallyRingHom (n : ℕ) (c : arithmetic_index n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem coeff_section_polynomial (n : ℕ) (c : arithmetic_index n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (EventuallyRingHom n c k j).coeff t = c (some (k, j, t)) := by
  simp [EventuallyRingHom, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem nat_degree_entry_le (n : ℕ) (c : arithmetic_index n → K) (k j : Fin 2) : (EventuallyRingHom n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coefficient_linear_combination (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : arithmetic_index n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, EventuallyRingHom n c k j * P j).coeff e + (if (e : ℕ) = exists_siegel_step_lift n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, EventuallyRingHom, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem section_polynomial_relation (n : ℕ) (P : Fin 2 → K[X]) (exists_weighted_homogeneous_monic_relation : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : arithmetic_index n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, EventuallyRingHom n c k j * P j + C (c₀ * c none) * X ^ exists_siegel_step_lift n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [coefficient_linear_combination] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, EventuallyRingHom n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (nat_degree_entry_le n c k j) (exists_weighted_homogeneous_monic_relation j))
    have h1 : (∑ j, EventuallyRingHom n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ exists_siegel_step_lift n k := by unfold exists_siegel_step_lift; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem row_relation_of_degree_bound (n : ℕ) (P : Fin 2 → K[X]) (exists_weighted_homogeneous_monic_relation : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : arithmetic_index n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, EventuallyRingHom n c k j = 0 := by
    intro k
    have e := section_polynomial_relation n P exists_weighted_homogeneous_monic_relation c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (EventuallyRingHom n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (nat_degree_entry_le n c k j)
    rcases htop with h | h
    · have h_loc_13041 : (P 0).natDegree = n + 1 := le_antisymm (exists_weighted_homogeneous_monic_relation 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : EventuallyRingHom n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_loc_13041]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(EventuallyRingHom n c k 0), by linear_combination e⟩
      have h_loc_23187 : EventuallyRingHom n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨h_loc_23187, h1⟩
    · have h_loc_13041 : (P 1).natDegree = n + 1 := le_antisymm (exists_weighted_homogeneous_monic_relation 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have h_loc_23187 : EventuallyRingHom n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_loc_13041]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(EventuallyRingHom n c k 1), by linear_combination e⟩
      have h1 : EventuallyRingHom n c k 1 = 0 := by
        rw [h_loc_23187, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨h_loc_23187, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [coeff_section_polynomial] using this

theorem exists_normal_finite_index_congruence_subgroup {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem base_change_bound_mono (n : ℕ) {v : Fin 2 → K} (wed_100 : v ≠ 0) :
    logHeight (binary_monomial n v) ≤ n * logHeight v := by
  have h_loc_11017 := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => wed_100)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_loc_11017
  rw [← h_loc_11017]
  have : binary_monomial n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, binary_monomial]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem log_height_le_of_reindex {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem eventually_plane_integral_estimate (h4 : RationalBoxApproximation.exists_small_kernel_vector_3) (h0 : RationalBoxApproximation.integer_exponent_data) (n : ℕ) (f : HomogeneousBinaryMap K (n + 1)) (v : Fin 2 → K)
    (wed_100 : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * binary_pair_height (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.arithmeticAction_1 v) := by
  obtain ⟨hP, hQ, hcop, htop, h_loc_16179, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set is_adic_complete_span_singleton := indexed_coefficients (n + 1) ![f.F, f.G] with h_mem_256
  set J := binary_pair_height (n + 1) ![f.F, f.G] with blo_104
  have h_loc_16021 : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![RationalBoxApproximation.vanishing_of_homogeneous_saturation f.F, RationalBoxApproximation.vanishing_of_homogeneous_saturation f.G] with h_loc_18133
  have exists_weighted_homogeneous_monic_relation : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = is_adic_complete_span_singleton (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (h_loc_16179 k).1.symm, fun k => (h_loc_16179 k).2.symm⟩
  have h_loc_6106 : ∀ j, exi_115 (n + 1) (PP j) v = f.arithmeticAction_1 v j := by
    intro j
    rw [hact, exi_115, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, is_adic_complete_span_singleton p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := is_adic_complete_span_singleton p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine log_height_le_of_reindex is_adic_complete_span_singleton _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((exists_weighted_homogeneous_monic_relation j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (MonicPlaneModel n) < Fintype.card (arithmetic_index n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := exists_normal_finite_index_congruence_subgroup (row n PP c₀) hcard
  obtain ⟨c', h_ne_zero_1184, hc', h_arg_5414⟩ := h4 K (MonicPlaneModel n) (arithmetic_index n) (row n PP c₀) J c h_loc_16021 hrows hc0 hc
  have hR : c' none ≠ 0 := row_relation_of_degree_bound n PP exists_weighted_homogeneous_monic_relation hcop htop c₀ c' h_ne_zero_1184 hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have local_valuation_transfer_of_variable_family : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * binary_monomial n v t) * f.arithmeticAction_1 v j := by
    intro k
    have hk := section_polynomial_relation n PP exists_weighted_homogeneous_monic_relation c₀ c' hc' k
    have hk' : ∑ j, EventuallyRingHom n c' k j * PP j = C r * X ^ exists_siegel_step_lift n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => exi_115 (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, homogeneous_eval_add, homogeneous_eval_const_mul] at h1
    rw [height_eval_mul n (n + 1) _ _ (nat_degree_entry_le n c' k 0) (exists_weighted_homogeneous_monic_relation 0), height_eval_mul n (n + 1) _ _ (nat_degree_entry_le n c' k 1) (exists_weighted_homogeneous_monic_relation 1),
      h_loc_6106, h_loc_6106] at h1
    have hX : exi_115 (n + (n + 1)) (X ^ exists_siegel_step_lift n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [exists_siegel_step_lift, homogeneous_eval_var_pow], by simp [exists_siegel_step_lift, homogeneous_eval_one]⟩
    have hA : ∀ j, exi_115 n (EventuallyRingHom n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * binary_monomial n v t := by
      intro j; rw [exi_115, Finset.sum_range]; simp only [coeff_section_polynomial, binary_monomial]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → arithmetic_index n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => binary_monomial n v q.1 * f.arithmeticAction_1 v q.2
  have h_loc_24996 : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, local_valuation_transfer_of_variable_family k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have coefficient_linear_map_3 := logHeight_linearMap_apply_le A z
  rw [h_loc_24996, logHeight_pow, NumberField.totalWeight_eq_finrank] at coefficient_linear_map_3
  have h_loc_8034 : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (binary_monomial n v) + logHeight (f.arithmeticAction_1 v) :=
    logHeight_fun_mul_eq (homogeneous_coordinates_ne_zero n wed_100) (hnz v wed_100)
  have hm := base_change_bound_mono n wed_100
  have h_loc_20395 : (Fintype.card (arithmetic_index n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_mem_1581 : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [h_loc_20395] at h_arg_5414
  rw [h_mem_1581, hz] at coefficient_linear_map_3
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem compare_local_measure_profiles (h0 : RationalBoxApproximation.integer_exponent_data) (n : ℕ) (f : HomogeneousBinaryMap K (n + 1)) (v : Fin 2 → K) (wed_100 : v ≠ 0) :
    logHeight (f.arithmeticAction_1 v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + binary_pair_height (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.arithmeticAction_1 v = fun j => ∑ k, indexed_coefficients (n + 1) ![f.F, f.G] (j, k) * binary_monomial (n + 1) v k :=
    funext fun j => hact v j
  have coefficient_linear_map_3 := logHeight_linearMap_apply_le (indexed_coefficients (n + 1) ![f.F, f.G]) (binary_monomial (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at coefficient_linear_map_3
  have hm := base_change_bound_mono (n + 1) wed_100
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at coefficient_linear_map_3
  push_cast at hm
  unfold binary_pair_height
  linarith

theorem lie_word_functionals_of_exponents (h4 : RationalBoxApproximation.exists_small_kernel_vector_3) (h0 : RationalBoxApproximation.integer_exponent_data) : RationalBoxApproximation.lie_word_functionals := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v wed_100
  have hL := eventually_plane_integral_estimate h4 h0 n f v wed_100
  have hU := compare_local_measure_profiles h0 n f v wed_100
  have h_loc_16021 : 0 ≤ binary_pair_height (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_le_of_size_bound : RationalBoxApproximation.hom_100 f = finrank ℚ K + binary_pair_height (n + 1) ![f.F, f.G] := rfl
  have level_ne_one : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have exc_100 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by positivity
  rw [log_height_le_of_size_bound, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg has_matrix_derivative_at_ratio form_nonneg_of_mem, mul_nonneg h_loc_16021 form_nonneg_of_mem, mul_nonneg has_matrix_derivative_at_ratio (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem),
      mul_nonneg h_loc_16021 (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem), mul_le_mul_of_nonneg_left level_ne_one has_matrix_derivative_at_ratio]
  · nlinarith [mul_nonneg has_matrix_derivative_at_ratio form_nonneg_of_mem, mul_nonneg h_loc_16021 form_nonneg_of_mem, mul_nonneg has_matrix_derivative_at_ratio (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem),
      mul_nonneg h_loc_16021 (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem), mul_le_mul_of_nonneg_left exc_100 has_matrix_derivative_at_ratio]

end Main
end NumberFieldPolynomials_1.M
