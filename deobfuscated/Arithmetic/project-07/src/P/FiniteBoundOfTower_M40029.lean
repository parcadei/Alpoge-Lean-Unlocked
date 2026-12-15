module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

private lemma vector_size_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ complex_family_size x := by
  unfold complex_family_size dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma vector_size_parallelogram {d : ℕ} (p q : Fin d → ℤ) :
    complex_family_size (p + q) + complex_family_size (p - q) = 2 * complex_family_size p + 2 * complex_family_size q := by
  simp only [complex_family_size, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma complex_family_size_add_sub {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ integer_box 4 n)
    (hq : q ∈ integer_box 4 n) :
    complex_family_size (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ complex_family_size (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := vector_size_parallelogram p q
  have h1 := vector_size_nonneg (p + q)
  have h2 := vector_size_nonneg (p - q)
  push_cast
  constructor <;> linarith

private lemma finite_orthogonal_decompositions (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-complex_family_size z) (complex_family_size z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := vector_size_nonneg (z - y)
  have hle : complex_family_size y ≤ complex_family_size z := by
    simp only [complex_family_size, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ complex_family_size y := by
    unfold complex_family_size dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma injective_family_card_bound {α : Type*} {C : ℝ → ℝ} (hP : real_bound_condition_1 C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : integer_vector_weight_1 e = 1) (heB : complex_family_size e ≤ B) (h_loc_14058 : complex_family_size z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (is_unit_of_matrix_base_change : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      complex_family_size (integer_vector_transform (f u)) ≤ complex_family_size e ∧ complex_family_size (integer_vector_transform (z - f u)) ≤ complex_family_size e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f is_unit_of_matrix_base_change hf ?_)) (hP ε hε B e z hB he heB h_loc_14058)
  exact finite_orthogonal_decompositions z _ fun y hy => hy.2.2.2.2.1

private lemma scaled_power_nonneg {C : ℝ → ℝ} (hP : real_bound_condition_1 C) (hL : finite_index_condition_10) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ integer_box 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : complex_family_size p = n := (Finset.mem_filter.mp hp).2
  have eva_108 : p ≠ 0 := by
    rintro rfl
    simp [complex_family_size] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 eva_108
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (integer_vector_transform p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [complex_family_size]

private lemma ncard_zero_of_impossible {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma transform_preserves_orthogonality (hL : finite_index_condition_10) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    integer_vector_transform x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma sub_sum_eq_difference {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma sub_eq_sub_of_add_eq {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma sub_sum_eq_neg_difference (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem finite_bound_of_tower (hS : number_field_tower_condition) (hO : equal_norm_sum_pair_orthogonality) (hL : finite_index_condition_10) (hQ : quadruple_weight_union_bound_and_swap) : quartic_relation_sum_bound_fin_four := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ integral_vector_relation (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [ncard_zero_of_impossible fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact scaled_power_nonneg hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (complex_family_size_add_sub hp hq).2
    refine injective_family_card_bound hP hε hB he.2 heB (complex_family_size_add_sub hp hq).1 (fun derivation_residue_set => p + derivation_residue_set.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, level_ne_one, exc_100⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [sub_sum_eq_difference hsum]
      refine ⟨hy, hw, transform_preserves_orthogonality hL hpq (by rw [dotProduct_comm]; exact o.1),
        transform_preserves_orthogonality hL hpq o.2.2, o.2.1, level_ne_one, exc_100⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [ncard_zero_of_impossible fun u hu => hu.2.2.2.1 (by rw [sub_eq_sub_of_add_eq hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact scaled_power_nonneg hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (complex_family_size_add_sub hs hr).2
    refine injective_family_card_bound hP hε hB he.2 heB (complex_family_size_add_sub hr hs).1 (fun exists_coordinate_slice_degree_lt_three => exists_coordinate_slice_degree_lt_three.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, level_ne_one, exc_100⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := sub_eq_sub_of_add_eq hsum
      rw [hd] at o level_ne_one exc_100
      rw [sub_sum_eq_neg_difference, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, transform_preserves_orthogonality hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [transform_preserves_orthogonality hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], level_ne_one, exc_100⟩

end w_arith.PolynomialMeasure_10.admissible_support_index
