module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

private def exponent_lattice_slice (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    complex_family_size (integer_vector_transform y) ≤ complex_family_size e ∧ complex_family_size (integer_vector_transform (z - y)) ≤ complex_family_size e}

private theorem vector_size_nonneg_1 (x : Fin 4 → ℤ) : 0 ≤ complex_family_size x := by
  unfold complex_family_size dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem coordinate_size_bounds (x : Fin 4 → ℤ) (i : Fin 4) : -complex_family_size x ≤ x i ∧ x i ≤ complex_family_size x := by
  have h : x i * x i ≤ complex_family_size x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem vector_size_parallelogram_sub_add (x y : Fin 4 → ℤ) :
    complex_family_size (x - y) + complex_family_size (x + y) = 2 * complex_family_size x + 2 * complex_family_size y := by
  simp only [complex_family_size, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem integer_box_difference_bound {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ integer_box 4 n)
    (hy : y ∈ integer_box 4 n) : complex_family_size (x - y) ≤ 4 * n ∧ complex_family_size (x + y) ≤ 4 * n := by
  have h := vector_size_parallelogram_sub_add x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := vector_size_nonneg_1 (x - y)
  have h2 := vector_size_nonneg_1 (x + y)
  constructor <;> linarith

private theorem finite_integer_quadruple_set (e z : Fin 4 → ℤ) : (exponent_lattice_slice e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-complex_family_size z) (complex_family_size z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : complex_family_size (fun i => 2 * y i - z i) = complex_family_size z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [complex_family_size, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := coordinate_size_bounds (fun i => 2 * y i - z i) i
  have h2 := coordinate_size_bounds z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem bound_constant_nonneg {C : ℝ → ℝ} (hP : real_bound_condition_1 C) (hL : finite_index_condition_10) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have wed_100 : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : complex_family_size (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [complex_family_size, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (integer_vector_transform (Pi.single 0 1)) 0 le_rfl (hc wed_100).2 (by rw [← hv1]; exact hle)
    (by simp [complex_family_size])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem ncard_le_of_nonempty {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem primitive_vector_count_bound {C : ℝ → ℝ} (hP : real_bound_condition_1 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : integer_vector_weight_1 e = 1) (uniform_points_of_dehomogenization : complex_family_size e ≤ 4 * n) (hz : complex_family_size z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ exponent_lattice_slice e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (exponent_lattice_slice e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (finite_integer_quadruple_set e z)
  have h2 : ((exponent_lattice_slice e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact uniform_points_of_dehomogenization) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem quartic_relation_sum_cycle (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : quartic_relation_sum d n (fun p q r s => R p r s q) a = quartic_relation_sum d n R a := by
  unfold quartic_relation_sum
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem first_quartic_configuration_bound (hO : equal_norm_sum_pair_orthogonality) (hL : finite_index_condition_10) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ integer_box 4 n) (h₂ : x₂ ∈ integer_box 4 n) (h₃ : x₃ ∈ integer_box 4 n)
    (h₄ : x₄ ∈ integer_box 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ exponent_lattice_slice (integer_vector_transform (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, wed_100, hw, hvu, hwu⟩ := hl
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at ist_100 matrix_criterion_of_valuation_reduction
  rw [exponent_lattice_slice, Set.mem_ofPred_eq, hz]
  exact ⟨wed_100, hw, (d2.1 ist_100).resolve_right hu, (d3.1 matrix_criterion_of_valuation_reduction).resolve_right hu, def_101, hvu, hwu⟩

private theorem second_quartic_configuration_bound (hO : equal_norm_sum_pair_orthogonality) (hL : finite_index_condition_10) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ integer_box 4 n) (h₂ : x₂ ∈ integer_box 4 n) (h₃ : x₃ ∈ integer_box 4 n)
    (h₄ : x₄ ∈ integer_box 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ exponent_lattice_slice (integer_vector_transform (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl ist_100 matrix_criterion_of_valuation_reduction
  obtain ⟨hu, wed_100, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at ist_100 matrix_criterion_of_valuation_reduction
  rw [exponent_lattice_slice, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨wed_100, neg_ne_zero.2 hw, (d2.1 ist_100).resolve_right hu, (d3.1 matrix_criterion_of_valuation_reduction).resolve_right hu, def_101, hvu, hwu⟩

theorem quartic_bound_of_tower (hS : number_field_tower_condition) (hO : equal_norm_sum_pair_orthogonality) (hL : finite_index_condition_10) : finite_tuple_condition := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (bound_constant_nonneg hP hL hε) (by positivity)) (by positivity)
  rw [← quartic_relation_sum_cycle]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine ncard_le_of_nonempty hK fun ⟨_, _, _, _, hlo_200⟩ => ?_
    refine primitive_vector_count_bound hP hε hn (fun derivation_residue_set => p + derivation_residue_set.1) ?_ (integer_vector_transform (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 hlo_200.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (integer_box_difference_bound hp hq).1) (integer_box_difference_bound hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨evr_100, blm_100⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = evr_100 := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact first_quartic_configuration_bound hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine ncard_le_of_nonempty hK fun ⟨_, _, _, h0, hlo_200⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact hlo_200.1
    refine primitive_vector_count_bound hP hε hn (fun exists_coordinate_slice_degree_lt_three => exists_coordinate_slice_degree_lt_three.1 + r) ?_ (integer_vector_transform (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (integer_box_difference_bound hs hr).1)
      (by rw [add_comm]; exact (integer_box_difference_bound hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨evr_100, blm_100⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = evr_100 := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact second_quartic_configuration_bound hO hL h₁ hr hs h₄ h hl

end w_arith.PolynomialMeasure_10.admissible_support_index
