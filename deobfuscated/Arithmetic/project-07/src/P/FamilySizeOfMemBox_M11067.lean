module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

namespace weighted_quadruple_bound

def exponent_lattice_slice (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    complex_family_size (integer_vector_transform y) ≤ complex_family_size e ∧ complex_family_size (integer_vector_transform (z - y)) ≤ complex_family_size e}

theorem int_le_self_mul (a : ℤ) : a ≤ a * a := by
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem coordinate_bounds_of_orthogonality (y z : Fin 4 → ℤ) (h : y ⬝ᵥ (z - y) = 0) (i : Fin 4) :
    -complex_family_size z ≤ y i ∧ y i ≤ complex_family_size z := by
  simp only [complex_family_size, dotProduct, Fin.sum_univ_four, Pi.sub_apply] at h ⊢
  have h₀ := int_le_self_mul (y i)
  have h₁ := int_le_self_mul (-y i)
  have hi : y i * y i ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
      mul_self_nonneg (y 3)]
  constructor <;> nlinarith [mul_self_nonneg (z 0 - y 0), mul_self_nonneg (z 1 - y 1),
    mul_self_nonneg (z 2 - y 2), mul_self_nonneg (z 3 - y 3)]

theorem finite_integer_quadruple_set (e z : Fin 4 → ℤ) : (exponent_lattice_slice e z).Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-complex_family_size z) (complex_family_size z)).finite_toSet.subset ?_
  intro y hy
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact coordinate_bounds_of_orthogonality y z hy.2.2.2.2.1

theorem prime_window_count_bound {α : Type*} {C : ℝ → ℝ} (hP : real_bound_condition_1 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {e z : Fin 4 → ℤ} (he : integer_vector_weight_1 e = 1) (hle : complex_family_size e ≤ 4 * n) (hz : complex_family_size z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A) (hA : ∀ x ∈ A, f x ∈ exponent_lattice_slice e z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h₁ : A.ncard ≤ (exponent_lattice_slice e z).ncard := Set.ncard_le_ncard_of_injOn f hA hf (finite_integer_quadruple_set e z)
  have h₂ : ((exponent_lattice_slice e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact hle) (by push_cast; exact hz)
  have h₃ : ((4 * n : ℕ) : ℝ) ^ ε = 4 ^ ε * (n : ℝ) ^ ε := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc (A.ncard : ℝ) ≤ (exponent_lattice_slice e z).ncard := by exact_mod_cast h₁
    _ ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := h₂
    _ = C ε * 4 ^ ε * (n : ℝ) ^ ε := by rw [h₃]; ring

theorem family_size_of_mem_box {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ integer_box 4 n) : complex_family_size x = n :=
  (Finset.mem_filter.1 hx).2

theorem complex_family_size_add_sub {n : ℕ} {p q : Fin 4 → ℤ} (hp : complex_family_size p = n) (hq : complex_family_size q = n) :
    complex_family_size (p + q) ≤ 4 * n ∧ complex_family_size (p - q) ≤ 4 * n := by
  simp only [complex_family_size, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply] at hp hq ⊢
  constructor <;> nlinarith [mul_self_nonneg (p 0 - q 0), mul_self_nonneg (p 1 - q 1),
    mul_self_nonneg (p 2 - q 2), mul_self_nonneg (p 3 - q 3), mul_self_nonneg (p 0 + q 0),
    mul_self_nonneg (p 1 + q 1), mul_self_nonneg (p 2 + q 2), mul_self_nonneg (p 3 + q 3)]

theorem primitive_transform_size_le (hL : finite_index_condition_10) {x : Fin 4 → ℤ} (hx : x ≠ 0) :
    integer_vector_weight_1 (integer_vector_transform x) = 1 ∧ complex_family_size (integer_vector_transform x) ≤ complex_family_size x :=
  ⟨((hL 4 x x).2.2.1 hx).2, (hL 4 x x).2.2.2.2.2.2⟩

theorem height_bound_nonneg (hL : finite_index_condition_10) {C : ℝ → ℝ} (hP : real_bound_condition_1 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have hx : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨he, hle⟩ := primitive_transform_size_le hL hx
  have hx1 : complex_family_size (![1, 0, 0, 0] : Fin 4 → ℤ) = 1 := by simp [complex_family_size, dotProduct, Fin.sum_univ_four]
  have h := prime_window_count_bound hP hε hn (z := 0) he (by omega) (by simp [complex_family_size]) (∅ : Set (Fin 4 → ℤ)) id
    (Set.injOn_empty _) (by simp)
  simpa using h

theorem injective_vector_count_bound {α : Type*} (hL : finite_index_condition_10) {C : ℝ → ℝ} (hP : real_bound_condition_1 C) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {x z : Fin 4 → ℤ} (hx : complex_family_size x ≤ 4 * n) (hz : complex_family_size z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hA : ∀ a ∈ A, x ≠ 0 ∧ f a ∈ exponent_lattice_slice (integer_vector_transform x) z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  by_cases hx0 : x = 0
  · have h_ne_zero_861 : A = ∅ := Set.eq_empty_of_forall_notMem fun a ha => (hA a ha).1 hx0
    rw [h_ne_zero_861, Set.ncard_empty, Nat.cast_zero]
    exact height_bound_nonneg hL hP hε hn
  · obtain ⟨he, hle⟩ := primitive_transform_size_le hL hx0
    exact prime_window_count_bound hP hε hn he (hle.trans hx) hz A f hf fun a ha => (hA a ha).2

theorem vector_transform_size_comparison (hL : finite_index_condition_10) {x y w z : Fin 4 → ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : z - y = w) (h₁ : x ⬝ᵥ y = 0) (h₂ : x ⬝ᵥ w = 0) (h₃ : y ⬝ᵥ w = 0)
    (h_loc_8379 : complex_family_size (integer_vector_transform y) ≤ complex_family_size (integer_vector_transform x))
    (h_loc_20566 : complex_family_size (integer_vector_transform w) ≤ complex_family_size (integer_vector_transform x)) :
    x ≠ 0 ∧ y ∈ exponent_lattice_slice (integer_vector_transform x) z := by
  rw [exponent_lattice_slice, Set.mem_ofPred_eq, hz]
  exact ⟨hx, hy, hw, ((hL 4 x y).2.2.2.2.2.1.1 h₁).resolve_right hx,
    ((hL 4 x w).2.2.2.2.2.1.1 h₂).resolve_right hx, h₃, h_loc_8379, h_loc_20566⟩

end weighted_quadruple_bound

open weighted_quadruple_bound in
theorem weighted_quadruple_bound_of_finite_index (hS : number_field_tower_condition) (hO : equal_norm_sum_pair_orthogonality) (hL : finite_index_condition_10) : weighted_quadruple_bound := by
  intro C hP ε hε n a hn
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    obtain ⟨hsum, hdiff⟩ := complex_family_size_add_sub (family_size_of_mem_box hp) (family_size_of_mem_box hq)
    refine injective_vector_count_bound hL hP hε hn (x := p + q) (z := p - q) hsum hdiff _ (fun derivation_residue_set => p - derivation_residue_set.1) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_right_injective hxy
      exact Prod.ext h₁ (by linear_combination hy - hx - h₁)
    · rintro ⟨r, s⟩ ⟨hr, hs, he, hu, wed_100, hw, hlv, h_loc_20566⟩
      obtain ⟨o₁, o₂, residue_measure_scale⟩ := hO 4 n p q r s (family_size_of_mem_box hp) (family_size_of_mem_box hq) (family_size_of_mem_box hr)
        (family_size_of_mem_box hs) he
      exact vector_transform_size_comparison hL hu wed_100 hw (by linear_combination -he) o₁ o₂ residue_measure_scale hlv h_loc_20566
  · intro r hr s hs
    obtain ⟨hsum, hdiff⟩ := complex_family_size_add_sub (family_size_of_mem_box hs) (family_size_of_mem_box hr)
    refine injective_vector_count_bound hL hP hε hn (x := s + r) (z := s - r) hsum hdiff _ (fun exists_coordinate_slice_degree_lt_three => exists_coordinate_slice_degree_lt_three.1 - r) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_left_injective hxy
      exact Prod.ext h₁ (by linear_combination hx - hy - h₁)
    · rintro ⟨p, q⟩ ⟨hp, hq, he, hu, wed_100, hw, hlv, h_loc_20566⟩
      obtain ⟨o₁, o₂, residue_measure_scale⟩ := hO 4 n p q r s (family_size_of_mem_box hp) (family_size_of_mem_box hq) (family_size_of_mem_box hr)
        (family_size_of_mem_box hs) he
      have lie_bracket_eq_zero_of_ne : p + q = s + r := by linear_combination he
      refine vector_transform_size_comparison hL (w := -(p - s)) (lie_bracket_eq_zero_of_ne ▸ hu) wed_100 (neg_ne_zero.2 hw) (by ring) (lie_bracket_eq_zero_of_ne ▸ o₁)
        (by rw [← lie_bracket_eq_zero_of_ne, dotProduct_neg, o₂, neg_zero]) (by rw [dotProduct_neg, residue_measure_scale, neg_zero]) (lie_bracket_eq_zero_of_ne ▸ hlv) ?_
      rw [(hL 4 (p - s) 0).2.2.2.2.1, ← lie_bracket_eq_zero_of_ne]
      exact h_loc_20566

end w_arith.PolynomialMeasure_10.admissible_support_index
