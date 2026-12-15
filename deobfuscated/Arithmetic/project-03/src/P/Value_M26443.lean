module
public import P.HeightMulLe_M64764

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1

variable {Ω : Type*} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)

def compatible_sections_subring : Subring (∀ o, F o) where
  carrier := {x | ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o)}
  zero_mem' := ⟨0, fun o => by simp⟩
  one_mem' := ⟨0, fun o => by simp⟩
  neg_mem' := fun ⟨C, h⟩ => ⟨C, fun o => by simpa using h o⟩
  mul_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun o =>
    (height_mul_le_2 (x o) (y o)).trans (by linarith [h o, h' o])⟩
  add_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨Real.log 2 + C + C', fun o =>
    (ht_add_le (x o) (y o)).trans (by
      have := mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) (Real.log_nonneg one_le_two)
      linarith [h o, h' o])⟩

namespace compatible_sections_subring

variable {F H}

def value_1 (o : Ω) : compatible_sections_subring F H →+* F o := (Pi.evalRingHom F o).comp (compatible_sections_subring F H).subtype

@[simp] theorem point_value_eq_map_aeval (o : Ω) (x : compatible_sections_subring F H) : value_1 o x = x.1 o := rfl

theorem valuation_base_change_of_order_one {x : ∀ o, F o} : x ∈ compatible_sections_subring F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o) := Iff.rfl

theorem mem_sections_iff_height_bound (hH : ∀ o, 1 ≤ H o) {x : ∀ o, F o} :
    x ∈ compatible_sections_subring F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * H o := by
  rw [valuation_base_change_of_order_one]
  exact exists_congr fun C => forall_congr' fun o => by rw [max_eq_right (hH o)]

theorem mem_filtration_of_le {x : ∀ o, F o} (C : ℝ) (hC : 0 ≤ C) (h : ∀ o, ht (x o) ≤ C * (H o + 1)) :
    x ∈ compatible_sections_subring F H :=
  valuation_base_change_of_order_one.mpr ⟨2 * C, fun o => (h o).trans <| by
    nlinarith [le_max_left 1 (H o), le_max_right 1 (H o)]⟩

theorem inv_mem_of_residue_ne_zero {x : ∀ o, F o} (hx : x ∈ compatible_sections_subring F H) : (fun o => (x o)⁻¹) ∈ compatible_sections_subring F H := by
  obtain ⟨C, hC⟩ := valuation_base_change_of_order_one.mp hx
  exact valuation_base_change_of_order_one.mpr ⟨C, fun o => by simpa using hC o⟩

private theorem mul_le_sum_max_mul {α : Type*} (s : Finset α) (C : α → ℝ) {i : α} (hi : i ∈ s) {m : ℝ}
    (hm : 0 ≤ m) : C i * m ≤ (∑ j ∈ s, max 0 (C j)) * m :=
  mul_le_mul_of_nonneg_right ((le_max_right 0 (C i)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) hi)) hm

private theorem sum_positive_parts_nonneg {α : Type*} (s : Finset α) (C : α → ℝ) : 0 ≤ ∑ j ∈ s, max 0 (C j) :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

private theorem exists_uniform_height_bound_1 {α : Type*} (s : Finset α) (x : α → ∀ o, F o)
    (hx : ∀ i ∈ s, x i ∈ compatible_sections_subring F H) (h0 : ∀ i ∉ s, ∀ o, x i o = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht (x i o) ≤ C * max 1 (H o) := by
  classical
  choose! C hC using fun i hi => valuation_base_change_of_order_one.mp (hx i hi)
  refine ⟨∑ j ∈ s, max 0 (C j), sum_positive_parts_nonneg s C, fun i o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  by_cases hi : i ∈ s
  · exact (hC i hi o).trans (mul_le_sum_max_mul s C hi hM)
  · rw [h0 i hi o, height_zero]
    exact mul_nonneg (sum_positive_parts_nonneg s C) hM

theorem exists_lipschitz_remainder {α : Type*} [Finite α] (x : α → compatible_sections_subring F H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((x i).1 o) ≤ C * max 1 (H o) := by
  obtain ⟨_⟩ := nonempty_fintype α
  exact exists_uniform_height_bound_1 Finset.univ (fun i => (x i).1) (fun i _ => (x i).2) (by simp)

theorem diagonal_mem_generated_subring {α : Type*} [Finite α] (x : α → compatible_sections_subring F H) (c : Ω → α) :
    (fun o => (x (c o)).1 o) ∈ compatible_sections_subring F H := by
  obtain ⟨C, -, hC⟩ := exists_lipschitz_remainder x
  exact valuation_base_change_of_order_one.mpr ⟨C, fun o => hC (c o) o⟩

theorem mem_compatible_sections_of_piecewise {α : Type*} [Finite α] (x : α → compatible_sections_subring F H) {y : ∀ o, F o}
    (h : ∀ o, y o = 0 ∨ ∃ i, y o = (x i).1 o) : y ∈ compatible_sections_subring F H := by
  obtain ⟨C, analytic_geometry, hC⟩ := exists_lipschitz_remainder x
  refine valuation_base_change_of_order_one.mpr ⟨C, fun o => ?_⟩
  rcases h o with h | ⟨i, h⟩
  · rw [h, height_zero]
    exact mul_nonneg analytic_geometry (zero_le_one.trans (le_max_left _ _))
  · rw [h]
    exact hC i o

theorem nat_cast_mem_of_log_bound (N : Ω → ℕ) (C : ℝ) (h : ∀ o, Real.log (N o) ≤ C * max 1 (H o)) :
    (fun o => (N o : F o)) ∈ compatible_sections_subring F H :=
  valuation_base_change_of_order_one.mpr ⟨C, fun o => (ht_nat_cast_le_log (N o)).trans (h o)⟩

theorem height_bound_reindex {Ω' : Type*} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o))
    {x : ∀ o, F o} (hx : x ∈ compatible_sections_subring F H) :
    (fun o => x (φ o)) ∈ compatible_sections_subring (fun o => F (φ o)) H' := by
  obtain ⟨C₀, hC₀⟩ := valuation_base_change_of_order_one.mp hx
  refine valuation_base_change_of_order_one.mpr ⟨max C₀ 0 * max 1 C, fun o => ?_⟩
  have hM : 1 ≤ max 1 (H' o) := le_max_left _ _
  have h1 : max 1 (H (φ o)) ≤ max 1 C * max 1 (H' o) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hM)
      ((hH o).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hM)))
  calc ht (x (φ o)) ≤ C₀ * max 1 (H (φ o)) := hC₀ (φ o)
    _ ≤ max C₀ 0 * max 1 (H (φ o)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (le_max_left _ _))
    _ ≤ max C₀ 0 * (max 1 C * max 1 (H' o)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C₀ 0 * max 1 C * max 1 (H' o) := (mul_assoc _ _ _).symm

theorem exists_bounded_nonzero_polynomial (P : ∀ o, Polynomial (F o)) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hP : ∀ i, (fun o => (P o).coeff i) ∈ compatible_sections_subring F H) :
    ∃ Q : Polynomial (compatible_sections_subring F H), Q.natDegree ≤ D ∧ ∀ o, Q.map (value_1 o) = P o := by
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.monomial i ⟨_, hP i⟩,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), fun o => ?_⟩
  conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
  simp [Polynomial.map_sum]

theorem exists_section_polynomial {σ : Type*} [Finite σ] (P : ∀ o, MvPolynomial σ (F o)) (D : ℕ)
    (hD : ∀ o, (P o).totalDegree ≤ D) (hP : ∀ m, (fun o => (P o).coeff m) ∈ compatible_sections_subring F H) :
    ∃ Q : MvPolynomial σ (compatible_sections_subring F H), Q.totalDegree ≤ D ∧ ∀ o, Q.map (value_1 o) = P o := by
  classical
  set S := (Finsupp.finite_of_degree_le (σ := σ) D).toFinset
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m ⟨_, hP m⟩,
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), fun o => ?_⟩
  · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simpa [S, Finsupp.sum, Finsupp.degree_apply] using hm)
  · ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp fun hs => hm (by
        simpa [S, Finsupp.sum, Finsupp.degree_apply] using (MvPolynomial.le_totalDegree hs).trans (hD o))]
      simp

theorem exists_polynomial_of_compatible_coefficients (P : ∀ o, Polynomial (Polynomial (F o))) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hD' : ∀ o j, ((P o).coeff j).natDegree ≤ D)
    (hP : ∀ i j, (fun o => ((P o).coeff j).coeff i) ∈ compatible_sections_subring F H) :
    ∃ Q : Polynomial (Polynomial (compatible_sections_subring F H)), Q.natDegree ≤ D ∧ (∀ j, (Q.coeff j).natDegree ≤ D) ∧
      ∀ o, Q.map (Polynomial.mapRingHom (value_1 o)) = P o := by
  choose Q hQ hQP using fun j =>
    exists_bounded_nonzero_polynomial (fun o => (P o).coeff j) D (fun o => hD' o j) (fun i => hP i j)
  refine ⟨∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (Q j),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    fun j => ?_, fun o => ?_⟩
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs
    exacts [hQ j, by simp]
  · conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
    simp [Polynomial.map_sum, hQP]

theorem height_map_coeff_le (Q : Polynomial (compatible_sections_subring F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((Q.map (value_1 o)).coeff i) ≤ C * max 1 (H o) := by
  obtain ⟨C, analytic_geometry, hC⟩ := exists_uniform_height_bound_1 Q.support (fun i => (Q.coeff i).1)
    (fun i _ => (Q.coeff i).2) (fun i hi o => by simp [Polynomial.notMem_support_iff.mp hi])
  exact ⟨C, analytic_geometry, fun i o => by simpa using hC i o⟩

theorem uniform_height_map_coeff_le {σ : Type*} (Q : MvPolynomial σ (compatible_sections_subring F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m o, ht ((Q.map (value_1 o)).coeff m) ≤ C * max 1 (H o) := by
  obtain ⟨C, analytic_geometry, hC⟩ := exists_uniform_height_bound_1 Q.support (fun m => (Q.coeff m).1)
    (fun m _ => (Q.coeff m).2) (fun m hm o => by simp [MvPolynomial.notMem_support_iff.mp hm])
  exact ⟨C, analytic_geometry, fun m o => by simpa [MvPolynomial.coeff_map] using hC m o⟩

theorem height_map_iterated_coeff_le (Q : Polynomial (Polynomial (compatible_sections_subring F H))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j o,
      ht (((Q.map (Polynomial.mapRingHom (value_1 o))).coeff j).coeff i) ≤ C * max 1 (H o) := by
  classical
  choose C analytic_geometry hC using fun j => height_map_coeff_le (Q.coeff j)
  refine ⟨∑ j ∈ Q.support, max 0 (C j), sum_positive_parts_nonneg _ _, fun i j o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
  by_cases hj : j ∈ Q.support
  · exact (hC j i o).trans (mul_le_sum_max_mul _ _ hj hM)
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.map_zero, Polynomial.coeff_zero, height_zero]
    exact mul_nonneg (sum_positive_parts_nonneg _ C) hM

end compatible_sections_subring

end w_arith.scalar_extension_condition_1
