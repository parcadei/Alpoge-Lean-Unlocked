import P.PolynomialExpressionBoundMapOfMonomial_M76082

noncomputable section
namespace w_arith.Deduction_1.AnySector_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1 w_arith.Deduction_1.SectorPacking_1 PolynomialRelations_10
open scoped Polynomial

namespace PadicPolynomialData

theorem exists_grid_point_avoiding_polynomials (h_loc_10562 : finite_polynomial_image_avoidance) (T : ℕ → ℕ → ℤ × ℤ) (r₁ r₂ r₃ r₄ : ℚ)
    (hT : ∀ x y : ℕ, r₁ * ((T x y).1 : ℚ) + r₂ * ((T x y).2 : ℚ) = x ∧
      r₃ * ((T x y).1 : ℚ) + r₄ * ((T x y).2 : ℚ) = y)
    (L : Finset (ℚ[X] × ℚ[X])) : ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
      (l.1.eval r, l.2.eval r) ≠ (((T x y).1 : ℚ), ((T x y).2 : ℚ)) := by
  classical
  obtain ⟨x, y, hxy⟩ := h_loc_10562 (L.image fun l =>
    (Polynomial.C r₁ * l.1 + Polynomial.C r₂ * l.2, Polynomial.C r₃ * l.1 + Polynomial.C r₄ * l.2))
  refine ⟨x, y, fun l hl r h => hxy _ (Finset.mem_image_of_mem _ hl) r ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2]
  exact Prod.ext (hT x y).1 (hT x y).2

theorem shear_mem_rational_pair_locus {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ rational_pair_locus α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

def eq_zero_of_grid_vanishing (p : FinitePadicDifferentialData) (k x y : ℕ) : ℤ × ℤ := padic_weight_transform p ((x : ℤ) + k * y, (y : ℤ))

theorem rational_grid_point_mem {p : FinitePadicDifferentialData} {k : ℕ} (hk : 1 ≤ (k : ℝ) * p.α) (x y : ℕ) :
    (((eq_zero_of_grid_vanishing p k x y).1 : ℚ), ((eq_zero_of_grid_vanishing p k x y).2 : ℚ)) ∈ p.set :=
  padic_weight_transform_mem (shear_mem_rational_pair_locus p.pos hk x y)

theorem grid_transform_inverse (p : FinitePadicDifferentialData) (k x y : ℕ) :
    ((p.a : ℚ) - k * p.c) * ((eq_zero_of_grid_vanishing p k x y).1 : ℚ) + ((p.b : ℚ) - k * p.d) * ((eq_zero_of_grid_vanishing p k x y).2 : ℚ) = x ∧
      (p.c : ℚ) * ((eq_zero_of_grid_vanishing p k x y).1 : ℚ) + p.d * ((eq_zero_of_grid_vanishing p k x y).2 : ℚ) = y := by
  obtain ⟨h1, h2⟩ := weight_transform_linear_identity p ((x : ℤ) + k * y, (y : ℤ))
  dsimp only at h1 h2
  have e1 : (p.a : ℚ) * ((eq_zero_of_grid_vanishing p k x y).1 : ℚ) + p.b * ((eq_zero_of_grid_vanishing p k x y).2 : ℚ) = x + k * y := by
    simp only [eq_zero_of_grid_vanishing]
    exact_mod_cast h1
  have e2 : (p.c : ℚ) * ((eq_zero_of_grid_vanishing p k x y).1 : ℚ) + p.d * ((eq_zero_of_grid_vanishing p k x y).2 : ℚ) = y := by
    simp only [eq_zero_of_grid_vanishing]
    exact_mod_cast h2
  exact ⟨by linear_combination e1 - (k : ℚ) * e2, e2⟩

theorem val_affine_of_total_degree_le_one {f : BinaryPolynomial_1} (h : f.totalDegree ≤ 1) :
    ∃ c₀ c₁ c₂ : ℚ, ∀ z : ℤ × ℤ, val f z = c₀ + c₁ * z.1 + c₂ * z.2 := by
  refine ⟨∑ d ∈ f.support, f.coeff d * (1 - (d 0 : ℚ) - (d 1 : ℚ)),
    ∑ d ∈ f.support, f.coeff d * (d 0 : ℚ), ∑ d ∈ f.support, f.coeff d * (d 1 : ℚ), fun z => ?_⟩
  rw [val, ev, eval_eq', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs := (le_totalDegree hd).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hs
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
  rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> push_cast <;> ring

theorem exists_nonzero_relation_of_card_lt (c₁ c₂ : ℚ) : ∃ u : ℤ × ℤ, u ≠ 0 ∧ c₁ * u.1 + c₂ * u.2 = 0 := by
  by_cases h2 : c₂ = 0
  · exact ⟨(0, 1), by simp, by simp [h2]⟩
  refine ⟨(c₂.num * c₁.den, -(c₁.num * c₂.den)), fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact h2 (Rat.num_eq_zero.1 h')
    · exact c₁.den_nz (by exact_mod_cast h')
  · push_cast
    rw [← Rat.mul_den_eq_num c₁, ← Rat.mul_den_eq_num c₂]
    ring

theorem exists_translate_mem_pair_locus {α : ℝ} (hα : 0 < α) (m : ℤ × ℤ) : ∃ W : ℤ × ℤ,
    ((W.1 : ℚ), (W.2 : ℚ)) ∈ rational_pair_locus α ∧ ((((W.1 + m.1 : ℤ) : ℚ)), (((W.2 + m.2 : ℤ) : ℚ))) ∈ rational_pair_locus α := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * |(m.2 : ℝ)|) / α + |(m.1 : ℝ)|)
  have hN' : 2 * |(m.2 : ℝ)| + α * |(m.1 : ℝ)| ≤ α * N := by
    have := mul_le_mul_of_nonneg_left hN hα.le
    rwa [mul_add, mul_div_cancel₀ _ hα.ne'] at this
  have a1 := abs_nonneg (m.2 : ℝ)
  have a2 := le_abs_self (m.2 : ℝ)
  have a3 := neg_abs_le (m.2 : ℝ)
  have le_one_sub_inv_mul := neg_abs_le (m.1 : ℝ)
  have iterate_two_pow_le_ack := abs_nonneg (m.1 : ℝ)
  refine ⟨((N : ℤ), |m.2|), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast
  · exact abs_nonneg _
  · nlinarith [mul_nonneg hα.le iterate_two_pow_le_ack]
  · have := neg_abs_le (m.2 : ℚ)
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left le_one_sub_inv_mul hα.le]

theorem two_le_total_degree_of_value_condition {f : BinaryPolynomial_1} {S : Set (ℚ × ℚ)} (hP : binary_value_condition f S) (p : FinitePadicDifferentialData)
    (hp : p.set ⊆ S) : 2 ≤ f.totalDegree := by
  by_contra hlt
  obtain ⟨c₀, c₁, c₂, hf⟩ := val_affine_of_total_degree_le_one (by omega : f.totalDegree ≤ 1)
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_relation_of_card_lt c₁ c₂
  obtain ⟨W, hW, hW'⟩ := exists_translate_mem_pair_locus p.pos (p.a * u.1 + p.b * u.2, p.c * u.1 + p.d * u.2)
  have hz : (((padic_weight_transform p W).1 : ℚ), ((padic_weight_transform p W).2 : ℚ)) ∈ S := hp (padic_weight_transform_mem hW)
  have hz' : (((padic_weight_transform p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).1 : ℚ),
      ((padic_weight_transform p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).2 : ℚ)) ∈ S :=
    hp (padic_weight_transform_mem (w := (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) hW')
  have e : padic_weight_transform p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2)) =
      ((padic_weight_transform p W).1 + u.1, (padic_weight_transform p W).2 + u.2) :=
    Prod.ext (by simp only [padic_weight_transform]; linear_combination u.1 * determinant_sq_eq_one p)
      (by simp only [padic_weight_transform]; linear_combination u.2 * determinant_sq_eq_one p)
  have h1 : val f (padic_weight_transform p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) =
      val f (padic_weight_transform p W) := by
    rw [e, hf, hf]
    push_cast
    linear_combination hu
  have wed_100 := hP.injOn hz' hz h1
  rw [e] at wed_100
  have a := congrArg Prod.fst wed_100
  have b := congrArg Prod.snd wed_100
  dsimp only at a b
  exact hu0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

end PadicPolynomialData

open PadicPolynomialData in
theorem polynomial_value_bound_holds : polynomial_value_bound_6 := by
  intro h_loc_10562 hSp h_arg_4676 f S hS hP
  obtain ⟨P, eva_108, h_loc_14536⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P eva_108
  have hp : p.set ⊆ S := fun z hz => (h_loc_14536 z).2 ⟨p, hpP, hz⟩
  have h2 := two_le_total_degree_of_value_condition hP p hp
  by_contra hne2
  have h3 : 3 ≤ f.totalDegree := by omega
  obtain ⟨L, n₀, hL⟩ := h_arg_4676 f S hS hP (hSp f S hS hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have h_loc_15038 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hTS : ∀ x y, (((eq_zero_of_grid_vanishing p k x y).1 : ℚ), ((eq_zero_of_grid_vanishing p k x y).2 : ℚ)) ∈ S :=
    fun x y => hp (rational_grid_point_mem h_loc_15038 x y)
  choose g h_le_396 h_loc_6259 using fun m : ℕ => hP.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := exists_grid_point_avoiding_polynomials h_loc_10562 (eq_zero_of_grid_vanishing p k) _ _ _ _ (grid_transform_inverse p k)
    (L ∪ (Finset.range n₀).image fun m => (Polynomial.C ((g m).1 : ℚ), Polynomial.C ((g m).2 : ℚ)))
  obtain ⟨n, hn⟩ := hP.mapsTo (hTS x y)
  by_cases hlt : n < n₀
  · have hg : g n = eq_zero_of_grid_vanishing p k x y := hP.injOn (h_le_396 n) (hTS x y) (by rw [h_loc_6259 n, hn])
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0
      (by simp [hg])
  · obtain ⟨l, hl, z, hz, com_102, h_loc_12021⟩ := hL n (not_lt.1 hlt)
    have h_lt_49 : z = eq_zero_of_grid_vanishing p k x y := hP.injOn hz (hTS x y) (by rw [com_102, hn])
    exact hxy l (Finset.mem_union_left _ hl) n (by rw [← h_lt_49]; exact h_loc_12021)

end w_arith.Deduction_1.AnySector_1
