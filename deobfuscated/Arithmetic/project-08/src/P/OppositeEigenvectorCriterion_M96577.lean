module
public import P.SummableAndTsumGeometricNatAbs_M33966

@[expose] public section

namespace Corollaries_1

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace weierstrass_dedekind_criterion

open ValuationIntegralityCriterion

namespace PolynomialPrimes

variable {p : ℕ} [Fact p.Prime]


private theorem off_diagonal_entries_ne_zero {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨trace_bound_of_entry_bounds, dif_105⟩ := blo_104
  rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
  constructor
  · intro h
    apply dif_105 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * trace_bound_of_entry_bounds
  · intro h
    apply dif_105 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * trace_bound_of_entry_bounds

private theorem binary_quadratic_value_eq_det (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    binary_quadratic_value J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [binary_quadratic_value, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eq_zero_of_quadratic_value_eq_zero {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) {v : Fin 2 → ZMod p}
    (h : binary_quadratic_value J v = 0) : v = 0 := by
  have hlo_156 := (off_diagonal_entries_ne_zero blo_104).1
  obtain ⟨trace_bound_of_entry_bounds, dif_105⟩ := blo_104
  rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
  rw [binary_quadratic_value_eq_det] at h
  by_cases hv1 : v 1 = 0
  · have height_cons_one_le_sum : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [hlo_156] using this
    ext i; fin_cases i <;> simp [height_cons_one_le_sum, hv1]
  · exfalso
    apply dif_105 ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * trace_bound_of_entry_bounds

private theorem binary_quadratic_value_transform {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (dif_105 : g.det = 1) (v : Fin 2 → ZMod p) :
    binary_quadratic_value J (g *ᵥ v) = ε * binary_quadratic_value J v := by
  have h_le_5412 : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, h_le_5412, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [binary_quadratic_value, key]
  rw [Matrix.det_fin_two] at dif_105
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * dif_105

private theorem matrix_eq_zero_of_nontrivial_kernel {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) (h_loc_13423 : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h_loc_13423,
      Matrix.mulVec_zero, smul_zero]
  have hn : binary_quadratic_value J v ≠ 0 := fun h0 => wed_100 (eq_zero_of_quadratic_value_eq_zero blo_104 h0)
  rw [binary_quadratic_value_eq_det] at hn
  have e1 := congrFun h_loc_13423 0
  have e2 := congrFun h_loc_13423 1
  have spe_100 := congrFun hu 0
  have finite_prime_condition_of_max_valuation_diff := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have h_loc_19828 : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * spe_100)).resolve_right hn
  have hei_103 : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * spe_100 - u0 * e1)).resolve_right hn
  have hlo_156 : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * finite_prime_condition_of_max_valuation_diff)).resolve_right hn
  have h_loc_5274 : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * finite_prime_condition_of_max_valuation_diff - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_loc_19828, hei_103, hlo_156, h_loc_5274]

theorem quadratic_value_preserved_up_to_sign {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J)
    (v : Fin 2 → ZMod p) : binary_quadratic_value J (g.1 *ᵥ v) = binary_quadratic_value J v ∨ binary_quadratic_value J (g.1 *ᵥ v) = -binary_quadratic_value J v := by
  have dif_105 : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using binary_quadratic_value_transform (ε := 1) (by norm_num) (by rw [one_smul]; exact h) dif_105 v
  · right
    simpa using binary_quadratic_value_transform (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) dif_105 v

theorem diagonal_entry_sq_eq_neg_one {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) (hlo_156 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have h_loc_9291 := (off_diagonal_entries_ne_zero blo_104).1
  have dif_105 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, hlo_156] at dif_105
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have symplectic_entry_eq_dot_product := congrFun (congrFun h 0) 0
    have frame_sub_ne_zero := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hlo_156] at symplectic_entry_eq_dot_product frame_sub_ne_zero
    have h_loc_5274 : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination frame_sub_ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h_loc_9291)
    have hei_103 : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination symplectic_entry_eq_dot_product
      exact (mul_eq_zero.mp this).resolve_right h_loc_9291
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [h_loc_5274] at dif_105; linear_combination dif_105
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hlo_156, hei_103, h_loc_5274] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hlo_156, hei_103, h_loc_5274] <;> linear_combination h0
  · have frame_sub_ne_zero := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hlo_156, Matrix.neg_apply] at frame_sub_ne_zero
    have h_loc_5274 : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination frame_sub_ne_zero
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right h_loc_9291)
    rw [h_loc_5274] at dif_105
    linear_combination -dif_105

private theorem commute_up_to_sign_of_mem_fiber_1 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem opposite_eigenvector_criterion {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := matrix_eq_zero_of_nontrivial_kernel blo_104 h0 wed_100 (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem special_linear_fiber_card_le_two {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J)
    {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((special_linear_fiber J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (special_linear_fiber J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact opposite_eigenvector_criterion blo_104 ha.2 hb.2 wed_100 (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases commute_up_to_sign_of_mem_fiber_1 (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem quadratic_root_count_le_two {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have exists_weighted_homogeneous_monic_relation : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have eva_108 : P ≠ 0 := by intro h; rw [h] at exists_weighted_homogeneous_monic_relation; simp at exists_weighted_homogeneous_monic_relation
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots eva_108]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := exists_weighted_homogeneous_monic_relation ▸ Polynomial.card_roots' P

private theorem signed_commutant_card_le {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have h_loc_9291 := (off_diagonal_entries_ne_zero blo_104).1
  have he : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hcol : ∀ g : SL(2, ZMod p), g.1 *ᵥ ![1, 0] = ![g 0 0, g 1 0] := by
    intro g; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fiber : ∀ c : ZMod p, (S.filter fun g => g 1 0 = c).card ≤ 2 := by
    intro c
    calc _ ≤ ((S.filter fun g => g 1 0 = c).image fun g => g 0 0).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          refine opposite_eigenvector_criterion blo_104 ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * binary_quadratic_value J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := binary_quadratic_value_transform hε hg.1 g.2 ![1, 0]
          rw [hcol, binary_quadratic_value_eq_det, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := quadratic_root_count_le_two h_loc_9291
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem special_linear_fiber_card_le {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) :
    (special_linear_fiber J).card ≤ 4 * p := by
  classical
  calc (special_linear_fiber J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases commute_up_to_sign_of_mem_fiber_1 hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (signed_commutant_card_le blo_104 (by norm_num)) (signed_commutant_card_le blo_104 (by norm_num)))
    _ = 4 * p := by ring

noncomputable def matrix_quadratic_form (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem transformed_quadratic_value (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    matrix_quadratic_form J ![a, b] = binary_quadratic_value J ![2⁻¹ * b, 48 * a] := by
  simp [matrix_quadratic_form, binary_quadratic_value, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem modular_pair_fiber_count (hE : elliptic_extension_condition_1) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ special_linear_fiber J, ((modular_pairs p A B).filter fun v => g.1 *ᵥ v ∈ modular_pairs p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have h_loc_7837 : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with int_109
  set mem_zero_locus_iff : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with h_loc_12225
  set N := special_linear_fiber J with hN
  set Q := matrix_quadratic_form J with h_loc_22225
  have height_bound_scaled_monomial : modular_pairs p A B = Z.image mem_zero_locus_iff := rfl
  have h_loc_8439 : ∀ z ∈ Z, mem_zero_locus_iff z = 0 → z = 0 := by
    intro z hz h
    simp only [int_109, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [h_loc_12225, h_loc_7837, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have h_loc_18077 : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = binary_quadratic_value J (mem_zero_locus_iff z) := fun z =>
    transformed_quadratic_value J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', h_loc_22225, transformed_quadratic_value] at hx
    have h0 := eq_zero_of_quadratic_value_eq_zero blo_104 hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [h_loc_7837, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have rational_function_derivation_identity : ∀ g : SL(2, ZMod p), ((modular_pairs p A B).filter fun v => g.1 *ᵥ v ∈ modular_pairs p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z' then 1 else 0 := by
    intro g
    rw [height_bound_scaled_monomial, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with h_loc_18443
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have height_cons_one_le_sum : mem_zero_locus_iff z = 0 := by subst h0; ext i; fin_cases i <;> simp [h_loc_12225]
      by_cases h_loc_23187 : z' = 0
      · subst h0 h_loc_23187
        have : (N.filter fun g =>         g.1 *ᵥ mem_zero_locus_iff 0 = mem_zero_locus_iff 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : mem_zero_locus_iff z' ≠ 0 := fun  h => h_loc_23187 (h_loc_8439 z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [height_cons_one_le_sum, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have wed_100 : mem_zero_locus_iff z ≠ 0 := fun h => h0 (h_loc_8439 z hz h)
      by_cases eva_108 : (N.filter fun g => g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z').Nonempty
      · obtain ⟨g, hg⟩ := eva_108
        rw [Finset.mem_filter] at hg
        have key := quadratic_value_preserved_up_to_sign hg.1 (mem_zero_locus_iff z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z').card ≤ 2 := special_linear_fiber_card_le_two blo_104 wed_100 (mem_zero_locus_iff z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_loc_18077, h_loc_18077, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_loc_18077, h_loc_18077, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 eva_108, Finset.card_empty]
        exact Nat.zero_le _
  have house_zero_2 : (0 : ℤ × ℤ) ∈ Z := by simp [int_109]
  have hsum : (∑ g ∈ N, ((modular_pairs p A B).filter fun v => g.1 *ᵥ v ∈ modular_pairs p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((modular_pairs p A B).filter fun v => g.1 *ᵥ v ∈ modular_pairs p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => rational_function_derivation_identity g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ mem_zero_locus_iff z = mem_zero_locus_iff z').card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = 0 ∧ z' = 0 then N.card else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => step3 z hz z' hz'
      _ = N.card + 2 * E 1 + 2 * E (-1) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h_loc_18443, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', house_zero_2]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have h_le_2560 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast special_linear_fiber_card_le blo_104
  have hcast : ((∑ g ∈ N, ((modular_pairs p A B).filter fun v => g.1 *ᵥ v ∈ modular_pairs p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [h_loc_18443] at hcast
  linarith


private theorem norm_character_sum_le_1 (φ : ZMod p → ℂ) (a b : ZMod p) : ‖character_sum φ a b‖ ≤ complex_family_size φ := by
  unfold character_sum complex_family_size
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * residue_character_1 (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * residue_character_1 (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, residue_character_1, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem mem_modular_pairs_of_bounds_1 {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ modular_pairs p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold modular_pairs
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def prime_threshold_1 (m : ℕ) : ℕ := 2 ^ m

private theorem prime_threshold_ge_five (m : ℕ) (h : 3 ≤ m) : 5 ≤ prime_threshold_1 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem five_le_of_degree_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 5 ≤ p :=
  (prime_threshold_ge_five (2 ^ 160) (by norm_num)).trans hp

theorem modular_residue_transform_bound (hW : weierstrass_uniformity_condition) (hU : weierstrass_reduction_condition) (hp : weierstrass_degree_bound_1 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ^ 2 ≤
      complex_family_size (fun x : ZMod p => modular_residue_value d τ x) * complex_family_size (fun x : ZMod p => modular_residue_value d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => modular_residue_value d τ x with ht
  set t' : ZMod p → ℂ := fun x => modular_residue_value d' τ x with ht'
  set uniform_arithmetic_bounds := modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have five_le_prime_1 : 5 ≤ p := five_le_of_degree_bound hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have h_loc_11517 := hW p ρ five_le_prime_1 hρ g t t'
  have pairwise_disjoint_1 := (hU p d τ hp hτ).2 hy
  have h_loc_19271 := (hU p d' τ hp hτ).2 hy
  refine h_loc_11517.trans ?_
  have hs : 0 ≤ complex_family_size t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ complex_family_size t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ complex_family_size t * complex_family_size t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖character_sum t (v 1) (v 0)‖ * ‖character_sum t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      complex_family_size t * complex_family_size t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ uniform_arithmetic_bounds.filter (fun v => g.1 *ᵥ v ∈ uniform_arithmetic_bounds) then 1 else 0) := by
    intro v
    have h_loc_24386 : 0 ≤ ‖character_sum t (v 1) (v 0)‖ := norm_nonneg _
    have h_mem_1528 : 0 ≤ ‖character_sum t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := norm_character_sum_le_1 t (v 1) (v 0)
    have h_mem_1290 := norm_character_sum_le_1 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ uniform_arithmetic_bounds.filter (fun v => g.1 *ᵥ v ∈ uniform_arithmetic_bounds) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : complex_family_size t * complex_family_size t' * (1 / (p : ℝ) ^ 9) ≤
        complex_family_size t * complex_family_size t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ uniform_arithmetic_bounds.filter (fun v => g.1 *ᵥ v ∈ uniform_arithmetic_bounds) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases pairwise_disjoint_1 (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ complex_family_size t / (p : ℝ) ^ 9 * complex_family_size t' := mul_le_mul hX h_mem_1290 h_mem_1528 (by positivity)
        _ = _ := by ring
    rcases h_loc_19271 ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', h_loc_21736, h_loc_23187, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ complex_family_size t * (complex_family_size t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY h_mem_1528 hs
        _ = _ := by ring
    have wed_100 : v ∈ uniform_arithmetic_bounds := mem_modular_pairs_of_bounds_1 h1 h0 ha hb hp2
    have h_loc_6259 : g.1 *ᵥ v ∈ uniform_arithmetic_bounds := mem_modular_pairs_of_bounds_1 h_loc_21736 h_loc_23187 ha' hb' hp2
    simp only [Finset.mem_filter, wed_100, h_loc_6259, and_self, ↓reduceIte]
    calc _ ≤ complex_family_size t * complex_family_size t' := mul_le_mul hXs h_mem_1290 h_mem_1528 hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, complex_family_size t * complex_family_size t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ uniform_arithmetic_bounds.filter (fun v => g.1 *ᵥ v ∈ uniform_arithmetic_bounds) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end PolynomialPrimes

end weierstrass_dedekind_criterion

end Corollaries_1
