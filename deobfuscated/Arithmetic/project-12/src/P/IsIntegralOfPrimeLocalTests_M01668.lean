import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace size_hypothesis_holds

abbrev dedekind_prime_index := Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 7)

abbrev polynomial_family_space (n : ℕ) := dedekind_prime_index ⊕ (dedekind_prime_index × Fin n) ⊕ Fin 3

abbrev MonicPlaneModel := dedekind_prime_index ⊕ Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 3)

def polynomial_family_middle_or_right_two {n : ℕ} : polynomial_family_space n → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun t => t = 2))

def univariate_specialization_1 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![Polynomial.X, 0] P

def plane_model_polynomial (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : polynomial_family_space n → MvPolynomial (Fin 2) k) (e : MonicPlaneModel) : MvPolynomial (Fin 2) k :=
  let F : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
  let φ := F ^ (2 * n ^ 2)
  let π := P (.inl (.inl 0))
  let g := P (.inl (.inl 1))
  let h := P (.inl (.inl 2))
  let E := fun i a j => P (.inl (.inr (i, a, j)))
  let A := P (.inr (.inr 0))
  let U := P (.inr (.inr 1))
  let R := P (.inr (.inr 2))
  Sum.elim (fun w => P (.inl w) ^ n +
      ∑ j : Fin n, P (.inr (.inl (w, j))) * P (.inl w) ^ (j : ℕ) * φ ^ (n - (j : ℕ)))
    (Sum.elim (fun t => ![U * A - R, π ^ n - F * g * φ ^ (n - 1), ∑ i, ∑ a, E i a 0 - φ - F * h] t)
      (fun x => ![if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) x.1 * φ - π * E x.1 x.2.1 1 - F * E x.1 x.2.1 2 * φ,
        if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * π ^ (x.2.1 : ℕ) -
            (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) x.1 * E x.1 x.2.1 3 + F ^ 7 * E x.1 x.2.1 4) * φ ^ (x.2.1 : ℕ),
        (E x.1 x.2.1 0 * A - F ^ scale_dominates_zero n * E x.1 x.2.1 6) * φ ^ (scale_dominates_zero n / encard_ge_of_short_vector x.2.1) -
          π ^ (scale_dominates_zero n / encard_ge_of_short_vector x.2.1) * E x.1 x.2.1 5] x.2.2)) e

abbrev Inv_100 (n r : ℕ) := (Fin r × (polynomial_family_space n ⊕ MonicPlaneModel)) ⊕ Fin r

abbrev siegel_coordinate_family {n r : ℕ} (j : Fin r) : Inv_100 n r := .inl (j, .inl (.inr (.inr 2)))

def plane_model_polynomial_family_conditions (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [Field k]
    (D : MvPolynomial (Fin 2) k) (Q : k → Prop) (P : polynomial_family_space n → MvPolynomial (Fin 2) k) : Prop :=
  (∀ s, AffineRelationSystem n k Q (P s)) ∧ (∀ s, polynomial_family_middle_or_right_two s → ∀ m ∈ (P s).support, m 1 = 0) ∧
    (univariate_specialization_1 (P (.inr (.inr 2)))).Monic ∧
    (P (.inr (.inr 0))).totalDegree + 2 * scale_dominates_zero n < scale_dominates_zero n * f.natDegree ∧
    ∀ e, D ∣ plane_model_polynomial n c f k P e

abbrev RelationTerm {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0) := Σ t : τ, (MapComplexityBound t).support

def universal_relation_poly {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    MvPolynomial (Fin 2) (MvPolynomial (RelationTerm MapComplexityBound) ℤ) :=
  ∑ m : (MapComplexityBound t).support, monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩)

def relation_term_value {τ : Type} (MapComplexityBound : τ → MvPolynomial (Fin 2) ℂ) : RelationTerm MapComplexityBound → ℂ :=
  fun v => (MapComplexityBound v.1).coeff v.2

def relation_polynomials_1 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (MapComplexityBound : Inv_100 n r → MvPolynomial (Fin 2) ℂ) : Set (MvPolynomial (RelationTerm MapComplexityBound) ℤ) :=
  {p | ∃ (j : Fin r) (e : MonicPlaneModel) (m : Fin 2 →₀ ℕ), p =
      (plane_model_polynomial n c f _ (fun s => universal_relation_poly MapComplexityBound (.inl (j, .inl s))) e -
        universal_relation_poly MapComplexityBound (.inr j) * universal_relation_poly MapComplexityBound (.inl (j, .inr e))).coeff m} ∪
  {p | ∃ (j : Fin r) (m : (MapComplexityBound (siegel_coordinate_family j)).support),
      (m : Fin 2 →₀ ℕ) = Finsupp.single 0 (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).natDegree ∧ p = X ⟨siegel_coordinate_family j, m⟩ - 1} ∪
  {p | ∃ m : Fin 2 →₀ ℕ, p =
      (∏ j, universal_relation_poly MapComplexityBound (.inr j) - map (Int.castRingHom (MvPolynomial (RelationTerm MapComplexityBound) ℤ)) Ψ).coeff m}

def isi_100 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  ∑ m ∈ Q.support, ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs

def bivariate_polynomial_size {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  Q.support.sup fun m => (Q.coeff m).totalDegree

def prime_measure_value (n : ℕ) : ℕ := 3 * scale_dominates_zero n * degree_expression_le_exp n

def rank_bound (n M : ℕ) : ℕ := 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1)

theorem frame_degree_pos {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} {c : Fin 4 → Fin 3 → ℤ} {k : Type}
    [Field k] {s : Fin 4 → k} {b x y : k} (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x y) : 1 ≤ n := by
  by_contra hn
  have h0 : Ψ.totalDegree = 0 := by have := h.size.1.1; omega
  have hirr := h.minimal_relation_of_independent_eval
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, map_C] at hirr
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with hq | hq
  · rw [hq, C_0] at hirr; exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem card_support_le_of_homogeneous {k : Type} [CommSemiring k] (P : MvPolynomial (Fin 2) k) :
    P.support.card ≤ (P.totalDegree + 1) ^ 2 := by
  have hsub : P.support ⊆
      ((Finset.range (P.totalDegree + 1)) ×ˢ (Finset.range (P.totalDegree + 1))).image
      (fun x => Finsupp.single 0 x.1 + Finsupp.single 1 x.2) := by
    intro m hm
    have hd := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(m 0, m 1), ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i <;> simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]; ring

theorem exists_bounded_coeffs_of_mem_span {k : Type} [Field k] (Ψ P : MvPolynomial (Fin 2) k) (h : Ψ ∣ P) :
    ∃ C, P = Ψ * C ∧ C.totalDegree ≤ P.totalDegree := by
  obtain ⟨C, rfl⟩ := h
  by_cases hΨ : Ψ = 0
  · exact ⟨0, by simp [hΨ], by simp⟩
  by_cases hC : C = 0
  · exact ⟨0, by simp [hC], by simp⟩
  exact ⟨C, rfl, by rw [totalDegree_mul_of_isDomain hΨ hC]; omega⟩

theorem polynomial_condition_mono_2 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {k : Type} [Field k] {D : MvPolynomial (Fin 2) k} {Q Q' : k → Prop}
    {P : polynomial_family_space n → MvPolynomial (Fin 2) k}
    (h : plane_model_polynomial_family_conditions n c f k D Q P) (hQ : ∀ q, Q q → Q' q) : plane_model_polynomial_family_conditions n c f k D Q' P :=
  ⟨fun s => ⟨(h.1 s).1, fun m => hQ _ ((h.1 s).2 m)⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem map_plane_model_polynomial (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k k' : Type) [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : polynomial_family_space n → MvPolynomial (Fin 2) k) (e : MonicPlaneModel) :
    map φ (plane_model_polynomial n c f k P e) = plane_model_polynomial n c f k' (fun s => map φ (P s)) e := by
  have hF : map φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k') f := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    simp [zsmul_eq_mul]
  rcases e with w | t | ⟨i, a, t⟩
  · simp [plane_model_polynomial, hF, map_sum]
  · fin_cases t <;> simp [plane_model_polynomial, hF, map_sum]
  · fin_cases t <;> simp [plane_model_polynomial, hF, polynomial_expression_bound_map_of_monomials] <;> split_ifs <;> simp [hF]


theorem support_aeval_first_variable {k : Type} [CommRing k] (p : Polynomial k) :
    ∀ m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p).support, m 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | monomial i a =>
    intro m hm
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
      mul_one] at hm
    have := support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    simp [this]

theorem specialize_aeval_first_variable {k : Type} [CommRing k] (p : Polynomial k) :
    univariate_specialization_1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p) = p := by
  unfold univariate_specialization_1
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp

theorem exists_certificate_of_operator_bounds (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (h : w_arith.LevelSeven_1.Field.ValuationOperatorBounds n c f D Q) : ∃ P, plane_model_polynomial_family_conditions n c f k D Q P := by
  obtain ⟨π, g, h, A, U, r, E, hW, hE, hA, hU, exists_weighted_homogeneous_monic_relation, hr, h_arg_7385, h1, h2, h3, h4⟩ := h
  let W : dedekind_prime_index → MvPolynomial (Fin 2) k := Sum.elim ![π, g, h] (fun x => E x.1 x.2.1 x.2.2)
  have h_loc_295 : ∀ w, w_arith.LevelSeven_1.Field.tensor_valuation_set n f D Q (W w) := by
    rintro (t | ⟨i, a, j⟩)
    · fin_cases t
      · exact hW π (by simp)
      · exact hW g (by simp)
      · exact hW h (by simp)
    · exact hE i a j
  have hWW' : ∀ w, ∃ r : Fin n → Polynomial k,
      (∀ j, AffineRelationSystem n k Q (Polynomial.aeval (X 0) (r j))) ∧ D ∣
        W w ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * W w ^ (j : ℕ) *
          (up f k ^ (2 * n ^ 2)) ^ (n - j) := fun w => (h_loc_295 w).2
  choose rr h_arg_11969 h_arg_6742 using hWW'
  let P : polynomial_family_space n → MvPolynomial (Fin 2) k := Sum.elim W
    (Sum.elim (fun x => Polynomial.aeval (X 0) (rr x.1 x.2)) ![A, U, Polynomial.aeval (X 0) r])
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | x | t)
    · exact (h_loc_295 w).1
    · exact h_arg_11969 x.1 x.2
    · fin_cases t
      · exact hA
      · exact hU
      · exact h_arg_7385
  · rintro (w | x | t) hs m hm
    · exact hs.elim
    · exact support_aeval_first_variable _ m hm
    · have ht : t = 2 := hs
      subst ht
      exact support_aeval_first_variable r m hm
  · show (univariate_specialization_1 (Polynomial.aeval (X 0) r)).Monic
    rw [specialize_aeval_first_variable]
    exact hr
  · exact exists_weighted_homogeneous_monic_relation
  · rintro (w | t | ⟨i, a, t⟩)
    · exact h_arg_6742 w
    · fin_cases t
      · exact h1
      · exact h2
      · exact h3
    · fin_cases t
      · by_cases ha : a = 0
        · simp [plane_model_polynomial, ha]
        · simpa [plane_model_polynomial, ha, P, W, up] using ((h4 i a).1 ha).1
      · by_cases ha : a = 0
        · simp [plane_model_polynomial, ha]
        · simpa [plane_model_polynomial, ha, P, W, up] using ((h4 i a).1 ha).2
      · exact (h4 i a).2

theorem aeval_univariate_specialization {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) : Polynomial.aeval (X 0) (univariate_specialization_1 P) = P := by
  have hc : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).comp
      (aeval ![Polynomial.X, 0] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) =
      aeval ![X 0, 0] := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1 : Polynomial.aeval (X 0) (univariate_specialization_1 P) = aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P := by
    rw [univariate_specialization_1, ← hc]; rfl
  rw [h1]
  calc aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P
        = aeval ![X 0, 0] (∑ m ∈ P.support, monomial m (P.coeff m)) := by
        rw [← P.as_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two, hP m hm]
        simp [algebraMap_eq]
    _ = P := P.as_sum.symm

theorem operator_bounds_of_certificate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (P : polynomial_family_space n → MvPolynomial (Fin 2) k)
    (h : plane_model_polynomial_family_conditions n c f k D Q P) : w_arith.LevelSeven_1.Field.ValuationOperatorBounds n c f D Q := by
  obtain ⟨h_loc_852, h_loc_14801, h_loc_20617, h_loc_12608, int_109⟩ := h
  have h_loc_4363 : ∀ w j, Polynomial.aeval (X 0) (univariate_specialization_1 (P (.inr (.inl (w, j))))) =
      P (.inr (.inl (w, j))) := fun w j => aeval_univariate_specialization _ (h_loc_14801 _ (by simp [polynomial_family_middle_or_right_two]))
  have h_loc_5021 : Polynomial.aeval (X 0) (univariate_specialization_1 (P (.inr (.inr 2)))) = P (.inr (.inr 2)) :=
    aeval_univariate_specialization _ (h_loc_14801 _ (by simp [polynomial_family_middle_or_right_two]))
  have hW : ∀ w : dedekind_prime_index, w_arith.LevelSeven_1.Field.tensor_valuation_set n f D Q (P (.inl w)) := by
    intro w
    refine ⟨h_loc_852 _, fun j => univariate_specialization_1 (P (.inr (.inl (w, j)))), fun j => ?_, ?_⟩
    · rw [h_loc_4363]; exact h_loc_852 _
    · have := int_109 (.inl w)
      simp only [plane_model_polynomial, Sum.elim_inl] at this
      simp only [h_loc_4363, up]
      exact this
  refine ⟨P (.inl (.inl 0)), P (.inl (.inl 1)), P (.inl (.inl 2)), P (.inr (.inr 0)),
    P (.inr (.inr 1)), univariate_specialization_1 (P (.inr (.inr 2))), fun i a j => P (.inl (.inr (i, a, j))), ?_⟩
  dsimp only
  refine ⟨?_, fun i a j => hW _, h_loc_852 _, h_loc_852 _, h_loc_12608, h_loc_20617, ?_, ?_, ?_, ?_, ?_⟩
  · intro subset_polynomial hPp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPp
    rcases hPp with rfl | rfl | rfl <;> exact hW _
  · rw [h_loc_5021]; exact h_loc_852 _
  · have := int_109 (.inr (.inl 0)); simpa [plane_model_polynomial, h_loc_5021, up] using this
  · have := int_109 (.inr (.inl 1)); simpa [plane_model_polynomial, up] using this
  · have := int_109 (.inr (.inl 2)); simpa [plane_model_polynomial, up] using this
  · intro i a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · have := int_109 (.inr (.inr (i, a, 0))); simpa [plane_model_polynomial, ha, up] using this
    · have := int_109 (.inr (.inr (i, a, 1))); simpa [plane_model_polynomial, ha, up] using this
    · have := int_109 (.inr (.inr (i, a, 2))); simpa [plane_model_polynomial, up] using this

theorem total_degree_add_le_common {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem total_degree_sub_le_1 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem total_degree_mul_le_add_2 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem total_degree_pow_le_2 {k : Type} [CommRing k] {p : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (m : ℕ) : (p ^ m).totalDegree ≤ m * a :=
  (totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)

theorem bivariate_total_degree_var_le_one {k : Type} [CommRing k] (s : Fin 2) :
    (X s : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  show (monomial (Finsupp.single s 1) (1 : k)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem total_degree_int_cast_2 {k : Type} [CommRing k] (z : ℤ) :
    ((z : MvPolynomial (Fin 2) k)).totalDegree = 0 := by
  rw [← map_intCast (C : k →+* MvPolynomial (Fin 2) k) z, totalDegree_C]

theorem total_degree_aeval_le_nat_degree {k : Type} [CommRing k] (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [zsmul_eq_mul]
  refine (total_degree_mul_le_add_2 (total_degree_int_cast_2 (k := k) (f.coeff i)).le
    (total_degree_pow_le_2 (bivariate_total_degree_var_le_one (k := k) 0) i)).trans ?_
  have := Finset.mem_range.mp hi
  omega

theorem linear_generator_total_degree_le {k : Type} [CommRing k] (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  unfold polynomial_expression_bound_map_of_monomials
  refine total_degree_add_le_common (total_degree_add_le_common ?_ ?_) ?_
  · rw [mul_one, total_degree_int_cast_2]; omega
  · exact (total_degree_mul_le_add_2 (total_degree_int_cast_2 (k := k) _).le (bivariate_total_degree_var_le_one 0)).trans (by omega)
  · exact (total_degree_mul_le_add_2 (total_degree_int_cast_2 (k := k) _).le (bivariate_total_degree_var_le_one 1)).trans (by omega)

theorem plane_model_degree_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : polynomial_family_space n → MvPolynomial (Fin 2) k) (hP : ∀ s, (P s).totalDegree ≤ degree_expression_le_exp n)
    (hf : f.natDegree ≤ 6 * n ^ 2) (hn : 1 ≤ n) (e : MonicPlaneModel) :
    (plane_model_polynomial n c f k P e).totalDegree ≤ prime_measure_value n := by
  have h4 : 12 * n ^ 4 ≤ degree_expression_le_exp n := by
    have h_loc_5405 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
    have h_loc_24725 : (9 : ℕ) ^ 2 ≤ 9 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    unfold degree_expression_le_exp
    rw [mul_pow]
    nlinarith
  have hN : n + 14 ≤ scale_dominates_zero n := by unfold scale_dominates_zero; nlinarith
  have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  unfold prime_measure_value
  set d := degree_expression_le_exp n
  have exists_normalized_moment_derivative : 1 ≤ d := by nlinarith [Nat.one_le_pow 4 n hn]
  have hF : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ d :=
    (total_degree_aeval_le_nat_degree f).trans (by nlinarith)
  have hφ : ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) ^ (2 * n ^ 2)).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by
      have := total_degree_aeval_le_nat_degree (k := k) f
      calc 2 * n ^ 2 * _ ≤ 2 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ (this.trans hf)
        _ = 12 * n ^ 4 := by ring
        _ ≤ d := h4)
  have hl : ∀ i, (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ d :=
    fun i => (linear_generator_total_degree_le c i).trans exists_normalized_moment_derivative
  have h_loc_1758 : scale_dominates_zero n * d ≤ 3 * scale_dominates_zero n * d := by nlinarith
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [plane_model_polynomial, Sum.elim_inl]
    refine total_degree_add_le_common ((total_degree_pow_le_2 (hP _) n).trans (by nlinarith)) ?_
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (total_degree_mul_le_add_2 (total_degree_mul_le_add_2 (hP _) (total_degree_pow_le_2 (hP _) _))
      (total_degree_pow_le_2 hφ _)).trans ?_
    have hj : (j : ℕ) + (n - (j : ℕ)) = n := by have := j.2; omega
    calc d + (j : ℕ) * d + (n - (j : ℕ)) * d = d + ((j : ℕ) + (n - (j : ℕ))) * d := by ring
      _ = d + n * d := by rw [hj]
      _ ≤ 3 * scale_dominates_zero n * d := by nlinarith
  · fin_cases t <;> simp only [plane_model_polynomial, Sum.elim_inr, Sum.elim_inl] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (total_degree_sub_le_1 (total_degree_mul_le_add_2 (hP _) (hP _)) ((hP _).trans (by omega))).trans
        (by nlinarith)
    · have h1 := total_degree_mul_le_add_2 (total_degree_mul_le_add_2 hF (hP (.inl (.inl 1))))
        (total_degree_pow_le_2 hφ (n - 1))
      have h2 : (n - 1) * d + d = n * d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      refine (total_degree_sub_le_1 ((total_degree_pow_le_2 (hP _) n).trans (Nat.le_add_right _ d))
        (h1.trans (by omega))).trans (by nlinarith)
    · refine total_degree_sub_le_1 (total_degree_sub_le_1 ?_ (hφ.trans (by nlinarith)))
        ((total_degree_mul_le_add_2 hF (hP _)).trans (by nlinarith))
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (hP _).trans (by nlinarith)))
  · have hm : scale_dominates_zero n / encard_ge_of_short_vector a ≤ scale_dominates_zero n := Nat.div_le_self _ _
    have hm' : scale_dominates_zero n / encard_ge_of_short_vector a * d ≤ scale_dominates_zero n * d := Nat.mul_le_mul_right _ hm
    have ha : (a : ℕ) ≤ 6 := by have := a.2; omega
    have ha' : (a : ℕ) * d ≤ 6 * d := Nat.mul_le_mul_right _ ha
    fin_cases t <;> simp only [plane_model_polynomial, Sum.elim_inr] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      try split_ifs
    · rw [totalDegree_zero]; omega
    · refine total_degree_sub_le_1 (total_degree_sub_le_1 ?_ ?_) ?_
      · exact (total_degree_mul_le_add_2 (total_degree_mul_le_add_2 (hP _) (hl _)) hφ).trans (by nlinarith)
      · exact (total_degree_mul_le_add_2 (hP _) (hP _)).trans (by nlinarith)
      · exact (total_degree_mul_le_add_2 (total_degree_mul_le_add_2 hF (hP _)) hφ).trans (by nlinarith)
    · rw [totalDegree_zero]; omega
    · refine total_degree_sub_le_1 ?_ ?_
      · exact (total_degree_mul_le_add_2 (hP _) (total_degree_pow_le_2 (hP _) _)).trans (by nlinarith)
      · refine (total_degree_mul_le_add_2 (total_degree_add_le_common (a := 8 * d) ?_ ?_) (total_degree_pow_le_2 hφ _)).trans
          (by nlinarith)
        · exact (total_degree_mul_le_add_2 (hl _) (hP _)).trans (by omega)
        · exact (total_degree_mul_le_add_2 (total_degree_pow_le_2 hF 7) (hP _)).trans (by omega)
    · refine total_degree_sub_le_1 ?_ ?_
      · refine (total_degree_mul_le_add_2 (total_degree_sub_le_1 (a := scale_dominates_zero n * d + d) ?_ ?_)
          (total_degree_pow_le_2 hφ _)).trans (by nlinarith)
        · exact (total_degree_mul_le_add_2 (hP _) (hP _)).trans (by nlinarith)
        · exact total_degree_mul_le_add_2 (total_degree_pow_le_2 hF _) (hP _)
      · exact (total_degree_mul_le_add_2 (total_degree_pow_le_2 (hP _) _) (hP _)).trans (by nlinarith)

theorem sum_coeff_eq_sum_of_support_subset {τ R : Type} [CommRing R] (N : R → ℕ) (lie_103 : N 0 = 0)
    (p : MvPolynomial τ R) (s : Finset (τ →₀ ℕ)) (hs : p.support ⊆ s) :
    ∑ m ∈ p.support, N (p.coeff m) = ∑ m ∈ s, N (p.coeff m) := by
  apply Finset.sum_subset hs
  intro m _ hm
  rw [notMem_support_iff.mp hm, lie_103]

theorem coeff_sum_add_le {τ R : Type} [CommRing R] (N : R → ℕ) (lie_103 : N 0 = 0)
    (log_height_add_le_of_finrank_le : ∀ a b, N (a + b) ≤ N a + N b) (p q : MvPolynomial τ R) :
    ∑ m ∈ (p + q).support, N ((p + q).coeff m) ≤
      ∑ m ∈ p.support, N (p.coeff m) + ∑ m ∈ q.support, N (q.coeff m) := by
  rw [sum_coeff_eq_sum_of_support_subset N lie_103 (p + q) _ support_add,
    sum_coeff_eq_sum_of_support_subset N lie_103 p (p.support ∪ q.support) Finset.subset_union_left,
    sum_coeff_eq_sum_of_support_subset N lie_103 q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact log_height_add_le_of_finrank_le _ _

theorem coeff_norm_sum_neg_1 {τ R : Type} [CommRing R] (N : R → ℕ) (hneg : ∀ a, N (-a) = N a)
    (p : MvPolynomial τ R) :
    ∑ m ∈ (-p).support, N ((-p).coeff m) = ∑ m ∈ p.support, N (p.coeff m) := by
  rw [support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, hneg]

theorem coeff_sum_monomial_mul_le {τ R : Type} [CommRing R] (N : R → ℕ) (lie_103 : N 0 = 0)
    (hmul : ∀ a b, N (a * b) ≤ N a * N b) (i : τ →₀ ℕ) (c : R) (q : MvPolynomial τ R) :
    ∑ m ∈ (monomial i c * q).support, N ((monomial i c * q).coeff m) ≤
      N c * ∑ m ∈ q.support, N (q.coeff m) := by
  have hs : (monomial i c * q).support ⊆ q.support.image (fun j => i + j) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with h
    · rw [Finset.mem_image]
      refine ⟨m - i, ?_, add_tsub_cancel_of_le h⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hm
      exact hm rfl
    · exact absurd rfl hm
  rw [sum_coeff_eq_sum_of_support_subset N lie_103 _ _ hs,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_monomial_mul]; exact hmul _ _

theorem coeff_norm_sum_mul_le {τ R : Type} [CommRing R] (N : R → ℕ) (lie_103 : N 0 = 0)
    (log_height_add_le_of_finrank_le : ∀ a b, N (a + b) ≤ N a + N b) (hmul : ∀ a b, N (a * b) ≤ N a * N b)
    (p q : MvPolynomial τ R) :
    ∑ m ∈ (p * q).support, N ((p * q).coeff m) ≤
      (∑ m ∈ p.support, N (p.coeff m)) * ∑ m ∈ q.support, N (q.coeff m) := by
  have hsum := Finset.le_sum_of_subadditive (fun r : MvPolynomial τ R =>
      ∑ m ∈ r.support, N (r.coeff m)) (by simp) (coeff_sum_add_le N lie_103 log_height_add_le_of_finrank_le) p.support
    (fun i => monomial i (p.coeff i) * q)
  have hp : p * q = ∑ i ∈ p.support, monomial i (p.coeff i) * q := by
    conv_lhs => rw [as_sum p]
    rw [Finset.sum_mul]
  rw [hp]
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => coeff_sum_monomial_mul_le N lie_103 hmul i _ q

theorem coeff_degree_le_bivariate_size {σ : Type} (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) : (P.coeff m).totalDegree ≤ bivariate_polynomial_size P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).totalDegree) hm
  · rw [notMem_support_iff.mp hm, totalDegree_zero]
    exact Nat.zero_le _

theorem bivariate_add_bounds {σ : Type} (P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) :
    isi_100 (P + Q) ≤ isi_100 P + isi_100 Q ∧ isi_100 (P * Q) ≤ isi_100 P * isi_100 Q ∧ isi_100 (-P) = isi_100 P ∧
      bivariate_polynomial_size (P + Q) ≤ max (bivariate_polynomial_size P) (bivariate_polynomial_size Q) ∧ bivariate_polynomial_size (P * Q) ≤ bivariate_polynomial_size P + bivariate_polynomial_size Q ∧
        bivariate_polynomial_size (-P) = bivariate_polynomial_size P := by
  have ha : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r + s).support, ((r + s).coeff a).natAbs ≤
      ∑ a ∈ r.support, (r.coeff a).natAbs + ∑ a ∈ s.support, (s.coeff a).natAbs :=
    coeff_sum_add_le Int.natAbs Int.natAbs_zero Int.natAbs_add_le
  have hm : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r * s).support, ((r * s).coeff a).natAbs ≤
      (∑ a ∈ r.support, (r.coeff a).natAbs) * ∑ a ∈ s.support, (s.coeff a).natAbs :=
    coeff_norm_sum_mul_le Int.natAbs Int.natAbs_zero Int.natAbs_add_le
      (fun a b => (Int.natAbs_mul a b).le)
  have h0 : ∑ a ∈ (0 : MvPolynomial σ ℤ).support,
      ((0 : MvPolynomial σ ℤ).coeff a).natAbs = 0 := by
    simp
  refine ⟨coeff_sum_add_le (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      h0 ha P Q,
    coeff_norm_sum_mul_le (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs) h0 ha hm P Q,
    coeff_norm_sum_neg_1 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      (fun r => coeff_norm_sum_neg_1 Int.natAbs Int.natAbs_neg r) P, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    exact (totalDegree_add _ _).trans
      (max_le_max (coeff_degree_le_bivariate_size P m) (coeff_degree_le_bivariate_size Q m))
  · refine Finset.sup_le fun m _ => ?_
    rw [coeff_mul]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans
      (add_le_add (coeff_degree_le_bivariate_size P x.1) (coeff_degree_le_bivariate_size Q x.2)))
  · unfold bivariate_polynomial_size
    rw [support_neg]
    simp only [coeff_neg, totalDegree_neg]

theorem bivariate_size_constant_monomial {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    isi_100 (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ z.natAbs ∧
      bivariate_polynomial_size (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [isi_100, bivariate_polynomial_size]
  · have h_loc_13822 : (C z : MvPolynomial σ ℤ) ≠ 0 := by simpa using hz
    refine ⟨le_of_eq ?_, ?_⟩
    · simp only [isi_100, support_monomial, h_loc_13822, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
      simp only [C_apply, support_monomial, hz, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
    · simp only [bivariate_polynomial_size, support_monomial, h_loc_13822, Finset.sup_singleton, coeff_monomial, ↓reduceIte,
        totalDegree_C]

theorem int_cast_mul_monomial_one {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = monomial m (C z) := by
  rw [← map_intCast (C : MvPolynomial σ ℤ →+* MvPolynomial (Fin 2) (MvPolynomial σ ℤ)),
    ← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id, C_mul_monomial, mul_one]

theorem polynomial_sum_size_eq_zero {σ ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (hg : ∀ i ∈ s, bivariate_polynomial_size (g i) = 0) :
    isi_100 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, isi_100 (g i) ∧ bivariate_polynomial_size (∑ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [isi_100, bivariate_polynomial_size]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hD := bivariate_add_bounds (g a) (∑ i ∈ s, g i)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨hD.1.trans (Nat.add_le_add_left ih'.1 _), Nat.le_zero.mp ?_⟩
    calc bivariate_polynomial_size (g a + ∑ i ∈ s, g i) ≤ max (bivariate_polynomial_size (g a)) (bivariate_polynomial_size (∑ i ∈ s, g i)) := hD.2.2.2.1
      _ = 0 := by rw [hga, ih'.2]; rfl

theorem size_aeval_first_variable (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (σ : Type)
    (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n) (hf1 : f.natDegree ≤ 6 * n ^ 2)
    (hf2 : ∀ i, |f.coeff i| ≤ (exponential_growth_index n : ℤ)) :
    isi_100 (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
            (6 * n ^ 2 + 1) * exponential_growth_index n ∧
      bivariate_polynomial_size (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
      (∀ i, isi_100 (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 3 * 2 ^ n ∧
        bivariate_polynomial_size (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0) ∧
      ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
        isi_100 (P ^ k) ≤ isi_100 P ^ k ∧ bivariate_polynomial_size (P ^ k) ≤ k * bivariate_polynomial_size P := by
  have ten_101 : ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
      isi_100 (P ^ k) ≤ isi_100 P ^ k ∧ bivariate_polynomial_size (P ^ k) ≤ k * bivariate_polynomial_size P := by
    intro P k
    induction k with
    | zero =>
      have h1 := bivariate_size_constant_monomial (σ := σ) 0 1
      rw [← C_apply, map_one] at h1
      simp only [pow_zero, zero_mul]
      exact ⟨by simpa using h1.1, h1.2.le⟩
    | succ k ih =>
      have hD := bivariate_add_bounds (P ^ k) P
      rw [pow_succ, pow_succ]
      refine ⟨hD.2.1.trans (Nat.mul_le_mul_right _ ih.1), hD.2.2.2.2.1.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ih.2 _
  have h_loc_5629 : ∀ (z : ℤ) (m : Fin 2 →₀ ℕ),
      isi_100 ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) ≤ z.natAbs ∧
        bivariate_polynomial_size ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = 0 := by
    intro z m
    rw [int_cast_mul_monomial_one]
    exact bivariate_size_constant_monomial m z
  refine ⟨?_, ?_, ?_, ten_101⟩
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    have hs := polynomial_sum_size_eq_zero (Finset.range (f.natDegree + 1))
      (fun i => ((f.coeff i : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (Finsupp.single 0 i) 1) (fun i _ => (h_loc_5629 _ _).2)
    refine hs.1.trans ?_
    calc ∑ i ∈ Finset.range (f.natDegree + 1), isi_100 (((f.coeff i : ℤ) :
          MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial (Finsupp.single 0 i) 1)
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), exponential_growth_index n := by
          refine Finset.sum_le_sum fun i _ => (h_loc_5629 _ _).1.trans ?_
          have h3 : ((f.coeff i).natAbs : ℤ) ≤ (exponential_growth_index n : ℤ) := by
            rw [Int.natCast_natAbs]; exact hf2 i
          exact_mod_cast h3
      _ = (f.natDegree + 1) * exponential_growth_index n := by simp
      _ ≤ (6 * n ^ 2 + 1) * exponential_growth_index n := Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    exact (polynomial_sum_size_eq_zero _ _ (fun i _ => (h_loc_5629 _ _).2)).2
  · intro i
    have e : (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) =
        ∑ j : Fin 3, ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1 := by
      simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_three, X, ← C_apply]
    rw [e]
    have hs := polynomial_sum_size_eq_zero (Finset.univ : Finset (Fin 3))
      (fun j => ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1) (fun j _ => (h_loc_5629 _ _).2)
    refine ⟨hs.1.trans ?_, hs.2⟩
    calc ∑ j : Fin 3, isi_100 (((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1)
        ≤ ∑ _j : Fin 3, 2 ^ n := Finset.sum_le_sum fun j _ => (h_loc_5629 _ _).1.trans (hc i j)
      _ = 3 * 2 ^ n := by simp

theorem binary_product_bounds {σ : Type} {Y j j' d d' : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : isi_100 P ≤ Y ^ j ∧ bivariate_polynomial_size P ≤ d) (hQ : isi_100 Q ≤ Y ^ j' ∧ bivariate_polynomial_size Q ≤ d') :
    isi_100 (P * Q) ≤ Y ^ (j + j') ∧ bivariate_polynomial_size (P * Q) ≤ d + d' := by
  obtain ⟨-, h2, -, -, h5, -⟩ := bivariate_add_bounds P Q
  refine ⟨h2.trans ?_, h5.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.1 hQ.1

theorem bivariate_power_bounds {σ : Type} {Y j d : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} (k : ℕ)
    (ten_101 : isi_100 (P ^ k) ≤ isi_100 P ^ k ∧ bivariate_polynomial_size (P ^ k) ≤ k * bivariate_polynomial_size P)
    (hP : isi_100 P ≤ Y ^ j ∧ bivariate_polynomial_size P ≤ d) : isi_100 (P ^ k) ≤ Y ^ (k * j) ∧ bivariate_polynomial_size (P ^ k) ≤ k * d := by
  refine ⟨ten_101.1.trans ?_, ten_101.2.trans (Nat.mul_le_mul_left k hP.2)⟩
  rw [Nat.mul_comm k j, pow_mul]
  exact Nat.pow_le_pow_left hP.1 k

theorem bivariate_size_bounds_mono {σ : Type} {Y j d D V : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hY : 1 ≤ Y) (hP : isi_100 P ≤ Y ^ j ∧ bivariate_polynomial_size P ≤ d) (hj : j ≤ D) (hd : d ≤ V) :
    isi_100 P ≤ 1 * Y ^ D ∧ bivariate_polynomial_size P ≤ V :=
  ⟨by rw [one_mul]; exact hP.1.trans (Nat.pow_le_pow_right hY hj), hP.2.trans hd⟩

theorem bivariate_add_bounds_1 {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : isi_100 P ≤ a * Z ∧ bivariate_polynomial_size P ≤ V) (hQ : isi_100 Q ≤ b * Z ∧ bivariate_polynomial_size Q ≤ V) :
    isi_100 (P + Q) ≤ (a + b) * Z ∧ bivariate_polynomial_size (P + Q) ≤ V := by
  obtain ⟨h1, -, -, h4, -, -⟩ := bivariate_add_bounds P Q
  refine ⟨h1.trans ?_, h4.trans (max_le hP.2 hQ.2)⟩
  rw [add_mul]
  exact Nat.add_le_add hP.1 hQ.1

theorem bivariate_difference_bounds {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : isi_100 P ≤ a * Z ∧ bivariate_polynomial_size P ≤ V) (hQ : isi_100 Q ≤ b * Z ∧ bivariate_polynomial_size Q ≤ V) :
    isi_100 (P - Q) ≤ (a + b) * Z ∧ bivariate_polynomial_size (P - Q) ≤ V := by
  obtain ⟨-, -, h3, -, -, abv_100⟩ := bivariate_add_bounds Q Q
  rw [sub_eq_add_neg]
  exact bivariate_add_bounds_1 hP ⟨by rw [h3]; exact hQ.1, by rw [abv_100]; exact hQ.2⟩

theorem polynomial_sum_bounds {σ ι : Type} {Z V a : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (h : ∀ i ∈ s, isi_100 (g i) ≤ a * Z ∧ bivariate_polynomial_size (g i) ≤ V) :
    isi_100 (∑ i ∈ s, g i) ≤ (s.card * a) * Z ∧ bivariate_polynomial_size (∑ i ∈ s, g i) ≤ V := by
  induction s using Finset.induction_on with
  | empty => simp [isi_100, bivariate_polynomial_size]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm,
      Nat.one_mul]
    exact bivariate_add_bounds_1 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem polynomial_bounds_mono_1 {σ : Type} {Z V a b : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : isi_100 P ≤ a * Z ∧ bivariate_polynomial_size P ≤ V) (hab : a ≤ b) : isi_100 P ≤ b * Z ∧ bivariate_polynomial_size P ≤ V :=
  ⟨hP.1.trans (Nat.mul_le_mul_right Z hab), hP.2⟩

theorem scale_expression_le_degree_bound (n : ℕ) (hn : 1 ≤ n) : scale_dominates_zero n + 2 + scale_dominates_zero n * (2 * n ^ 2) ≤ degree_expression_le_exp n := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h5 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have abv_100 : degree_expression_le_exp n = 4782969 * n ^ 7 := by unfold degree_expression_le_exp; ring
  have h7 : scale_dominates_zero n ≤ 252 * n ^ 2 := by unfold scale_dominates_zero; nlinarith
  have h_loc_9582 : scale_dominates_zero n * (2 * n ^ 2 + 1) ≤ 252 * n ^ 2 * (3 * n ^ 2) :=
    Nat.mul_le_mul h7 (by omega)
  rw [abv_100]
  nlinarith

theorem bivariate_substitution_size_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {σ : Type}
    (T : polynomial_family_space n → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (M : ℕ) (hM : 1 ≤ M)
    (hT : ∀ s, isi_100 (T s) ≤ M ∧ bivariate_polynomial_size (T s) ≤ 1) (hn : 1 ≤ n) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (exponential_growth_index n : ℤ)) (e : MonicPlaneModel) :
    isi_100 (plane_model_polynomial n c f _ T e) ≤ (n + 90) * rank_bound n M ^ degree_expression_le_exp n ∧ bivariate_polynomial_size (plane_model_polynomial n c f _ T e) ≤ scale_dominates_zero n + 1 := by
  obtain ⟨hF, hF0, coefficient_linear_map_3, ten_101⟩ := size_aeval_first_variable n c f σ hc hf1 hf2
  have h_loc_21456 : rank_bound n M = 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1) := rfl
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h_le_1457 : M ≤ rank_bound n M := by
    rw [h_loc_21456, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1) =
      M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1)) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_6454 : 1 ≤ rank_bound n M := hM.trans h_le_1457
  have h_loc_23447 : (6 * n ^ 2 + 1) * exponential_growth_index n ≤ rank_bound n M := by
    rw [h_loc_21456, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1) =
      (6 * n ^ 2 + 1) * (exponential_growth_index n + 1) * (4 * M * 2 ^ n) by ring]
    calc (6 * n ^ 2 + 1) * exponential_growth_index n ≤ (6 * n ^ 2 + 1) * (exponential_growth_index n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_928 : 3 * 2 ^ n ≤ rank_bound n M := by
    rw [h_loc_21456, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1) =
      4 * 2 ^ n * (M * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1)) by ring]
    calc 3 * 2 ^ n ≤ 4 * 2 ^ n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 : n ≤ scale_dominates_zero n := by unfold scale_dominates_zero; nlinarith
  have polynomial_data_11 : 7 ≤ scale_dominates_zero n := by unfold scale_dominates_zero; nlinarith
  have h_loc_9999 := scale_expression_le_degree_bound n hn
  set F : MvPolynomial (Fin 2) (MvPolynomial σ ℤ) := Polynomial.aeval (X 0) f with h_loc_13165
  have derivation_pairing : ∀ s, isi_100 (T s) ≤ rank_bound n M ^ 1 ∧ bivariate_polynomial_size (T s) ≤ 1 :=
    fun s => ⟨by rw [pow_one]; exact (hT s).1.trans h_le_1457, (hT s).2⟩
  have bind_map_algebra_map : isi_100 F ≤ rank_bound n M ^ 1 ∧ bivariate_polynomial_size F ≤ 0 := ⟨by rw [pow_one]; exact hF.trans h_loc_23447, hF0.le⟩
  have bL : ∀ i, isi_100 (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
      rank_bound n M ^ 1 ∧ bivariate_polynomial_size (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 0 :=
    fun i => ⟨by rw [pow_one]; exact (coefficient_linear_map_3 i).1.trans h_le_928, (coefficient_linear_map_3 i).2.le⟩
  have h_le_2240 : ∀ k ≤ scale_dominates_zero n, isi_100 ((F ^ (2 * n ^ 2)) ^ k) ≤ rank_bound n M ^ (scale_dominates_zero n * (2 * n ^ 2)) ∧
      bivariate_polynomial_size ((F ^ (2 * n ^ 2)) ^ k) ≤ 0 := by
    intro k hk
    have h := bivariate_power_bounds k (ten_101 _ _) (bivariate_power_bounds (2 * n ^ 2) (ten_101 _ _) bind_map_algebra_map)
    refine ⟨h.1.trans (Nat.pow_le_pow_right h_le_6454 ?_), by simpa using h.2⟩
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ hk
  have h_le_779 : isi_100 (F ^ (2 * n ^ 2)) ≤ rank_bound n M ^ (scale_dominates_zero n * (2 * n ^ 2)) ∧
      bivariate_polynomial_size (F ^ (2 * n ^ 2)) ≤ 0 := by
    simpa using h_le_2240 1 (by omega)
  generalize scale_dominates_zero n * (2 * n ^ 2) = C at h_le_2240 h_le_779 h_loc_9999
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [plane_model_polynomial, Sum.elim_inl]
    refine polynomial_bounds_mono_1 (bivariate_add_bounds_1
      (bivariate_size_bounds_mono h_le_6454 (bivariate_power_bounds n (ten_101 _ _) (derivation_pairing _)) (by omega) (by omega))
      (polynomial_sum_bounds _ _ fun j _ => bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds (derivation_pairing _)
        (bivariate_power_bounds j (ten_101 _ _) (derivation_pairing _))) (h_le_2240 (n - j) (by omega))) ?_ ?_)) ?_
    · have := j.isLt; omega
    · have := j.isLt; omega
    · simp; omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        isi_100 P ≤ b * rank_bound n M ^ degree_expression_le_exp n ∧ bivariate_polynomial_size P ≤ scale_dominates_zero n + 1 → b ≤ n + 90 →
        isi_100 P ≤ (n + 90) * rank_bound n M ^ degree_expression_le_exp n ∧ bivariate_polynomial_size P ≤ scale_dominates_zero n + 1 := fun h hb => polynomial_bounds_mono_1 h hb
    fin_cases t <;>
      simp only [plane_model_polynomial, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact hS (bivariate_difference_bounds (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (derivation_pairing _) (derivation_pairing _)) (by omega)
        (by omega)) (bivariate_size_bounds_mono h_le_6454 (derivation_pairing _) (by omega) (by omega))) (by omega)
    · exact hS (bivariate_difference_bounds
        (bivariate_size_bounds_mono h_le_6454 (bivariate_power_bounds n (ten_101 _ _) (derivation_pairing _)) (by omega) (by omega))
        (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds bind_map_algebra_map (derivation_pairing _)) (h_le_2240 (n - 1) (by omega)))
          (by omega) (by omega))) (by omega)
    · refine hS (bivariate_difference_bounds (bivariate_difference_bounds
        (polynomial_sum_bounds _ _ fun i _ => polynomial_sum_bounds _ _ fun a _ =>
          bivariate_size_bounds_mono h_le_6454 (derivation_pairing _) (by omega) (by omega))
        (bivariate_size_bounds_mono h_le_6454 h_le_779 (by omega) (by omega)))
        (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds bind_map_algebra_map (derivation_pairing _)) (by omega) (by omega))) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        isi_100 P ≤ b * rank_bound n M ^ degree_expression_le_exp n ∧ bivariate_polynomial_size P ≤ scale_dominates_zero n + 1 → b ≤ n + 90 →
        isi_100 P ≤ (n + 90) * rank_bound n M ^ degree_expression_le_exp n ∧ bivariate_polynomial_size P ≤ scale_dominates_zero n + 1 := fun h hb => polynomial_bounds_mono_1 h hb
    have h0 : isi_100 (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
        bivariate_polynomial_size (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by simp [isi_100, bivariate_polynomial_size]
    have ha := a.isLt
    have hq := Nat.div_le_self (scale_dominates_zero n) (encard_ge_of_short_vector a)
    fin_cases t <;>
      simp only [plane_model_polynomial, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · exact hS (bivariate_difference_bounds (bivariate_difference_bounds
          (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds (derivation_pairing _) (bL _)) h_le_779) (by omega)
            (by omega))
          (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (derivation_pairing _) (derivation_pairing _)) (by omega) (by omega)))
          (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds bind_map_algebra_map (derivation_pairing _)) h_le_779) (by omega)
            (by omega))) (by omega)
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · rw [add_mul]
        exact hS (bivariate_difference_bounds
          (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (derivation_pairing _) (bivariate_power_bounds _ (ten_101 _ _) (derivation_pairing _)))
            (by omega) (by omega))
          (bivariate_add_bounds_1
            (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds (bL _) (derivation_pairing _)) (h_le_2240 _ (by omega)))
              (by omega) (by omega))
            (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds (bivariate_power_bounds 7 (ten_101 _ _) bind_map_algebra_map)
              (derivation_pairing _)) (h_le_2240 _ (by omega))) (by omega) (by omega)))) (by omega)
    · rw [sub_mul]
      generalize scale_dominates_zero n / encard_ge_of_short_vector a = q at hq ⊢
      exact hS (bivariate_difference_bounds (bivariate_difference_bounds
        (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds (derivation_pairing _) (derivation_pairing _)) (h_le_2240 q hq)) (by omega)
          (by omega))
        (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (binary_product_bounds (bivariate_power_bounds _ (ten_101 _ _) bind_map_algebra_map)
          (derivation_pairing _)) (h_le_2240 q hq)) (by omega) (by omega)))
        (bivariate_size_bounds_mono h_le_6454 (binary_product_bounds (bivariate_power_bounds q (ten_101 _ _) (derivation_pairing _)) (derivation_pairing _)) (by omega)
          (by omega))) (by omega)

theorem nine_mul_le_sixteen_pow (n : ℕ) : 9 * n ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem prime_measure_succ_le_pow (n : ℕ) (hn : 1 ≤ n) : prime_measure_value n + 1 ≤ (9 * n) ^ 11 := by
  have h7 : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h4 : 3 * scale_dominates_zero n + 1 ≤ (9 * n) ^ 4 := by
    unfold scale_dominates_zero
    have a : n ≤ n ^ 2 := by nlinarith
    have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    have c : 1 ≤ n ^ 2 := by nlinarith
    rw [mul_pow]
    norm_num
    omega
  calc prime_measure_value n + 1 ≤ (3 * scale_dominates_zero n + 1) * (9 * n) ^ 7 := by
        unfold prime_measure_value degree_expression_le_exp
        rw [add_mul, one_mul]
        omega
    _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
    _ = (9 * n) ^ 11 := by rw [← pow_add]

theorem prime_measure_succ_sq_le_exp (n : ℕ) (hn : 1 ≤ n) : (prime_measure_value n + 1) ^ 2 ≤ 2 ^ (88 * n) := by
  calc (prime_measure_value n + 1) ^ 2 ≤ ((9 * n) ^ 11) ^ 2 :=
        Nat.pow_le_pow_left (prime_measure_succ_le_pow n hn) 2
    _ ≤ ((16 ^ n) ^ 11) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (nine_mul_le_sixteen_pow n) 11) 2
    _ = 2 ^ (88 * n) := by
        rw [← pow_mul, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        congr 1
        ring

theorem rank_bound_le_exp (n : ℕ) (hn : 1 ≤ n) : rank_bound n ((prime_measure_value n + 1) ^ 2) ≤ 2 ^ (200 * n ^ 2) := by
  have abv_100 : 6 * n ^ 2 + 1 ≤ 2 ^ (8 * n) := by
    calc 6 * n ^ 2 + 1 ≤ (9 * n) ^ 2 := by nlinarith
      _ ≤ (16 ^ n) ^ 2 := Nat.pow_le_pow_left (nine_mul_le_sixteen_pow n) 2
      _ = 2 ^ (8 * n) := by
          rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          congr 1
          ring
  have hH : exponential_growth_index n + 1 ≤ 2 ^ ((5 * n + 5) ^ 2 + 1) := by
    unfold exponential_growth_index
    have : 1 ≤ 2 ^ (5 * n + 5) ^ 2 := Nat.one_le_two_pow
    rw [pow_succ (2 : ℕ) ((5 * n + 5) ^ 2)]
    omega
  have hE : 2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1) ≤ 200 * n ^ 2 := by nlinarith
  calc rank_bound n ((prime_measure_value n + 1) ^ 2)
        ≤ 2 ^ 2 * 2 ^ (88 * n) * 2 ^ n * 2 ^ (8 * n) * 2 ^ ((5 * n + 5) ^ 2 + 1) := by
          unfold rank_bound
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by norm_num) (prime_measure_succ_sq_le_exp n hn)) le_rfl) abv_100) hH
    _ = 2 ^ (2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1)) := by simp only [pow_add]
    _ ≤ 2 ^ (200 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) hE

theorem rank_exponent_le_degree_fourth (n : ℕ) (hn : 1 ≤ n) : n + 91 + 200 * n ^ 2 * degree_expression_le_exp n ≤ degree_expression_le_exp n ^ 4 := by
  have hq : 1 ≤ degree_expression_le_exp n := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a : n ≤ n ^ 2 := by nlinarith
  have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_loc_15025 : 292 * n ^ 2 ≤ degree_expression_le_exp n := by
    unfold degree_expression_le_exp
    calc 292 * n ^ 2 ≤ 9 ^ 7 * n ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 9 ^ 7 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))
      _ = (9 * n) ^ 7 := by rw [mul_pow]
  have hq3 : 1 ≤ degree_expression_le_exp n ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc n + 91 + 200 * n ^ 2 * degree_expression_le_exp n ≤ 292 * n ^ 2 * degree_expression_le_exp n := by nlinarith
    _ ≤ degree_expression_le_exp n * degree_expression_le_exp n := Nat.mul_le_mul_right _ h_loc_15025
    _ ≤ degree_expression_le_exp n * degree_expression_le_exp n * degree_expression_le_exp n ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    _ = degree_expression_le_exp n ^ 4 := by ring

theorem rank_pow_le_two_pow (n : ℕ) (hn : 1 ≤ n) :
    (n + 91) * rank_bound n ((prime_measure_value n + 1) ^ 2) ^ degree_expression_le_exp n ≤ 2 ^ (degree_expression_le_exp n ^ 4) := by
  calc (n + 91) * rank_bound n ((prime_measure_value n + 1) ^ 2) ^ degree_expression_le_exp n ≤ 2 ^ (n + 91) * (2 ^ (200 * n ^ 2)) ^ degree_expression_le_exp n :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (rank_bound_le_exp n hn) _)
    _ = 2 ^ (n + 91 + 200 * n ^ 2 * degree_expression_le_exp n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (degree_expression_le_exp n ^ 4) := Nat.pow_le_pow_right (by norm_num) (rank_exponent_le_degree_fourth n hn)

theorem rank_pow_le_exp (n : ℕ) (hn : 1 ≤ n) :
    (((n + 91) * rank_bound n ((prime_measure_value n + 1) ^ 2) ^ degree_expression_le_exp n : ℕ) : ℝ) ≤ Real.exp ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (((n + 91) * rank_bound n ((prime_measure_value n + 1) ^ 2) ^ degree_expression_le_exp n : ℕ) : ℝ)
        ≤ ((2 ^ (degree_expression_le_exp n ^ 4) : ℕ) : ℝ) := Nat.cast_le.mpr (rank_pow_le_two_pow n hn)
    _ = (2 : ℝ) ^ (degree_expression_le_exp n ^ 4) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ (degree_expression_le_exp n ^ 4) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) := Real.exp_one_pow _

theorem variable_monomial_size_le_one {σ : Type} (m : Fin 2 →₀ ℕ) (v : σ) :
    isi_100 (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 ∧
      bivariate_polynomial_size (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 := by
  have hX : (X v : MvPolynomial σ ℤ) ≠ 0 := X_ne_zero v
  refine ⟨?_, ?_⟩
  · simp [isi_100, support_monomial, hX, support_X, coeff_X]
  · simp [bivariate_polynomial_size, support_monomial, hX, totalDegree_X]

theorem universal_relation_size_le_one {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    isi_100 (universal_relation_poly MapComplexityBound t) ≤ (MapComplexityBound t).support.card ∧ bivariate_polynomial_size (universal_relation_poly MapComplexityBound t) ≤ 1 := by
  have h0 : isi_100 (0 : MvPolynomial (Fin 2) (MvPolynomial (RelationTerm MapComplexityBound) ℤ)) ≤ 0 := by simp [isi_100]
  unfold universal_relation_poly
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ m : (MapComplexityBound t).support,
            isi_100 (monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩ : MvPolynomial (RelationTerm MapComplexityBound) ℤ)) :=
          Finset.le_sum_of_subadditive isi_100 h0 (fun P Q => (bivariate_add_bounds P Q).1) _ _
      _ ≤ ∑ _m : (MapComplexityBound t).support, 1 := Finset.sum_le_sum fun m _ => (variable_monomial_size_le_one _ _).1
      _ = (MapComplexityBound t).support.card := by simp
  · exact Finset.sum_induction _ (fun Q => bivariate_polynomial_size Q ≤ 1)
      (fun P Q hP hQ => ((bivariate_add_bounds P Q).2.2.2.1).trans (max_le hP hQ)) (by simp [bivariate_polynomial_size])
      (fun m _ => (variable_monomial_size_le_one _ _).2)

theorem map_integer_polynomial_sizes {σ : Type} (Ψ : MvPolynomial (Fin 2) ℤ) :
    isi_100 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) ≤ ∑ a ∈ Ψ.support, (Ψ.coeff a).natAbs ∧
      bivariate_polynomial_size (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) = 0 := by
  have hc : ∀ m, (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).coeff m = C (Ψ.coeff m) := by
    intro m
    rw [coeff_map]
    exact DFunLike.congr_fun (RingHom.ext_int _ _) _
  have combine_arithmetic_bounds : ∀ z : ℤ, ∑ a ∈ (C z : MvPolynomial σ ℤ).support,
      ((C z : MvPolynomial σ ℤ).coeff a).natAbs = z.natAbs := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · rw [support_C, if_neg hz, Finset.sum_singleton, coeff_C, if_pos rfl]
  refine ⟨?_, ?_⟩
  · unfold isi_100
    calc _ = ∑ m ∈ (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).support, (Ψ.coeff m).natAbs :=
          Finset.sum_congr rfl fun m _ => by rw [hc, combine_arithmetic_bounds]
      _ ≤ _ := Finset.sum_le_sum_of_subset (support_map_subset _ _)
  · unfold bivariate_polynomial_size
    exact le_antisymm (Finset.sup_le fun m _ => by rw [hc, totalDegree_C]) (Nat.zero_le _)

theorem coeff_le_bivariate_sizes {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) :
    (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) ≤ isi_100 Q ∧
      (Q.coeff m).totalDegree ≤ bivariate_polynomial_size Q := by
  by_cases hm : m ∈ Q.support
  · refine ⟨?_, Finset.le_sup (f := fun m => (Q.coeff m).totalDegree) hm⟩
    have h1 : (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) =
        ((∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Finset.single_le_sum
      (f := fun m => ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm]

theorem scale_succ_le_degree_bound_pow (n : ℕ) (hn : 1 ≤ n) : scale_dominates_zero n + 1 ≤ degree_expression_le_exp n ^ 4 := by
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : scale_dominates_zero n + 1 ≤ (9 * n) ^ 3 := by
    unfold scale_dominates_zero
    nlinarith
  calc scale_dominates_zero n + 1 ≤ (9 * n) ^ 3 := h1
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = degree_expression_le_exp n ^ 4 := by unfold degree_expression_le_exp; ring


theorem bivariate_prod_size_bounds {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (M : ℕ) (hP : ∀ i, isi_100 (P i) ≤ M ∧ bivariate_polynomial_size (P i) ≤ 1) :
    isi_100 (∏ i ∈ s, P i) ≤ M ^ s.card ∧ bivariate_polynomial_size (∏ i ∈ s, P i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [isi_100]
    · simp [bivariate_polynomial_size]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨((bivariate_add_bounds _ _).2.1).trans ?_, ((bivariate_add_bounds _ _).2.2.2.2.1).trans ?_⟩
    · rw [pow_succ]
      calc isi_100 (P a) * isi_100 (∏ i ∈ s, P i) ≤ M * M ^ s.card := Nat.mul_le_mul (hP a).1 ih.1
        _ = M ^ s.card * M := by ring
    · have := (hP a).2; have := ih.2; omega

theorem siegel_family_size_bound (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (MapComplexityBound : Inv_100 n r → MvPolynomial (Fin 2) ℂ)
    (exists_weighted_homogeneous_monic_relation : ∀ t, (MapComplexityBound t).totalDegree ≤ prime_measure_value n)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : Bounded_1 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (exponential_growth_index n : ℤ)) :
    ∀ p ∈ relation_polynomials_1 n r Ψ c f MapComplexityBound, Sized_1 (degree_expression_le_exp n ^ 4) ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) p := by
  intro p hp
  have hM1 : 1 ≤ (prime_measure_value n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTm : ∀ t, isi_100 (universal_relation_poly MapComplexityBound t) ≤ (prime_measure_value n + 1) ^ 2 ∧ bivariate_polynomial_size (universal_relation_poly MapComplexityBound t) ≤ 1 := fun t =>
    ⟨(universal_relation_size_le_one MapComplexityBound t).1.trans ((card_support_le_of_homogeneous _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (exists_weighted_homogeneous_monic_relation t)) 2)), (universal_relation_size_le_one MapComplexityBound t).2⟩
  have h_le_1990 : 1 ≤ degree_expression_le_exp n ^ 4 := by have := scale_succ_le_degree_bound_pow n hn; omega
  have h_le_5713 : 2 ≤ degree_expression_le_exp n := by
    unfold degree_expression_le_exp
    calc 2 ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_le_8057 : n ≤ degree_expression_le_exp n := by
    unfold degree_expression_le_exp
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  set M := (prime_measure_value n + 1) ^ 2 with h_arg_5284
  set Y := rank_bound n M with h_loc_21456
  have h_le_1457 : M ≤ Y := by
    have h_diff_28 : Y = M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1)) := by
      rw [h_loc_21456]; unfold rank_bound; ring
    rw [h_diff_28]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_6454 : 1 ≤ Y := hM1.trans h_le_1457
  have h_lt_248 : 2 ^ n ≤ Y := by
    have h_diff_28 : Y = 2 ^ n * (4 * M * (6 * n ^ 2 + 1) * (exponential_growth_index n + 1)) := by
      rw [h_loc_21456]; unfold rank_bound; ring
    rw [h_diff_28]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_loc_7458 : Y ≤ Y ^ degree_expression_le_exp n := Nat.le_self_pow (by omega) _
  have h_loc_10984 : M * M ≤ Y ^ degree_expression_le_exp n := by
    calc M * M ≤ Y * Y := Nat.mul_le_mul h_le_1457 h_le_1457
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ degree_expression_le_exp n := Nat.pow_le_pow_right h_le_6454 h_le_5713
  have hfin : ∀ Q : MvPolynomial (Fin 2) (MvPolynomial (RelationTerm MapComplexityBound) ℤ),
      isi_100 Q ≤ (n + 91) * Y ^ degree_expression_le_exp n → bivariate_polynomial_size Q ≤ scale_dominates_zero n + 1 → ∀ m,
        Sized_1 (degree_expression_le_exp n ^ 4) ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) (Q.coeff m) := by
    intro Q h_loc_3705 h_le_3344 m
    obtain ⟨hc1, nor_101⟩ := coeff_le_bivariate_sizes Q m
    refine ⟨nor_101.trans (h_le_3344.trans (scale_succ_le_degree_bound_pow n hn)), hc1.trans ?_⟩
    calc (isi_100 Q : ℝ) ≤ (((n + 91) * Y ^ degree_expression_le_exp n : ℕ) : ℝ) := by exact_mod_cast h_loc_3705
      _ ≤ _ := rank_pow_le_exp n hn
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, rfl⟩
  · obtain ⟨hS1, hS2⟩ := bivariate_substitution_size_bound n c f (fun s => universal_relation_poly MapComplexityBound (.inl (j, .inl s))) _ hM1
      (fun s => hTm _) hn hc hf1 hf2 e
    have hR1 : isi_100 (universal_relation_poly MapComplexityBound (.inr j) * universal_relation_poly MapComplexityBound (.inl (j, .inr e))) ≤ M * M :=
      ((bivariate_add_bounds _ _).2.1).trans (Nat.mul_le_mul (hTm _).1 (hTm _).1)
    have h_le_389 : bivariate_polynomial_size (universal_relation_poly MapComplexityBound (.inr j) * universal_relation_poly MapComplexityBound (.inl (j, .inr e))) ≤ 2 :=
      ((bivariate_add_bounds _ _).2.2.2.2.1).trans
        (by have := (hTm (.inr j)).2; have := (hTm (.inl (j, .inr e))).2; omega)
    generalize universal_relation_poly MapComplexityBound (.inr j) * universal_relation_poly MapComplexityBound (.inl (j, .inr e)) = R at hR1 h_le_389 ⊢
    generalize plane_model_polynomial n c f _ (fun s => universal_relation_poly MapComplexityBound (.inl (j, .inl s))) e = S at hS1 hS2 ⊢
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (bivariate_add_bounds S (-R)).1
      rw [(bivariate_add_bounds R R).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((bivariate_add_bounds S (-R)).2.2.2.1).trans (max_le hS2 ?_)
      rw [(bivariate_add_bounds R R).2.2.2.2.2]
      have : 1 ≤ scale_dominates_zero n := by unfold scale_dominates_zero; omega
      omega
  · refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [totalDegree_X, totalDegree_one]; omega
    · have eva_108 : (Finsupp.single (⟨siegel_coordinate_family j, m⟩ : RelationTerm MapComplexityBound) 1) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hsub : (X ⟨siegel_coordinate_family j, m⟩ - 1 : MvPolynomial (RelationTerm MapComplexityBound) ℤ).support ⊆
          {Finsupp.single ⟨siegel_coordinate_family j, m⟩ 1, 0} := by
        intro a ha
        rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X, coeff_one] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
        simp at ha
      calc _ ≤ ∑ a ∈ ({Finsupp.single ⟨siegel_coordinate_family j, m⟩ 1, 0} : Finset (RelationTerm MapComplexityBound →₀ ℕ)),
            |((X ⟨siegel_coordinate_family j, m⟩ - 1 : MvPolynomial (RelationTerm MapComplexityBound) ℤ).coeff a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = 2 := by
            rw [Finset.sum_pair eva_108]
            simp [coeff_X, coeff_one, eva_108, eva_108.symm]
            norm_num
        _ ≤ _ := by
            have := Real.add_one_le_exp ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ)
            have h1 : (1 : ℝ) ≤ ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) := by exact_mod_cast h_le_1990
            linarith
  · obtain ⟨hP1, hP2⟩ := bivariate_prod_size_bounds Finset.univ (fun j => universal_relation_poly MapComplexityBound (.inr j)) M (fun j => hTm _)
    obtain ⟨h_loc_3705, h_le_3344⟩ := map_integer_polynomial_sizes (σ := RelationTerm MapComplexityBound) Ψ
    rw [Finset.card_univ, Fintype.card_fin] at hP1 hP2
    generalize ∏ j, universal_relation_poly MapComplexityBound (.inr j) = R at hP1 hP2 ⊢
    generalize map (Int.castRingHom (MvPolynomial (RelationTerm MapComplexityBound) ℤ)) Ψ = T at h_loc_3705 h_le_3344 ⊢
    have hMr : M ^ r ≤ Y ^ degree_expression_le_exp n :=
      (Nat.pow_le_pow_left h_le_1457 r).trans (Nat.pow_le_pow_right h_le_6454 (hr.trans h_le_8057))
    have hT : isi_100 T ≤ Y ^ degree_expression_le_exp n := (h_loc_3705.trans hΨ.2).trans (h_lt_248.trans h_loc_7458)
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (bivariate_add_bounds R (-T)).1
      rw [(bivariate_add_bounds T T).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((bivariate_add_bounds R (-T)).2.2.2.1).trans (max_le ?_ ?_)
      · have : r ≤ scale_dominates_zero n := by unfold scale_dominates_zero; nlinarith
        omega
      · rw [(bivariate_add_bounds T T).2.2.2.2.2]
        omega

theorem card_relation_term_le_1 (n r : ℕ) (MapComplexityBound : Inv_100 n r → MvPolynomial (Fin 2) ℂ)
    (exists_weighted_homogeneous_monic_relation : ∀ t, (MapComplexityBound t).totalDegree ≤ prime_measure_value n) (hn : 1 ≤ n) (hr : r ≤ n) :
    Fintype.card (RelationTerm MapComplexityBound) ≤ degree_expression_le_exp n ^ 4 := by
  have hcard : Fintype.card (RelationTerm MapComplexityBound) = ∑ t, (MapComplexityBound t).support.card := by
    simp [RelationTerm, Fintype.card_sigma, Fintype.card_coe]
  have hS : Fintype.card (Inv_100 n r) = r * (199 * n + 489) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm : 1 ≤ 9 * n := by omega
  have h4 : 252 * (n ^ 2 + n + 1) + 1 ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    omega
  have hD : prime_measure_value n + 1 ≤ (9 * n) ^ 11 := by
    unfold prime_measure_value scale_dominates_zero degree_expression_le_exp
    calc 3 * (84 * (n ^ 2 + n + 1)) * (9 * n) ^ 7 + 1
        ≤ (252 * (n ^ 2 + n + 1) + 1) * (9 * n) ^ 7 := by
          have : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ hm
          nlinarith
      _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
      _ = (9 * n) ^ 11 := by ring
  have h3 : r * (199 * n + 489) ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have h5 : r * (199 * n + 489) ≤ n * (199 * n + 489) := Nat.mul_le_mul_right _ hr
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    nlinarith
  rw [hcard]
  calc ∑ t, (MapComplexityBound t).support.card ≤ ∑ _t : Inv_100 n r, (prime_measure_value n + 1) ^ 2 := by
        refine Finset.sum_le_sum fun t _ => (card_support_le_of_homogeneous _).trans ?_
        exact Nat.pow_le_pow_left (by have := exists_weighted_homogeneous_monic_relation t; omega) 2
    _ = r * (199 * n + 489) * (prime_measure_value n + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul]
    _ ≤ (9 * n) ^ 4 * ((9 * n) ^ 11) ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hD 2)
    _ = (9 * n) ^ 26 := by ring
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right hm (by norm_num)
    _ = degree_expression_le_exp n ^ 4 := by unfold degree_expression_le_exp; ring

theorem coeff_single_eq_specialization {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (h : ∀ m ∈ P.support, m 1 = 0) (d : ℕ) :
    P.coeff (Finsupp.single 0 d) = (univariate_specialization_1 P).coeff d := by
  rw [univariate_specialization_1, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two, Polynomial.coeff_C_mul]
  · intro m hm eva_108
    have h1 := h m hm
    simp only [Fin.prod_univ_two, h1, pow_zero, mul_one, Matrix.cons_val_zero]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · exact absurd (by ext i; fin_cases i <;> simp [hd, h1]) eva_108
    · simp
  · intro hnot
    rw [MvPolynomial.notMem_support_iff] at hnot
    simp [hnot]

theorem map_universal_relation_polynomial {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0)
    (φ : MvPolynomial (RelationTerm MapComplexityBound) ℤ →+* K0) (hφ : ∀ v : RelationTerm MapComplexityBound, φ (X v) = (MapComplexityBound v.1).coeff v.2)
    (t : τ) : map φ (universal_relation_poly MapComplexityBound t) = MapComplexityBound t := by
  rw [universal_relation_poly, map_sum]
  conv_rhs => rw [(MapComplexityBound t).as_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, hφ]

theorem siegel_family_certificate (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (MapComplexityBound : Inv_100 n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, plane_model_polynomial_family_conditions n c f ℂ (MapComplexityBound (.inr j)) (fun _ => True) (fun s => MapComplexityBound (.inl (j, .inl s))))
    (hC : ∀ j e, plane_model_polynomial n c f ℂ (fun s => MapComplexityBound (.inl (j, .inl s))) e =
      MapComplexityBound (.inr j) * MapComplexityBound (.inl (j, .inr e)))
    (height_bound_prod : ∏ j, MapComplexityBound (.inr j) = map (Int.castRingHom ℂ) Ψ) :
    polynomial_system_at_point (relation_polynomials_1 n r Ψ c f MapComplexityBound) (relation_term_value MapComplexityBound) := by
  have hφ : ∀ v : RelationTerm MapComplexityBound, (aeval (R := ℤ) (relation_term_value MapComplexityBound)).toRingHom (X v) = (MapComplexityBound v.1).coeff v.2 :=
    fun v => by simp [relation_term_value]
  have hT := map_universal_relation_polynomial MapComplexityBound _ hφ
  have hint : ((aeval (R := ℤ) (relation_term_value MapComplexityBound)).toRingHom).comp
      (Int.castRingHom (MvPolynomial (RelationTerm MapComplexityBound) ℤ)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  intro p hp
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, hm, rfl⟩) | ⟨m, rfl⟩
  · change (aeval (R := ℤ) (relation_term_value MapComplexityBound)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_mul, map_plane_model_polynomial]
    simp only [hT]
    rw [hC, sub_self]
    simp
  · have h_monic_17 : (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).Monic := (hP j).2.2.1
    have hsupp : ∀ m ∈ (MapComplexityBound (siegel_coordinate_family j)).support, m 1 = 0 :=
      (hP j).2.1 (.inr (.inr 2)) (by simp [polynomial_family_middle_or_right_two])
    have key : (MapComplexityBound (siegel_coordinate_family j)).coeff (Finsupp.single 0 (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).natDegree) = 1 := by
      rw [coeff_single_eq_specialization _ hsupp]; exact h_monic_17.coeff_natDegree
    simp only [map_sub, aeval_X, map_one, relation_term_value]
    rw [hm, key, sub_self]
  · change (aeval (R := ℤ) (relation_term_value MapComplexityBound)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_prod]
    simp only [hT]
    rw [MvPolynomial.map_map, hint, height_bound_prod, sub_self]
    simp

theorem coeff_map_universal_relation {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : RelationTerm MapComplexityBound → F) (m : Fin 2 →₀ ℕ) :
    (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound t)).coeff m =
      if h : m ∈ (MapComplexityBound t).support then u ⟨t, ⟨m, h⟩⟩ else 0 := by
  rw [coeff_map, universal_relation_poly, coeff_sum, map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun dedekind_bound_of_eliminant => hb (Subtype.ext dedekind_bound_of_eliminant)), map_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (show ¬ ((b : Fin 2 →₀ ℕ) = m) from fun dedekind_bound_of_eliminant => h (dedekind_bound_of_eliminant ▸ b.2)), map_zero]

theorem support_map_relation_subset {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : RelationTerm MapComplexityBound → F) : (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound t)).support ⊆ (MapComplexityBound t).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_map_universal_relation] at hm
  by_contra h
  rw [dif_neg h] at hm
  exact hm rfl

theorem coeff_univariate_specialization {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) (i : ℕ) :
    (univariate_specialization_1 P).coeff i = P.coeff (Finsupp.single 0 i) := by
  have hm : ∀ m ∈ P.support, m = Finsupp.single 0 (m 0) := by
    intro m hm'
    ext j
    fin_cases j <;> simp [hP m hm']
  have h_loc_5629 : ∀ m ∈ P.support, (aeval ![Polynomial.X, 0] (monomial m (P.coeff m))).coeff i =
      if m = Finsupp.single 0 i then P.coeff m else 0 := by
    intro m hm'
    rw [hm m hm', aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = m 0
    · subst hi; simp
    · rw [if_neg hi, if_neg]
      intro he
      exact hi (by simpa using (congrArg (fun x => x 0) he).symm)
  conv_lhs => rw [univariate_specialization_1, P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem universal_relation_degree_le {τ K0 : Type} [CommRing K0] (MapComplexityBound : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : RelationTerm MapComplexityBound → F) : (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound t)).totalDegree ≤ (MapComplexityBound t).totalDegree :=
  Finset.sup_mono (support_map_relation_subset MapComplexityBound t u)


theorem siegel_family_certificate_bound (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (MapComplexityBound : Inv_100 n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, plane_model_polynomial_family_conditions n c f ℂ (MapComplexityBound (.inr j)) (fun _ => True) (fun s => MapComplexityBound (.inl (j, .inl s))))
    (F : Type) [Field F] (u : RelationTerm MapComplexityBound → F) (hu : polynomial_system_at_point (relation_polynomials_1 n r Ψ c f MapComplexityBound) u) :
    ∏ j, map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (.inr j)) = map (Int.castRingHom F) Ψ ∧
    ∀ j, plane_model_polynomial_family_conditions n c f F (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (.inr j)))
      (fun q => q = 0 ∨ ∃ v, q = u v)
      (fun s => map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (.inl (j, .inl s)))) := by
  have hint : ((aeval (R := ℤ) u).toRingHom).comp
      (Int.castRingHom (MvPolynomial (RelationTerm MapComplexityBound) ℤ)) = Int.castRingHom F := RingHom.ext_int _ _
  refine ⟨?_, fun j => ?_⟩
  · have house_zero_2 : map (aeval u).toRingHom
        (∏ j, universal_relation_poly MapComplexityBound (.inr j) - map (Int.castRingHom (MvPolynomial (RelationTerm MapComplexityBound) ℤ)) Ψ) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inr ⟨m, rfl⟩)).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_prod, MvPolynomial.map_map, hint] at house_zero_2
    exact house_zero_2
  refine ⟨fun s => ?_, fun s hs m hm => ?_, ?_, ?_, fun e => ?_⟩
  · refine ⟨(universal_relation_degree_le MapComplexityBound _ u).trans ((hP j).1 s).1, fun m => ?_⟩
    rw [coeff_map_universal_relation]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact (hP j).2.1 s hs m (support_map_relation_subset MapComplexityBound _ u hm)
  · have huni : ∀ m ∈ (MapComplexityBound (siegel_coordinate_family j)).support, m 1 = 0 := (hP j).2.1 (.inr (.inr 2)) rfl
    have h_monic_17 : (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).Monic := (hP j).2.2.1
    have exists_normalized_moment_derivative : (MapComplexityBound (siegel_coordinate_family j)).coeff (Finsupp.single 0 (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).natDegree) = 1 := by
      rw [← coeff_univariate_specialization _ huni]
      exact h_monic_17.coeff_natDegree
    have hmem : Finsupp.single 0 (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).natDegree ∈ (MapComplexityBound (siegel_coordinate_family j)).support := by
      rw [MvPolynomial.mem_support_iff, exists_normalized_moment_derivative]
      exact one_ne_zero
    have hu1 : u ⟨siegel_coordinate_family j, ⟨_, hmem⟩⟩ = 1 := by
      have := hu _ (Or.inl (Or.inr ⟨j, ⟨_, hmem⟩, rfl, rfl⟩))
      simpa [sub_eq_zero] using this
    have h_mem_336 : ∀ m ∈ (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (siegel_coordinate_family j))).support, m 1 = 0 :=
      fun m hm => huni m (support_map_relation_subset MapComplexityBound _ u hm)
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).natDegree
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      change (univariate_specialization_1 (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (siegel_coordinate_family j)))).coeff i = 0
      rw [coeff_univariate_specialization _ h_mem_336, coeff_map_universal_relation, dif_neg]
      intro hmi
      have h0 : (univariate_specialization_1 (MapComplexityBound (siegel_coordinate_family j))).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_univariate_specialization _ huni] at h0
      exact (MvPolynomial.mem_support_iff.mp hmi) h0
    · change (univariate_specialization_1 (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (siegel_coordinate_family j)))).coeff _ = 1
      rw [coeff_univariate_specialization _ h_mem_336, coeff_map_universal_relation, dif_pos hmem]
      exact hu1
  · have hle : (map (aeval u).toRingHom (universal_relation_poly MapComplexityBound (.inl (j, .inl (.inr (.inr 0)))))).totalDegree ≤
        (MapComplexityBound (.inl (j, .inl (.inr (.inr 0))))).totalDegree :=
      universal_relation_degree_le MapComplexityBound _ u
    have hlt := (hP j).2.2.2.1
    simp only at hlt ⊢
    omega
  · have house_zero_2 : map (aeval u).toRingHom
        (plane_model_polynomial n c f (MvPolynomial (RelationTerm MapComplexityBound) ℤ) (fun s => universal_relation_poly MapComplexityBound (.inl (j, .inl s))) e -
          universal_relation_poly MapComplexityBound (.inr j) * universal_relation_poly MapComplexityBound (.inl (j, .inr e))) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inl (Or.inl ⟨j, e, m, rfl⟩))).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_plane_model_polynomial, map_mul] at house_zero_2
    rw [house_zero_2]
    exact dvd_mul_right _ _


theorem exists_algebraic_solution {σ : Type} [Fintype σ] (I : Set (MvPolynomial σ ℤ)) (u : σ → ℂ)
    (hu : polynomial_system_at_point I u) : ∃ w : σ → AlgebraicClosure ℚ, polynomial_system_at_point I w := by
  let J : Ideal (MvPolynomial σ ℚ) := Ideal.span (map (algebraMap ℤ ℚ) '' I)
  have blo_104 : J ≠ ⊤ := by
    intro blo_104
    have hle : J ≤ RingHom.ker (aeval (R := ℚ) u).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap]
      exact hu p hp
    have h1 : (1 : MvPolynomial σ ℚ) ∈ RingHom.ker (aeval (R := ℚ) u).toRingHom :=
      hle (blo_104 ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, h_loc_2800⟩ := Ideal.exists_le_maximal J blo_104
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun p hp => ?_⟩
  have h_le_8376 : map (algebraMap ℤ ℚ) p ∈ M := h_loc_2800 (Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [hx] at h_le_8376
  have h2 := h_le_8376 x rfl
  rwa [aeval_map_algebraMap] at h2

theorem total_degree_le_of_dvd {k : Type} [Field k] {a b : MvPolynomial (Fin 2) k} (h : a ∣ b) (hb : b ≠ 0) :
    a.totalDegree ≤ b.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [totalDegree_mul_of_isDomain ha hc]; omega

theorem exists_quartic_duplication_matrix (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : Bounded_1 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (h_loc_9102 : Ψ ≠ 0) (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (exponential_growth_index n : ℤ))
    (Φ : Fin r → MvPolynomial (Fin 2) ℂ) (height_bound_prod : ∏ j, Φ j = map (Int.castRingHom ℂ) Ψ)
    (P : Fin r → polynomial_family_space n → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, plane_model_polynomial_family_conditions n c f ℂ (Φ j) (fun _ => True) (P j)) :
    ∃ (σ : Type) (_ : Fintype σ) (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ degree_expression_le_exp n ^ 4 ∧
      (∀ p ∈ I, Sized_1 (degree_expression_le_exp n ^ 4) ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) p) ∧
      (∃ u : σ → AlgebraicClosure ℚ, polynomial_system_at_point I u) ∧
      ∀ (F : Type) [Field F] (u : σ → F), polynomial_system_at_point I u →
        ∃ (Φ' : Fin r → MvPolynomial (Fin 2) F) (P' : Fin r → polynomial_family_space n → MvPolynomial (Fin 2) F),
          ∏ j, Φ' j = map (Int.castRingHom F) Ψ ∧
          ∀ j, plane_model_polynomial_family_conditions n c f F (Φ' j) (fun q => q = 0 ∨ ∃ v, q = u v) (P' j) := by
  have hD : degree_expression_le_exp n ≤ prime_measure_value n := by
    have h1 : 1 ≤ scale_dominates_zero n := by unfold scale_dominates_zero; omega
    unfold prime_measure_value; nlinarith
  have h_le_3980 : n ≤ degree_expression_le_exp n := by
    unfold degree_expression_le_exp
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_loc_20219 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h0
    apply h_loc_9102
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h0, map_zero]
  have h_le_7668 : ∀ j, (Φ j).totalDegree ≤ prime_measure_value n := by
    intro j
    have h1 : Φ j ∣ map (Int.castRingHom ℂ) Ψ :=
      height_bound_prod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := total_degree_le_of_dvd h1 h_loc_20219
    have h3 : (map (Int.castRingHom ℂ) Ψ).totalDegree ≤ Ψ.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have h4 := hΨ.1
    omega
  have h_loc_11972 : ∀ j e, ∃ C, plane_model_polynomial n c f ℂ (P j) e = Φ j * C ∧ C.totalDegree ≤ prime_measure_value n := by
    intro j e
    obtain ⟨C, h1, h2⟩ := exists_bounded_coeffs_of_mem_span _ _ ((hP j).2.2.2.2 e)
    exact ⟨C, h1, h2.trans (plane_model_degree_bound n c f ℂ (P j) (fun s => ((hP j).1 s).1) hf1 hn e)⟩
  choose C integral_finset finite_group_eq using h_loc_11972
  let MapComplexityBound : Inv_100 n r → MvPolynomial (Fin 2) ℂ :=
    Sum.elim (fun x => Sum.elim (P x.1) (C x.1) x.2) Φ
  have exists_weighted_homogeneous_monic_relation : ∀ t, (MapComplexityBound t).totalDegree ≤ prime_measure_value n := by
    rintro (⟨j, s | e⟩ | j)
    · exact (((hP j).1 s).1).trans hD
    · exact finite_group_eq j e
    · exact h_le_7668 j
  refine ⟨RelationTerm MapComplexityBound, inferInstance, relation_polynomials_1 n r Ψ c f MapComplexityBound, card_relation_term_le_1 n r MapComplexityBound exists_weighted_homogeneous_monic_relation hn hr,
    siegel_family_size_bound n r Ψ c f MapComplexityBound exists_weighted_homogeneous_monic_relation hn hr hΨ hc hf1 hf2,
    exists_algebraic_solution _ (relation_term_value MapComplexityBound) (siegel_family_certificate n r Ψ c f MapComplexityBound hP integral_finset height_bound_prod), fun F _ u hu => ?_⟩
  obtain ⟨h1, h2⟩ := siegel_family_certificate_bound n r Ψ c f MapComplexityBound hP F u hu
  exact ⟨_, _, h1, h2⟩


end size_hypothesis_holds


theorem size_hypothesis_holds : weighted_polynomial_condition := by
  intro F _ _ n Ψ c s b x y hF G f hG hf h_arg_1360
  have hn := size_hypothesis_holds.frame_degree_pos hF
  have h_loc_9102 : Ψ ≠ 0 := by
    intro h0
    have hirr := hF.minimal_relation_of_independent_eval
    rw [h0, map_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨r, hr, Φ, height_bound_prod, h_loc_16015⟩ := h_arg_1360
  have hA : ∀ j, ∃ P, size_hypothesis_holds.plane_model_polynomial_family_conditions n c f ℂ (Φ j) (fun _ => True) P :=
    fun j => size_hypothesis_holds.exists_certificate_of_operator_bounds n c f ℂ (Φ j) _ (h_loc_16015 j)
  choose P hP using hA
  obtain ⟨σ, hσ, I, hcard, log_height_le_of_size_bound, hz, hlo_120⟩ :=
    size_hypothesis_holds.exists_quartic_duplication_matrix n r Ψ c f hn hr hF.size.1 hF.size.2 h_loc_9102 hf.2.1 hf.2.2 Φ height_bound_prod P hP
  obtain ⟨E, number_field_polynomial_4, double_block_equiv_1, u, ⟨exists_weighted_homogeneous_monic_relation, hdisc⟩, hu, hh⟩ :=
    hG (degree_expression_le_exp n ^ 4) ((degree_expression_le_exp n ^ 4 : ℕ) : ℝ) σ I hcard (by positivity) log_height_le_of_size_bound hz
  obtain ⟨Φ', P', h_loc_17436, hP'⟩ := hlo_120 E u hu
  refine ⟨E, number_field_polynomial_4, double_block_equiv_1, ⟨?_, ?_⟩, r, hr, Φ', h_loc_17436, fun j =>
    size_hypothesis_holds.operator_bounds_of_certificate n c f E (Φ' j) _ (P' j) (size_hypothesis_holds.polynomial_condition_mono_2 (hP' j) ?_)⟩
  · unfold polynomial_expression_bound_neg_j; exact exists_weighted_homogeneous_monic_relation.trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine hdisc.trans (le_of_eq ?_); unfold polynomial_expression_bound_neg_j; push_cast; ring
  · rintro q (rfl | ⟨v, rfl⟩)
    · rw [logHeight₁_zero]; positivity
    · exact (hh v).trans (le_of_eq (by unfold polynomial_expression_bound_neg_j; push_cast; ring))


end w_arith.LevelSeven_1.Field
