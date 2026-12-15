import P.ModelLiftingPrinciples_M15797
import P.SuccSuccSqLeEx_M71715

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
open OppositeUnipotentFactorization MonotoneIndex

private def bounded_index_tuples (g : ℕ) (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((bounded_standard_monomials g).image fun q => (0, q.1, 0, q.2)) ∪
  (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
    fun p => (1, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image fun p => (2, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g)).filter fun h => h ∉ S).image fun h => (3, h, 0, 0)) ∪
  ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
    fun p => (4, p.1, p.2.1, p.2.2))

private theorem card_coefficient_indices_le_1 {g : ℕ} {S : Finset ℕ} (hS : bounded_triple g S) {B : ℕ}
    (hB : (4 * g + 2) ^ 2 ≤ B) : (bounded_index_tuples g S B).card ≤ 5 * ((4 * g + 2) ^ 2 * (2 * B + 1)) := by
  have hsq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : ((bounded_standard_monomials g).image fun q => ((0 : ℕ), q.1, (0 : ℕ), q.2)).card ≤
      (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [bounded_standard_monomials, Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    calc (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) ≤ (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 * g + 2) * (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = (4 * g + 2) ^ 2 * (2 * B + 1) := by ring
  have h1 : (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
      fun p => ((1 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [← pow_two]
    exact hM
  have h2 : (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image
      fun p => ((2 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range, hS.1]
    nlinarith
  have h3 : (((Finset.range (2 * g)).filter fun h => h ∉ S).image
      fun h => ((3 : ℕ), h, (0 : ℕ), (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_range]
    omega
  have h4 : ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
      fun p => ((4 : ℕ), p.1, p.2.1, p.2.2)).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    rw [pow_two, mul_assoc]
  unfold bounded_index_tuples
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _).trans ?_
  omega

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 a P) (hab : a ≤ b) :
    Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

variable {R : Type} [CommRing R] {g : ℕ}

private def pair_decomposition_term (C : FixedPairDecomposition R g) (x : ℕ × ℤ → R) (ω : ℕ × ℕ × ℕ × ℤ) : R :=
  if ω.1 = 0 then C.c ω.2.1 ω.2.2.2 - x (ω.2.1, ω.2.2.2)
  else if ω.1 = 1 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ)) - if ω.2.2.1 = ω.2.1 then 1 else 0
  else if ω.1 = 2 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ))
  else if ω.1 = 3 then (C.f (C.top + 2 * g - ω.2.1)).coeff (-(C.top : ℤ))
  else (C.com_108 ω.2.1 ω.2.2.1).coeff ω.2.2.2

private theorem normalized_inverse_estimate (h_loc_12207 : dedekind_domain_arithmetic_condition_2) (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (hg : 0 < g) (S : Finset ℕ)
    (hS : bounded_triple g S) (C : FixedPairDecomposition R g) (hCS : C.card_mul_error_le = S) (x : ℕ × ℤ → R) (hx : ∀ p, ν (x p) ≤ 2)
    (hf : ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) (C.f j)) :
    (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(degree_weierstrass_height_bound g : ℤ), (C.com_108 i j).coeff n = 0) ∧
    ∀ ω ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g), ν (pair_decomposition_term C x ω) ≤ 2 ^ (ex (degree_weierstrass_height_bound g) + 1) := by
  obtain ⟨-, hy, hsum, -, -⟩ := h_loc_12207 R ν hν
  have eq_zero_of_rat_mul_integral : ∀ j ≤ 8 * g + 2, has_normalized_inverse_data ν (ex^[20 * (9 * g + 3)] g) (C.f j) := fun j hj =>
    (hy _ _ (hf j)).1 _ (monotone_iterate_ex_1 g (by omega))
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := iterate_majorant_sq_le g
  have hB : degree_weierstrass_height_bound g = 8 * ex (ex (ex^[20 * (9 * g + 3)] g)) := rfl
  rw [hB]
  generalize ex^[20 * (9 * g + 3)] g = s0 at eq_zero_of_rat_mul_integral hsq ⊢
  have h_loc_10447 : 2 * s0 + 1 ≤ ex s0 := growth_dominates_twice_plus_one s0
  have h_loc_11355 : 2 * ex s0 + 1 ≤ ex (ex s0) := growth_dominates_twice_plus_one _
  have h_le_1570 : ex s0 ≤ ex (8 * ex (ex s0)) := exceptional_mono_2 (by omega)
  have h1B : 1 ≤ ex (8 * ex (ex s0)) := by have := growth_dominates_twice_plus_one (8 * ex (ex s0)); omega
  generalize h_loc_9518 : ex (8 * ex (ex s0)) = eB at h_le_1570 h1B ⊢
  generalize h_arg_6544 : ex (ex s0) = s2 at h_loc_11355 h_loc_9518 ⊢
  have height_bound_prod : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex s0) (C.f i * C.f j) := fun i hi j hj =>
    (hy _ _ ((hy _ _ (eq_zero_of_rat_mul_integral i (by omega))).2.2.2.2.1 _ (eq_zero_of_rat_mul_integral j (by omega)))).1 _ h_loc_10447
  have hpc : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ l : ℕ, ν ((C.f i * C.f j).coeff (-(l : ℤ))) ≤ 2 ^ s2 :=
    fun i hi j hj l => h_arg_6544 ▸ (hy _ _ (height_bound_prod i hi j hj)).2.2.2.2.2 _ (by omega)
  have hcard : 8 * g + 3 ≤ 2 ^ (2 * s2) := by
    have h1 : s2 < 2 ^ s2 := Nat.lt_two_pow_self
    have h2 : 2 ^ s2 ≤ 2 ^ (2 * s2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have h_mem_588 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (8 * s2) (C.com_108 i j) := by
    intro i hi j hj
    have h_loc_5629 : ∀ l ∈ Finset.range (8 * g + 3),
        has_normalized_inverse_data ν (2 * s2) ((C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := fun l hl =>
      (hy _ _ ((hy _ _ (eq_zero_of_rat_mul_integral l (by simp at hl; omega))).1 s2 (by omega))).2.2.2.1 _ (hpc i hi j hj l)
    have hS2 := hsum ℕ (Finset.range (8 * g + 3)) _ (2 * s2) (by simpa using hcard) h_loc_5629
    have hP : has_normalized_inverse_data ν (4 * s2) (C.f i * C.f j) := (hy _ _ (height_bound_prod i hi j hj)).1 _ (by omega)
    have hN : has_normalized_inverse_data ν (4 * s2) (-∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := by
      have := (hy _ _ hS2).2.1
      rwa [show 2 * (2 * s2) = 4 * s2 by ring] at this
    have h2 := hsum (Fin 2) Finset.univ ![C.f i * C.f j, -∑ l ∈ Finset.range (8 * g + 3),
      (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l] (4 * s2)
      (by simp; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 4 * s2)))
      (by
        intro k _
        fin_cases k
        · exact hP
        · exact hN)
    have : 2 * (4 * s2) = 8 * s2 := by ring
    rw [this, Fin.sum_univ_two] at h2
    simpa [FixedPairDecomposition.com_108, sub_eq_add_neg] using h2
  refine ⟨fun i hi j hj n hn => (h_mem_588 i hi j hj).1 n (by exact_mod_cast hn), ?_⟩
  have h2B : (2 : ℝ) ≤ 2 ^ eB := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eB := pow_le_pow_right₀ (by norm_num) h1B
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j ≤ 4 * g + 1, ∀ n : ℤ, n ≤ s0 → ν ((C.f j).coeff n) ≤ 2 ^ eB :=
    fun j hj n hn => ((hy _ _ (eq_zero_of_rat_mul_integral j (by omega))).2.2.2.2.2 n hn).trans
      (pow_le_pow_right₀ (by norm_num) h_le_1570)
  have ten_101 : (2 : ℝ) ^ (eB + 1) = 2 ^ eB + 2 ^ eB := by
    ring
  have htop : C.top < 2 * g := by
    unfold FixedPairDecomposition.top
    rw [Finset.sup_lt_iff (by simp; omega)]
    intro i hi
    exact (hS.2 i (hCS ▸ hi)).2
  intro ω hω
  simp only [bounded_index_tuples, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, bounded_standard_monomials] at hω
  rcases hω with (((⟨q, ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩, rfl⟩ | ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩) | ⟨p, ⟨⟨hp1, -⟩, hp3⟩, rfl⟩) |
    ⟨h, ⟨hh, -⟩, rfl⟩) | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  · simp only [pair_decomposition_term, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [ten_101]
    gcongr
    · exact co_mul_vec_eq_map_of_real_mul_vec _ (by omega) _ (by
      have h : (4 * (g : ℤ) + 2) ^ 2 ≤ (s0 : ℤ) := by exact_mod_cast hsq
      have : (0 : ℤ) ≤ q.1 := by positivity
      linarith [rat_norm_inv_two_le_one.2])
    · exact (hx _).trans h2B
  · simp only [pair_decomposition_term, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [ten_101]
    gcongr
    · exact co_mul_vec_eq_map_of_real_mul_vec _ (by omega) _ (by omega)
    · split_ifs
      · exact hν.trans (by linarith)
      · rw [map_zero]; positivity
  · simp only [pair_decomposition_term, show (2 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 1 from by norm_num, ite_false,
      ite_true]
    exact (co_mul_vec_eq_map_of_real_mul_vec _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [pair_decomposition_term, show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
      show (3 : ℕ) ≠ 2 from by norm_num, ite_false, ite_true]
    exact (co_mul_vec_eq_map_of_real_mul_vec _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [pair_decomposition_term, show (4 : ℕ) ≠ 0 from by norm_num, show (4 : ℕ) ≠ 1 from by norm_num,
      show (4 : ℕ) ≠ 2 from by norm_num, show (4 : ℕ) ≠ 3 from by norm_num, ite_false]
    exact ((hy _ _ (h_mem_588 _ (by omega) _ (by omega))).2.2.2.2.2 _ (by exact_mod_cast hp3.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

private def map_laurent_series {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* K)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem laurent_series_map_eq {K : Type} [CommRing K] (ρ : R →+* K) (y : R⸨X⸩) :
    map_laurent_series ρ y = y.map ρ := rfl

private theorem map_laurent_smul {K : Type} [CommRing K] (ρ : R →+* K) (a : R) (y : R⸨X⸩) :
    map_laurent_series ρ (a • y) = ρ a • map_laurent_series ρ y := by
  ext n
  simp [laurent_series_map_eq]

private theorem map_chart_polynomial {K : Type} [CommRing K] (C : FixedPairDecomposition R g) (ρ : R →+* K) (i j : ℕ) :
    (C.map ρ).com_108 i j = (C.com_108 i j).map ρ := by
  have hc : ∀ n, ((C.f i).map ρ * (C.f j).map ρ).coeff n = ρ ((C.f i * C.f j).coeff n) := fun n => by
    rw [← laurent_series_map_eq, ← laurent_series_map_eq, ← map_mul, laurent_series_map_eq, HahnSeries.map_coeff]
  show (C.f i).map ρ * (C.f j).map ρ - ∑ l ∈ Finset.range (8 * g + 3),
      ((C.f i).map ρ * (C.f j).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ = _
  conv_rhs => rw [FixedPairDecomposition.com_108, ← laurent_series_map_eq, map_sub, map_sum, map_mul]
  simp only [map_laurent_smul]
  simp only [laurent_series_map_eq, hc]

private theorem mul_coeff_eq_zero_below_add {K : Type} [CommRing K] {y z : K⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge weighted_polynomial_degree.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem chart_polynomial_eq_zero (h_arg_9566 : BoundedPolynomialPresentation) {K : Type} [Field K] (C : FixedPairDecomposition K g) (hV : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm)
    {i j : ℕ} (hi : i ≤ 4 * g + 1) (hj : j ≤ 4 * g + 1) : C.com_108 i j = 0 := by
  have hei_109 : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [FixedPairDecomposition.c] using this
  have hmem : C.f i * C.f j ∈ C.ring :=
    C.ring.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Algebra.subset_adjoin (Set.mem_range_self j))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := ((h_arg_9566.core_identity_2 K g C hV).1 _).1 hmem
  have height_bound_prod := mul_coeff_eq_zero_below_add (hei_109 i) (hei_109 j)
  unfold FixedPairDecomposition.com_108
  rw [sub_eq_zero]
  conv_lhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l = 0
  rw [height_bound_prod _ (by omega), zero_smul]

private theorem mapped_chart_condition (h_arg_9566 : BoundedPolynomialPresentation) (h_loc_17789 : finite_set_log_bound) (h_loc_8922 : mv_polynomial_integrality_condition) {L : Type} [Field L]
    (hg : 0 < g) {S : Finset ℕ} (hS : bounded_triple g S) (C : FixedPairDecomposition R g) (hCS : C.card_mul_error_le = S) (x : ℕ × ℤ → R) (ρ : R →+* L)
    (hT : (C.map ρ).LaurentChainConditions)
    (hu : ∀ C' : FixedPairDecomposition L g, C'.theta_value_entry_nonvanishing → C'.RelatedMatrixImages → C'.card_mul_error_le = S → (∀ p ∈ bounded_standard_monomials g, C'.c p.1 p.2 = ρ (x p)) →
      C.map ρ = C')
    (hei_109 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(degree_weierstrass_height_bound g : ℤ), (C.com_108 i j).coeff n = 0) :
    (∀ ω ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g), ρ (pair_decomposition_term C x ω) = 0) ↔
      ∃ C' : FixedPairDecomposition L g, C'.IsForm_1 S ∧ ∀ p ∈ bounded_standard_monomials g, C'.c p.1 p.2 = ρ (x p) := by
  classical
  have hDf : ∀ j n, ((C.map ρ).f j).coeff n = ρ ((C.f j).coeff n) := fun j n => by simp [FixedPairDecomposition.map]
  have hc : ∀ j w, (C.map ρ).c j w = ρ (C.c j w) := fun j w => hDf j _
  have h_loc_9630 : ∀ i j n, ((C.map ρ).com_108 i j).coeff n = ρ ((C.com_108 i j).coeff n) := fun i j n => by
    rw [map_chart_polynomial]; simp
  have h_loc_2606 : (C.map ρ).card_mul_error_le = S := hCS
  have m0 : ∀ q ∈ bounded_standard_monomials g, ((0, q.1, 0, q.2) : ℕ × ℕ × ℕ × ℤ) ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g) :=
    fun q hq => by
      unfold bounded_index_tuples
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      exact Finset.mem_image_of_mem _ hq
  have m1 : ∀ j < 4 * g + 2, ∀ i < 4 * g + 2, j ∉ S → i ∉ S →
      ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g) := fun j hj i hi h_mem_2158 hiS => by
    unfold bounded_index_tuples
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hi, h_mem_2158, hiS], rfl⟩
  have dot_product_singleton_words : ∀ j < 2 * g, ∀ i ∈ S, j < i →
      ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g) := fun j hj i hiS hji => by
    unfold bounded_index_tuples
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hiS, hji], rfl⟩
  have ad_cube_apply_eq_ad_apply : ∀ k < 2 * g, k ∉ S → ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g) :=
    fun k hk h_mem_802 => by
      unfold bounded_index_tuples
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨k, by simp [hk, h_mem_802], rfl⟩
  have number_field_polynomial_data_2 : ∀ i < 4 * g + 2, ∀ j < 4 * g + 2, ∀ n : ℤ, -(degree_weierstrass_height_bound g : ℤ) ≤ n → n ≤ degree_weierstrass_height_bound g →
      ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) ∈ bounded_index_tuples g S (degree_weierstrass_height_bound g) := fun i hi j hj n hn1 hn2 => by
    unfold bounded_index_tuples
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j, n), by simp [hi, hj, hn1, hn2], rfl⟩
  have v0 : ∀ a b, pair_decomposition_term C x ((0, a, 0, b) : ℕ × ℕ × ℕ × ℤ) = C.c a b - x (a, b) := fun a b => by
    simp [pair_decomposition_term]
  have v1 : ∀ j i, pair_decomposition_term C x ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0 := fun j i => by simp [pair_decomposition_term]
  have v2 : ∀ j i, pair_decomposition_term C x ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) = (C.f j).coeff (-(i : ℤ)) := fun j i => by
    simp [pair_decomposition_term]
  have v3 : ∀ k, pair_decomposition_term C x ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) := fun k => by simp [pair_decomposition_term]
  have le_mul_pow_succ_of_div_le : ∀ i j n, pair_decomposition_term C x ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) = (C.com_108 i j).coeff n := fun i j n => by
    simp [pair_decomposition_term]
  constructor
  · intro h
    have h0 : ∀ q ∈ bounded_standard_monomials g, (C.map ρ).c q.1 q.2 = ρ (x q) := fun q hq => by
      have := h _ (m0 q hq)
      rw [v0, map_sub, sub_eq_zero] at this
      rw [hc]; exact this
    have h1 : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ (C.map ρ).card_mul_error_le → i ∉ (C.map ρ).card_mul_error_le →
        ((C.map ρ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := fun j hj i hi h_mem_2158 hiS => by
      rw [h_loc_2606] at h_mem_2158 hiS
      have := h _ (m1 j (by omega) i (by omega) h_mem_2158 hiS)
      rw [v1, map_sub, sub_eq_zero] at this
      rw [hDf, this]
      split_ifs <;> simp
    have h2 : ∀ j < 2 * g, ∀ i ∈ S, j < i → ((C.map ρ).f j).coeff (-(i : ℤ)) = 0 := fun j hj i hiS hji => by
      have := h _ (dot_product_singleton_words j hj i hiS hji)
      rw [v2] at this
      rw [hDf, this]
    have h4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.map ρ).com_108 i j = 0 := by
      intro i hi j hj
      by_contra eva_108
      have h_loc_11950 := h_loc_17789 L g (C.map ρ) hg hT i hi j hj
      have hB : (ex (ex (4 * g)) : ℤ) ≤ degree_weierstrass_height_bound g := by exact_mod_cast double_exp_le_weierstrass_height g
      have hnz : ((C.map ρ).com_108 i j).coeff ((C.map ρ).com_108 i j).order ≠ 0 :=
        fun h0 => eva_108 (HahnSeries.coeff_order_eq_zero.1 h0)
      set o := ((C.map ρ).com_108 i j).order with ho
      apply hnz
      rw [h_loc_9630]
      rcases lt_or_ge o (-(degree_weierstrass_height_bound g : ℤ)) with hl | hl
      · rw [hei_109 i hi j hj _ hl, map_zero]
      · have := h _ (number_field_polynomial_data_2 i (by omega) j (by omega) o hl (by omega))
        rw [le_mul_pow_succ_of_div_le] at this
        exact this
    have hV : (C.map ρ).theta_value_entry_nonvanishing := h_loc_8922 L g (C.map ρ) hg (by rw [h_loc_2606]; exact hS) hT h1 h4
    have hE : (C.map ρ).BlockNormalForm := by
      intro j w hw
      by_cases h_le_8357 : j ∈ (C.map ρ).card_mul_error_le
      · rw [FixedPairDecomposition.c, hV.zero j h_le_8357]; rfl
      obtain ⟨i, hi⟩ : ∃ i : ℕ, w - (j : ℤ) = -(i : ℤ) := ⟨(j - w).toNat, by omega⟩
      have hji : j < i := by omega
      rw [FixedPairDecomposition.c, hi]
      by_cases hig : i ∈ (C.map ρ).card_mul_error_le
      · have hiS : i ∈ S := h_loc_2606 ▸ hig
        exact h2 j (by have := (hS.2 i hiS).2; omega) i hiS hji
      · rw [hV.exists_optimal_coeff_minor j h_le_8357 i hig]
        simp [show i ≠ j by omega]
    have hN : (C.map ρ).RelatedMatrixImages := by
      refine ⟨hT.base.2.2, fun k hk h_lt_130 => ?_⟩
      have := h _ (ad_cube_apply_eq_ad_apply k hk (h_loc_2606 ▸ h_lt_130))
      rw [v3] at this
      show ((C.map ρ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
      rw [hDf, this]
    exact ⟨C.map ρ, ⟨hV, hE, hN, h_loc_2606⟩, h0⟩
  · rintro ⟨C', ⟨hV', hle_121, hN', hg'⟩, hc'⟩
    have hD := hu C' hV' hN' hg' hc'
    intro ω hω
    simp only [bounded_index_tuples, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hω
    rcases hω with ((((⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [v0, map_sub, ← hc, hD, hc' q hq, sub_self]
    · rw [v1, map_sub, ← hDf, hD, hV'.exists_optimal_coeff_minor _ (by rw [hg']; exact hp.2.1) _ (by rw [hg']; exact hp.2.2)]
      split_ifs <;> simp
    · rw [v2, ← hDf, hD]
      have := hle_121 p.1 ((p.1 : ℤ) - p.2) (by omega)
      simpa [FixedPairDecomposition.c] using this
    · rw [v3, ← hDf, show C.top = (C.map ρ).top from rfl, hD]
      exact hN'.2 k hk.1 (by rw [hg']; exact hk.2)
    · rw [le_mul_pow_succ_of_div_le, ← h_loc_9630, hD, chart_polynomial_eq_zero h_arg_9566 C' hV' hle_121 (by omega) (by omega)]
      rfl

theorem polynomial_bound_principle : singular_chart_condition := by
  intro h_arg_9566 h_loc_24907 h_loc_12207 h_loc_13446 h_loc_17789 h_loc_8922 g N S co hg hS hinj co_mul_vec_eq_map_of_real_mul_vec
  classical
  set I : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {MvPolynomial.C (small g : ℤ) * X none - 1} with hI
  let γ : Option (Fin N) → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun o => Ideal.Quotient.mk I (X o)
  have hγ : ∀ P, aeval γ P = Ideal.Quotient.mk I P := by
    intro P
    have h : (aeval γ : MvPolynomial (Option (Fin N)) ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
      MvPolynomial.algHom_ext fun o => by simp [γ]
    rw [h]
    rfl
  have hsurj : Function.Surjective (aeval γ : MvPolynomial (Option (Fin N)) ℤ → _ ⧸ I) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hγ P⟩
  have ht : (small g : MvPolynomial (Option (Fin N)) ℤ ⧸ I) * γ none = 1 := by
    have h : MvPolynomial.C (small g : ℤ) * X none - 1 ∈ I := Ideal.subset_span rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa using h
  let xR : ℕ × ℤ → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun q =>
    if h : q ∈ Set.range co then γ (some h.choose) else 0
  have hxR : ∀ p, xR (co p) = γ (some p) := by
    intro p
    have h : co p ∈ Set.range co := ⟨p, rfl⟩
    simp only [xR, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  obtain ⟨C, hCS, is_unit_of_matrix_base_change, noe_100⟩ := h_loc_13446 _ g S (γ none) xR hg hS ht
  obtain ⟨ν, h_loc_14326, h_arg_8108, hlift⟩ := h_loc_24907.1 _ (Option (Fin N)) γ hsurj
  have h_le_316 : ∀ p, ν (xR p) ≤ 2 := by
    intro p
    simp only [xR]
    split_ifs
    · exact h_arg_8108 _
    · simp
  obtain ⟨hei_109, com_102⟩ := normalized_inverse_estimate h_loc_12207 ν h_loc_14326 hg S hS C hCS xR h_le_316 (noe_100 ν h_loc_14326 (h_arg_8108 none) h_le_316)
  set Ω := bounded_index_tuples g S (degree_weierstrass_height_bound g)
  have homogeneous_component_eq_self_1 : ∀ n, n ≤ ex n := fun n => by have := growth_dominates_twice_plus_one n; omega
  have hcard : Ω.card ≤ geometric_bound_le_ack g := by
    refine (card_coefficient_indices_le_1 hS ?_).trans (weierstrass_expression_le_geometric_bound hg)
    refine (iterate_majorant_sq_le g).trans ((homogeneous_component_eq_self_1 _).trans ((homogeneous_component_eq_self_1 _).trans ?_))
    unfold degree_weierstrass_height_bound
    omega
  have hQ : ∀ ω, ∃ Q : MvPolynomial (Option (Fin N)) ℤ, ω ∈ Ω →
      Bounded_1 (ex (degree_weierstrass_height_bound g) + 2) Q ∧ aeval γ Q = pair_decomposition_term C xR ω := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨Q, h_loc_3705, h_le_3344⟩ := hlift _ _ (com_102 ω h)
      exact ⟨Q, fun _ => ⟨h_loc_3705, h_le_3344⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  have hP : ∀ ω, ∃ P : MvPolynomial (Fin N) ℤ, ω ∈ Ω →
      Bounded_1 (geometric_bound_le_ack g) P ∧ ∀ (L : Type) [CommRing L] (x : Fin N → L) (t : L), (small g : L) * t = 1 →
        aeval x P = (small g : L) ^ (ex (degree_weierstrass_height_bound g) + 2) * aeval (fun o : Option (Fin N) => o.elim t x) (Q ω) := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨P, hP1, hP2⟩ := h_loc_24907.2 (Fin N) (small g) _ (Q ω) (hQ ω h).1
      exact ⟨P, fun _ => ⟨effective_form_bound_mono hP1 (exponential_product_le_geometric_bound hg), fun L _ x t ht => hP2 L x t ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨fun k => if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hP _ (Ω.equivFin.symm ⟨k.1, h⟩).2).1
    · exact ⟨by simp, by simp⟩
  intro L _ _ x
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst : (small g : L) * (small g : L)⁻¹ = 1 := mul_inv_cancel₀ hs
  let ρ : (MvPolynomial (Option (Fin N)) ℤ ⧸ I) →+* L :=
    Ideal.Quotient.lift I (aeval fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x).toRingHom (by
      intro a ha
      rw [hI, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [hst])
  have hρ : ∀ F : MvPolynomial (Option (Fin N)) ℤ, ρ (aeval γ F) = aeval (fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x) F := by
    intro F
    rw [hγ]
    rfl
  have h_loc_25062 : ∀ p, ρ (xR (co p)) = x p := by
    intro p
    rw [hxR]
    have h := hρ (X (some p))
    rw [aeval_X, aeval_X] at h
    exact h
  have key : (∀ k : Fin (geometric_bound_le_ack g), aeval x (if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0) = 0) ↔
      ∀ ω ∈ Ω, ρ (pair_decomposition_term C xR ω) = 0 := by
    have hω : ∀ ω ∈ Ω, (aeval x (P ω) = 0 ↔ ρ (pair_decomposition_term C xR ω) = 0) := by
      intro ω h
      rw [(hP ω h).2 L x _ hst, ← (hQ ω h).2, hρ, mul_eq_zero]
      simp [hs]
    constructor
    · intro hk ω h
      have hi := (Ω.equivFin ⟨ω, h⟩).2
      have := hk ⟨_, hi.trans_le hcard⟩
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact (hω ω h).1 this
    · intro hk k
      split_ifs with h
      · exact (hω _ (Ω.equivFin.symm ⟨k.1, h⟩).2).2 (hk _ (Ω.equivFin.symm ⟨k.1, h⟩).2)
      · simp
  rw [key, mapped_chart_condition h_arg_9566 h_loc_17789 h_loc_8922 hg hS C hCS xR ρ (is_unit_of_matrix_base_change L ρ).1
    (fun C' h1 h2 h3 h4 => (is_unit_of_matrix_base_change L ρ).2 C' inferInstance h1 h2 h3 h4) hei_109]
  constructor
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, funext fun p => ?_⟩
    have hp : co p ∈ bounded_standard_monomials g := by
      rw [← Finset.mem_coe, ← co_mul_vec_eq_map_of_real_mul_vec]
      exact ⟨p, rfl⟩
    simp only [FixedPairDecomposition.exists_embedding_tensor_retraction]
    rw [hc _ hp, h_loc_25062]
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ : q ∈ Set.range co := by
      rw [co_mul_vec_eq_map_of_real_mul_vec]
      exact hq
    rw [h_loc_25062, ← hc]
    rfl

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
