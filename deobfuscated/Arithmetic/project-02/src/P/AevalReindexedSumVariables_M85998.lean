import P.ModelLiftingPrinciples_M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.PolynomialProjection
open Genus_1 Genus_1.OppositeUnipotentFactorization

section Regular

variable {R : Type} [CommRing R]

private def auxiliary_graph_polynomial (l : Fin 3 → R) : CommonFormallyEtaleHypersurfaceChart R := ∑ i, C (l i) * MvPolynomial.X i

private lemma auxiliary_pow_homogeneous (l : Fin 3 → R) (m : ℕ) : (auxiliary_graph_polynomial l ^ m).IsHomogeneous m := by
  have h : (auxiliary_graph_polynomial l).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i
  simpa using h.pow m

private lemma aeval_reindexed_sum_variables (l : Fin 3 → R) (X : Fin 3 → R⸨X⸩) :
    aeval X (auxiliary_graph_polynomial l) = ∑ i, l i • X i := by
  simp only [auxiliary_graph_polynomial, map_sum, map_mul, aeval_C, aeval_X]
  exact Finset.sum_congr rfl fun i _ => (laurent_series_smul_eq_mul _ _).symm

private lemma plane_parametrization_add {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : plane_parametrization_condition X y) (hz : plane_parametrization_condition X z) :
    plane_parametrization_condition X (y + z) := by
  intro l hl
  obtain ⟨n, H, hH, h_loc_3987⟩ := hy l hl
  obtain ⟨m, K, hK, hlo_158⟩ := hz l hl
  refine ⟨n + m, H * auxiliary_graph_polynomial l ^ m + K * auxiliary_graph_polynomial l ^ n, ?_, ?_⟩
  · refine (hH.mul (auxiliary_pow_homogeneous l m)).add ?_
    rw [add_comm]
    exact hK.mul (auxiliary_pow_homogeneous l n)
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_reindexed_sum_variables, ← h_loc_3987, ← hlo_158]
    ring

private lemma plane_parametrization_mul_1 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : plane_parametrization_condition X y) (hz : plane_parametrization_condition X z) :
    plane_parametrization_condition X (y * z) := by
  intro l hl
  obtain ⟨n, H, hH, h_loc_3987⟩ := hy l hl
  obtain ⟨m, K, hK, hlo_158⟩ := hz l hl
  refine ⟨n + m, H * K, hH.mul hK, ?_⟩
  rw [map_mul, ← h_loc_3987, ← hlo_158]
  ring

private lemma plane_parametrization_algebra_map (X : Fin 3 → R⸨X⸩) (r : R) : plane_parametrization_condition X (algebraMap R R⸨X⸩ r) := by
  intro l _
  exact ⟨0, C r, isHomogeneous_C _ r, by simp⟩

private def series_subalgebra (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | plane_parametrization_condition X y}
  mul_mem' := plane_parametrization_mul_1
  add_mem' := plane_parametrization_add
  algebraMap_mem' := plane_parametrization_algebra_map X

private lemma plane_parametrization_of_membership {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (h : y ∈ exists_lift_of_reduction X) : plane_parametrization_condition X y :=
  Algebra.adjoin_le (S := series_subalgebra X) (fun _ h => h) h

end Regular


section ideal_growth_bound

variable {E : Type} [Field E]

private def laurent_term_condition (o : ℤ) (a : E) (y : E⸨X⸩) : Prop := y.coeff o = a ∧ ∀ n < o, y.coeff n = 0

private lemma laurent_term_condition.eq {o : ℤ} {a : E} {y : E⸨X⸩} (h : laurent_term_condition o a y) (ha : a ≠ 0) :
    y ≠ 0 ∧ y.order = o ∧ y.leadingCoeff = a := by
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hle : y.order ≤ o := HahnSeries.order_le_of_coeff_ne_zero (h.1.symm ▸ ha)
  have has_independent_restrictions : o ≤ y.order := by
    by_contra hlt
    exact hy (HahnSeries.coeff_order_eq_zero.1 (h.2 _ (lt_of_not_ge hlt)))
  have ho : y.order = o := le_antisymm hle has_independent_restrictions
  exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩

private lemma laurent_leading_term_spec (y : E⸨X⸩) : laurent_term_condition y.order y.leadingCoeff y :=
  ⟨HahnSeries.leadingCoeff_eq.symm, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

private lemma laurent_term_condition.mul {o o' : ℤ} {a b : E} {y z : E⸨X⸩} (hy : laurent_term_condition o a y) (hz : laurent_term_condition o' b z) (ha : a ≠ 0)
    (hb : b ≠ 0) : laurent_term_condition (o + o') (a * b) (y * z) := by
  obtain ⟨hy0, hyo, uniform_points_of_field_descent⟩ := hy.eq ha
  obtain ⟨h_loc_8439, h_ne_208, h_le_1280⟩ := hz.eq hb
  have h := laurent_leading_term_spec (y * z)
  rwa [HahnSeries.order_mul hy0 h_loc_8439, HahnSeries.leadingCoeff_mul, hyo, h_ne_208, uniform_points_of_field_descent, h_le_1280] at h

private lemma laurent_term_condition.pow {k : ℕ} {y : E⸨X⸩} (hy : laurent_term_condition (-(k : ℤ)) 1 y) (j : ℕ) :
    laurent_term_condition (-((k * j : ℕ) : ℤ)) 1 (y ^ j) := by
  induction j with
  | zero => exact ⟨by simp, fun n hn => by simp only [Nat.mul_zero, Nat.cast_zero, neg_zero] at hn; simp [HahnSeries.coeff_one, hn.ne]⟩
  | succ j ih =>
    have h := ih.mul hy one_ne_zero one_ne_zero
    have e : (-((k * (j + 1) : ℕ) : ℤ)) = -((k * j : ℕ) : ℤ) + -(k : ℤ) := by push_cast; ring
    rw [mul_one] at h
    rw [pow_succ, e]
    exact h

private lemma laurent_term_condition.leading_term_add_of_vanish {o : ℤ} {a : E} {y w : E⸨X⸩} (h : laurent_term_condition o a y) (hw : ∀ n ≤ o, w.coeff n = 0) :
    laurent_term_condition o a (y + w) :=
  ⟨by rw [HahnSeries.coeff_add, h.1, hw o le_rfl, add_zero], fun n hn => by
    rw [HahnSeries.coeff_add, h.2 n hn, hw n hn.le, add_zero]⟩

private lemma laurent_condition_of_order {k : ℕ} {y : E⸨X⸩} (hy : laurent_series_condition k y) : laurent_term_condition (-(k : ℤ)) 1 y := hy

private lemma leading_term_aeval_of_pole {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : laurent_series_condition k y) (P : Polynomial E) :
    laurent_term_condition (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [← laurent_series_smul_eq_mul]
  have htop : laurent_term_condition (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (P.coeff P.natDegree • y ^ P.natDegree) := by
    have h := (laurent_condition_of_order hy).pow P.natDegree
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_smul, h.1, smul_eq_mul, mul_one, Polynomial.coeff_natDegree]
    · rw [HahnSeries.coeff_smul, h.2 n hn, smul_zero]
  refine htop.leading_term_add_of_vanish fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : k * j < k * P.natDegree := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hk
  have : ((k * j : ℕ) : ℤ) < ((k * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hj'
  rw [HahnSeries.coeff_smul, ((laurent_condition_of_order hy).pow j).2 n (by linarith), smul_zero]

private lemma index_eq_of_weighted_eq {K : ℕ} (hK : 0 < K) {i j : Fin K} {d d' : ℕ}
    (h : -((K * d : ℕ) : ℤ) + -(((K + 1) * (i : ℕ) : ℕ) : ℤ) = -((K * d' : ℕ) : ℤ) + -(((K + 1) * (j : ℕ) : ℕ) : ℤ)) :
    i = j := by
  push_cast at h
  have hij : ((i : ℕ) : ℤ) - (j : ℕ) = K * ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) := by linear_combination (-1 : ℤ) * h
  have hi : ((i : ℕ) : ℤ) < K := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℤ) < K := by exact_mod_cast j.2
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm : (d' : ℤ) - d - (i : ℕ) + (j : ℕ) = 0 := by
    rcases lt_trichotomy ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  rw [hm, mul_zero] at hij
  exact Fin.ext (by omega)

private lemma sum_polynomial_mul_powers_ne_zero {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : laurent_series_condition (2 * g) y)
    (hz : laurent_series_condition (2 * g + 1) z) (P : Fin (2 * g) → Polynomial E) (hP : ∃ i, P i ≠ 0) :
    ∑ i, Polynomial.aeval y (P i) * z ^ (i : ℕ) ≠ 0 := by
  classical
  set o : Fin (2 * g) → ℤ := fun i =>
    -((2 * g * (P i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) with ho
  have hlead : ∀ i, P i ≠ 0 → laurent_term_condition (o i) ((P i).leadingCoeff * 1) (Polynomial.aeval y (P i) * z ^ (i : ℕ)) :=
    fun i hi => (leading_term_aeval_of_pole (by omega) hy (P i)).mul ((laurent_condition_of_order hz).pow i)
      (Polynomial.leadingCoeff_ne_zero.2 hi) one_ne_zero
  set s := Finset.univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i₀, h_mem_1645, stable_subspace_of_commuting_span⟩ := s.exists_min_image o hs
  have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.1 h_mem_1645).2
  intro hsum
  have hc := congrArg (fun w : E⸨X⸩ => w.coeff (o i₀)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [(hlead i₀ hi₀).1, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.2 hi₀ hc
  · intro i _ eva_108
    by_cases hi : P i = 0
    · simp [hi]
    · refine (hlead i hi).2 _ (lt_of_le_of_ne (stable_subspace_of_commuting_span i (by simp [s, hi])) fun heq => eva_108 ?_)
      exact (index_eq_of_weighted_eq (by omega) heq).symm
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end ideal_growth_bound

section Generators

variable {E : Type} [Field E]

private lemma pole_generators_of_pair_decomposition (cells : CoreHypotheses) {g : ℕ} (hg : 0 < g) (C : FixedPairDecomposition E g) (hC : C.theta_value_entry_nonvanishing)
    {A : Subalgebra E E⸨X⸩} (h_loc_1261 : C.ring = A) {y z : E⸨X⸩} (hy : y ∈ A) (hz : z ∈ A) (h_loc_22616 : laurent_series_condition (2 * g) y)
    (h_le_1494 : laurent_series_condition (2 * g + 1) z) {a : E⸨X⸩} (ha : a ∈ A) :
    ∃ r ∈ Algebra.adjoin E {y}, r ≠ 0 ∧ r * a ∈ Algebra.adjoin E {y, z} := by
  classical
  set y' : A := ⟨y, hy⟩
  set z' : A := ⟨z, hz⟩
  obtain ⟨hfin, hrank⟩ := ((cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence E g A).2 C hC h_loc_1261).2.2 (2 * g) y' h_loc_22616 (by omega)
  set S := Algebra.adjoin E {y'}
  let v : Fin (2 * g + 1) → A := Fin.cons ⟨a, ha⟩ (fun i : Fin (2 * g) => z' ^ (i : ℕ))
  have wed_100 : ¬ LinearIndependent S v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hrank, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 wed_100
  rw [Fin.sum_univ_succ] at hc
  have com_102 : ∀ (s : S) (w : A), ((s • w : A) : E⸨X⸩) = ((s : A) : E⸨X⸩) * w := fun s w => rfl
  have hc' := congrArg (fun w : A => (w : E⸨X⸩)) hc
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, com_102] at hc'
  have hmem : ∀ s : S, ((s : A) : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro s
    have is_unit_of_matrix_base_change : S.map A.val = Algebra.adjoin E {y} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← is_unit_of_matrix_base_change]
    exact ⟨s, s.2, rfl⟩
  have eva_108 : ∀ s : S, s ≠ 0 → ((s : A) : E⸨X⸩) ≠ 0 := fun s hs h =>
    hs (Subtype.ext (Subtype.ext h))
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hz' : z ∈ Algebra.adjoin E {y, z} := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h0 : c 0 ≠ 0 := by
    intro h0
    rw [h0] at hc'
    simp only [ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hP : ∀ j : Fin (2 * g), ∃ P : Polynomial E, Polynomial.aeval y P = ((c j.succ : A) : E⸨X⸩) := by
      intro j
      have := hmem (c j.succ)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      exact this
    choose P hP using hP
    refine sum_polynomial_mul_powers_ne_zero hg h_loc_22616 h_le_1494 P ?_ ?_
    · induction i using Fin.cases with
      | zero => exact absurd h0 hi
      | succ j =>
        refine ⟨j, fun h_loc_21592 => eva_108 _ hi ?_⟩
        rw [← hP j, h_loc_21592, map_zero]
    · rw [← hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [v, z']
  refine ⟨((c 0 : A) : E⸨X⸩), hmem _, eva_108 _ h0, ?_⟩
  have hra : ((c 0 : A) : E⸨X⸩) * a = -∑ j : Fin (2 * g), ((c j.succ : A) : E⸨X⸩) * z ^ (j : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← hc']
    simp [v, z']
  rw [hra]
  exact neg_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hsub (hmem _)) (pow_mem hz' _))

theorem normalized_gap_basis_linear_form (cells : CoreHypotheses) {g : ℕ} (hg : 0 < g) {G : CommonFormallyEtaleHypersurfaceChart E} {x : Fin 3 → E}
    {X : Fin 3 → E⸨X⸩} {ρ : E⸨X⸩} (hX : etale_chart_series_condition G x X ρ) (C : FixedPairDecomposition E g) (hC : C.theta_value_entry_nonvanishing) (h_loc_1261 : C.ring = exists_lift_of_reduction X)
    (l : Fin 3 → E) (hl : ∑ i, l i * x i = 0) (h_diff_62 : ∑ i, l i • X i ≠ 0) (c : E⸨X⸩) (hc : c ≠ 0)
    (h_subset_83 : ∀ j, c * X j ∈ exists_lift_of_reduction X) (y z : E⸨X⸩) (hy : y ∈ exists_lift_of_reduction X) (hz : z ∈ exists_lift_of_reduction X)
    (h_loc_22616 : laurent_series_condition (2 * g) y) (h_le_1494 : laurent_series_condition (2 * g + 1) z) :
    ∃ (c' : E⸨X⸩) (n : ℕ) (H H' : CommonFormallyEtaleHypersurfaceChart E), c' ≠ 0 ∧ (∀ j, c' * X j ∈ Algebra.adjoin E {y, z}) ∧
      H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X H' ≠ 0 ∧ y * aeval X H' = z * aeval X H := by
  classical
  have h_loc_8439 : z ≠ 0 := fun h => by simp [h, laurent_series_condition] at h_le_1494
  have hl' : ∑ i, l i * (X i).coeff 0 = 0 := by simpa [fun i => (hX.2.1 i).1] using hl
  obtain ⟨n, IrreducibleChartCriterion, h_mem_1209, h_loc_3987⟩ := plane_parametrization_of_membership hy l hl'
  obtain ⟨m, BoundedAlgebraicInteger, h_loc_9833, h_mem_2001⟩ := plane_parametrization_of_membership hz l hl'
  choose r hr hr0 hra using fun j => pole_generators_of_pair_decomposition cells hg C hC h_loc_1261 hy hz h_loc_22616 h_le_1494 (h_subset_83 j)
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  refine ⟨(∏ k, r k) * c, n + m, IrreducibleChartCriterion * auxiliary_graph_polynomial l ^ m, BoundedAlgebraicInteger * auxiliary_graph_polynomial l ^ n,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hc, fun j => ?_,
    h_mem_1209.mul (auxiliary_pow_homogeneous l m), ?_, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : r j * (∏ k ∈ Finset.univ.erase j, r k) * c * X j =
        (∏ k ∈ Finset.univ.erase j, r k) * (r j * (c * X j)) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun k _ => hsub (hr k)) (hra j)
  · rw [add_comm]
    exact h_loc_9833.mul (auxiliary_pow_homogeneous l n)
  · rw [map_mul, map_pow, aeval_reindexed_sum_variables, ← h_mem_2001]
    exact mul_ne_zero (mul_ne_zero h_loc_8439 (pow_ne_zero _ h_diff_62)) (pow_ne_zero _ h_diff_62)
  · rw [map_mul, map_pow, map_mul, map_pow, aeval_reindexed_sum_variables, ← h_loc_3987, ← h_mem_2001]
    ring

end Generators

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.PolynomialProjection
