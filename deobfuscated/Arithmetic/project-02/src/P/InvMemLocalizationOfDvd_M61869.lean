import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem w_arith.V.SchemeSetting_1
open Hyperbolic_1 (Dominates_1)

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem dominates_div {κ : Type} {g : κ → K} {f : K} (h : Dominates_1 k g f) (c : K) :
    Dominates_1 k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem dominates_of_mem_span {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (wed_100 : ∀ i, Dominates_1 k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : Dominates_1 k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := wed_100 i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem adjoin_ratios_append_eq {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    adjoin_ratios_of_span k (Fin.append ζ w) t = adjoin_ratios_of_span k w t := by
  unfold adjoin_ratios_of_span
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

private theorem localization_bound_dominates_base (A : Subalgebra k K) (s : K) : A ≤ localization_relation_of_weighted_sum_eq_zero A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem inv_mem_localization_of_dvd (A : Subalgebra k K) (s : K) : s⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem localization_away_le_mul {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (exc_101 : t ≠ 0) :
    localization_relation_of_weighted_sum_eq_zero A s ≤ localization_relation_of_weighted_sum_eq_zero A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ exc_101, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (localization_bound_dominates_base A _ ht) (inv_mem_localization_of_dvd A _)
  · exact localization_bound_dominates_base A _ hx

private theorem localization_away_away_eq_mul {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (exc_101 : t ≠ 0) : localization_relation_of_weighted_sum_eq_zero (localization_relation_of_weighted_sum_eq_zero A s) t = localization_relation_of_weighted_sum_eq_zero A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact localization_away_le_mul hs hs0 (inv_mem_localization_of_dvd A t)
    · exact localization_away_le_mul ht exc_101 hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (localization_bound_dominates_base _ _ (inv_mem_localization_of_dvd A s)) (inv_mem_localization_of_dvd _ t)
    · exact localization_bound_dominates_base _ _ (localization_bound_dominates_base A s hx)

private theorem coe_ne_zero_of_not_mem_prime {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem exists_common_localization {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ localization_at_prime_1 A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ localization_relation_of_weighted_sum_eq_zero A t := by
  classical
  choose s hs finite_place_sum_of_projective_image using hf
  have height_bound_prod : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, height_bound_prod, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (finite_place_sum_of_projective_image i)
  have eva_108 := coe_ne_zero_of_not_mem_prime q height_bound_prod
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (localization_bound_dominates_base A _ hA) (inv_mem_localization_of_dvd A _)

private theorem weighted_sum_condition.indexed_sum_condition.mono {P : weighted_sum_condition K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.indexed_sum_condition S z a l) :
    P.indexed_sum_condition T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem weighted_sum_condition.indexed_sum_condition.exists_rational_specialization_ring {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : weighted_sum_condition K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.indexed_sum_condition (localization_at_prime_1 A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.indexed_sum_condition (localization_relation_of_weighted_sum_eq_zero A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, wed_100, h_mem_1658⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ localization_at_prime_1 A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := exists_common_localization q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact h_mem_1658
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases wed_100 with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem valuation_derivative_restriction : differential_atlas_condition := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, h_arg_12454⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, h_arg_6746, hch⟩ := h.intermediate_field_ideal_condition_6 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      AnalyticGroupCoordinatesAtOne (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.indexed_sum_condition R z a l) fun b q hq => by
      obtain ⟨eval2_smul_of_is_homogeneous, hlocal⟩ := h_arg_12454 b
      obtain ⟨z, a, l, hz, h_loc_15316⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.eventually_transfer_to_alg_closed_fields k K n (0 + 2) ![0, 1] (Y.exists_chart_for_parameter_fiber b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := h_loc_15316.exists_rational_specialization_ring q
      have hu0 := coe_ne_zero_of_not_mem_prime q hu
      have exc_101 := coe_ne_zero_of_not_mem_prime q ht
      have hut : ((u * t : Y.exists_chart_for_parameter_fiber b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.exists_chart_for_parameter_fiber b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 exc_101)).2.1 eval2_smul_of_is_homogeneous
      · rw [hut, ← localization_away_away_eq_mul u.2 t.2 hu0 exc_101]
        exact (h.away k K (localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber b) u) t (localization_bound_dominates_base _ _ t.2) exc_101).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => localization_away_le_mul u.2 hu0 hx
  obtain ⟨ζ, h_arg_6076, prime_measure_eq_1, h_arg_10038, h_arg_9091⟩ := h.homogeneous_ideal_dependence k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.aev_100 k K n).1 _ h_arg_10038
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := h_arg_6746 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_loc_4452 : ∀ i, Dominates_1 k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using h_arg_9091 j
  have hlo_119 : ∀ i, Dominates_1 k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine dominates_of_mem_span h_arg_6746 ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h_arg_6076 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, adjoin_ratios_of_span k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = adjoin_ratios_of_span k w (w (s b)) := by
    intro b
    rw [← adjoin_ratios_append_eq w ζ h_arg_6076 (w (s b))]
    unfold adjoin_ratios_of_span
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ prime_measure_eq_1]
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
    D := D
    one := by simp only [Fin.append_left]; exact div_self prime_measure_eq_1
    basis := by simpa only [Fin.append_left] using h_arg_10038
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) prime_measure_eq_1
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ prime_measure_eq_1, div_one] at h3
    dom := fun i => ⟨by
        convert dominates_div (h_loc_4452 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert dominates_div (hlo_119 i) (ζ 0) using 1
        funext j
        simp⟩
    exists_chart_for_parameter_fiber := fun b => by
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.indexed_sum_condition (adjoin_ratios_of_span k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end w_arith.PolynomialLinearAlgebra_1.Cone
