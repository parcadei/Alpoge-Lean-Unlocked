module
public import P.ProjectiveImageCriterion_M60333

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 MvPolynomial

namespace invariant_family_of_regular_differentials

variable (P : Pair)

theorem generic_point_ratio_mul (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    generic_point_compatibility P b (p * p') = generic_point_compatibility P b p * generic_point_compatibility P b p' := map_mul _ _ _

theorem generic_point_map_pow (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    generic_point_compatibility P b (p ^ e) = generic_point_compatibility P b p ^ e := map_pow _ _ _

theorem generic_point_compatibility_add (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    generic_point_compatibility P b (p + p') = generic_point_compatibility P b p + generic_point_compatibility P b p' := map_add _ _ _

theorem generic_point_int_constant (b : Fin (P.M + 1)) (z : ℤ) : generic_point_compatibility P b (C z) = z := by
  simp [generic_point_compatibility]

theorem affine_ratio_eval_mem (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : generic_point_compatibility P b p ∈ P.exists_chart_for_parameter_fiber b := by
  have h : generic_point_compatibility P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem exists_positive_generic_point_multiple (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.exists_chart_for_parameter_fiber b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, generic_point_compatibility P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, generic_point_compatibility P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [generic_point_ratio_mul, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [generic_point_compatibility_add, generic_point_ratio_mul, generic_point_ratio_mul, generic_point_int_constant, generic_point_int_constant, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [generic_point_int_constant, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.exists_chart_for_parameter_fiber b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [generic_point_compatibility]⟩)
  exact hle hy

theorem exists_pos_common_chart_denominator {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.exists_chart_for_parameter_fiber (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, generic_point_compatibility P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => exists_positive_generic_point_multiple P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [generic_point_ratio_mul, generic_point_int_constant, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem chart_fiber_condition_zero (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)) : P.chart_fiber_condition b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.exists_chart_for_parameter_fiber b).zero_mem⟩

theorem exists_common_chart_denominator_1 {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b))
    (y : ι → P.K) (hy : ∀ i, P.chart_fiber_condition b q (y i)) :
    ∃ s : P.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.exists_chart_for_parameter_fiber b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.exists_chart_for_parameter_fiber b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem fin_sum_eq_of_tail_zero {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem exists_chart_denominator_outside_prime {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.is_regular_differential m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)) :
    ∃ s : P.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, generic_point_compatibility P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, generic_point_compatibility P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', generic_point_compatibility P b (C i a) * ∏ l, P.der_117 (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          generic_point_compatibility P b (S * P.g j ^ n) * U a l i = generic_point_compatibility P b p ∧
          generic_point_compatibility P b (S * P.g j ^ n) * (U a l i)⁻¹ = generic_point_compatibility P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.chart_fiber_condition b q (generic_point_compatibility P b (P.g j) ^ n * u i a e i') ∧
      P.chart_fiber_condition b q (generic_point_compatibility P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose eva_108 n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => generic_point_compatibility P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => generic_point_compatibility P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.chart_fiber_condition b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.chart_fiber_condition b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, chart_fiber_condition_zero P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, h_arg_10646⟩ := exists_common_chart_denominator_1 P b q y hy
  obtain ⟨E, hE, p, hp⟩ := exists_pos_common_chart_denominator P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, h_arg_10646 z])
  have hS : generic_point_compatibility P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, generic_point_compatibility P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let ChainMatrixConditions : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let eva_110 : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let IsUniformizer_1 : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then eva_110 (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, affine_ratio_eval_mem P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, ChainMatrixConditions, IsUniformizer_1, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, affine_ratio_eval_mem P b (p none)⟩ : P.exists_chart_for_parameter_fiber b) = (E : P.exists_chart_for_parameter_fiber b) * s₀ :=
      Subtype.ext (by show generic_point_compatibility P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have h_loc_22855 : IsUnit (E : P.exists_chart_for_parameter_fiber b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.exists_chart_for_parameter_fiber b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h h_loc_22855)
    · exact hs₀ h
  · intro T' hT' i
    have house_zero_2 : ∀ a, Fintype.card ι ≤ a → generic_point_compatibility P b (ChainMatrixConditions i a) * ∏ l, P.der_117 (IsUniformizer_1 a l) = 0 := by
      intro a ha
      simp [ChainMatrixConditions, not_lt.2 ha, generic_point_compatibility]
    rw [fin_sum_eq_of_tail_zero hT' (fun a => generic_point_compatibility P b (ChainMatrixConditions i a) * ∏ l, P.der_117 (IsUniformizer_1 a l)) house_zero_2]
    calc generic_point_compatibility P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.der_117 (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.der_117 (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), generic_point_compatibility P b (ChainMatrixConditions i a) * ∏ l, P.der_117 (IsUniformizer_1 a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : ChainMatrixConditions i (e x) = p (some (Sum.inl (i, x))) := by simp only [ChainMatrixConditions, dif_pos hlt, hx]
          have hU : IsUniformizer_1 (e x) = eva_110 x := by simp only [IsUniformizer_1, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, eva_110, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : IsUniformizer_1 a = eva_110 (e.symm ⟨a, h⟩) := by simp only [IsUniformizer_1, dif_pos h]
      rw [hU]
      refine ⟨eva_108 _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, generic_point_ratio_mul, generic_point_map_pow, hS]
        simp only [y, eva_110, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, generic_point_ratio_mul, generic_point_map_pow, hS]
        simp only [y, eva_110, Sum.elim_inr]
        ring
    · have hU : IsUniformizer_1 a = fun _ _ => 1 := by simp only [IsUniformizer_1, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end invariant_family_of_regular_differentials

open invariant_family_of_regular_differentials in
theorem number_field_specialization_holds : invariant_family_of_regular_differentials := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U parabolic_lie_automorphism_exp_of_nilpotent_ad hunit using fun b q => exists_chart_denominator_outside_prime P hf b q
  have bounded_field_representation_one : ∀ b, ∃ c : PrimeSpectrum (P.exists_chart_for_parameter_fiber b) →₀ P.exists_chart_for_parameter_fiber b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra eva_108
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ eva_108
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.exists_chart_for_parameter_fiber b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using bounded_field_representation_one
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := exists_pos_common_chart_denominator P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ compact_product_measure_estimate := Fintype.card ι
            valuation_monomial_lt_comparison := Finset.univ.sup fun x : ι => T x.1 x.2
            exists_chart_for_parameter_fiber := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then generic_point_compatibility P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.exists_chart_for_parameter_fiber b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, generic_point_compatibility P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have h_loc_14595 : generic_point_compatibility P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [generic_point_ratio_mul, h_loc_14595, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact parabolic_lie_automorphism_exp_of_nilpotent_ad _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end w_arith.V.AffineRatioCover
