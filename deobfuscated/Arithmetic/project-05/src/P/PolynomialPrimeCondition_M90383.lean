module
public import P.PrimePolynomialBoundOfAuxiliaryEstimat_M55174

@[expose] public section

namespace Corollaries_1

open Polynomial power_nonresonance

private lemma squarefree_nat_abs_of_degree_two {a : ℤ} (ha : integer_degree_condition_1 2 a) :
    Squarefree a.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  apply ha.2 x hx
  have : ((x * x : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hdvd
  simpa [pow_two] using this

private lemma eq_of_square_product {a b : ℤ} (ha : integer_degree_condition_1 2 a)
    (hb : integer_degree_condition_1 2 b) (hab : IsSquare (a * b)) : a = b := by
  obtain ⟨r, hr⟩ := hab
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.1
  have analytic_polynomial_condition_of_special_linear : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.1
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, mul_zero] at hr
    exact mul_ne_zero ha.1 hb.1 hr
  have log_height_nat_cast_le_finrank_mul : a.natAbs * b.natAbs = r.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hr]
  have hsa := squarefree_nat_abs_of_degree_two ha
  have qua_113 := squarefree_nat_abs_of_degree_two hb
  have habs : a.natAbs = b.natAbs := by
    apply Nat.eq_of_factorization_eq ha0 analytic_polynomial_condition_of_special_linear
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) log_height_nat_cast_le_finrank_mul
    simp only [Nat.factorization_mul ha0 analytic_polynomial_condition_of_special_linear, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    have h1 := hsa.natFactorization_le_one p
    have h2 := qua_113.natFactorization_le_one p
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    have house_nonneg_1 : 0 ≤ a * b := hr ▸ mul_self_nonneg r
    have hpos : 0 < b * b := mul_self_pos.mpr hb.1
    rw [h] at house_nonneg_1
    linarith [neg_mul b b]

private lemma card_eval_fiber_le_nat_degree {f : ℤ[X]} (exists_weighted_homogeneous_monic_relation : 1 ≤ f.natDegree)
    (A : Finset ℕ) (v : ℤ) :
    (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card ≤ f.natDegree := by
  classical
  have eva_108 : f - C v ≠ 0 := by
    intro h
    have : (f - C v).natDegree = f.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at this
    omega
  calc (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card
      = ((A.filter fun m : ℕ => f.eval (m : ℤ) = v).image (fun m : ℕ => (m : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ (f - C v).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
        have h_cont_63 := (Finset.mem_filter.mp hm).2
        rw [Multiset.mem_toFinset, mem_roots eva_108, IsRoot.def, eval_sub, eval_C, h_cont_63, sub_self]
    _ ≤ (f - C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C v).natDegree := card_roots' _
    _ = f.natDegree := natDegree_sub_C

private lemma card_le_mul_card_fiber_minima {T : Finset ℕ} {g : ℕ → ℤ} {D : ℕ}
    (hlo_133 : ∀ v : ℤ, (T.filter fun m => g m = v).card ≤ D) :
    T.card ≤ D * (T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m).card := by
  classical
  set s := T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m
  have hsub : T ⊆ s.biUnion fun n => T.filter fun m => g m = g n := by
    intro m hm
    set F := T.filter fun k => g k = g m
    have hF : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have hk := Finset.min'_mem F hF
    have h_mem_1543 := (Finset.mem_filter.mp hk).1
    have h_lt_130 := (Finset.mem_filter.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨F.min' hF, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨h_mem_1543, fun m' hm' hg => ?_⟩
      exact Finset.min'_le F m' (Finset.mem_filter.mpr ⟨hm', hg.trans h_lt_130⟩)
    · exact Finset.mem_filter.mpr ⟨hm, h_lt_130.symm⟩
  calc T.card ≤ (s.biUnion fun n => T.filter fun m => g m = g n).card :=
        Finset.card_le_card hsub
    _ ≤ s.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun n _ => hlo_133 (g n)
    _ = D * s.card := Nat.mul_comm _ _

open scoped Classical in
theorem polynomial_prime_condition_10 : polynomial_prime_hypothesis_4 := by
  intro N₀ D hL f hsep exists_weighted_homogeneous_monic_relation H hH hfix N hN₀
  set T := (Finset.Icc 1 N).filter fun n : ℕ => integer_degree_condition_1 2 (f.eval (n : ℤ))
  set s : Finset ℕ :=
    T.filter fun n : ℕ => ∀ m : ℕ, m ∈ T → f.eval (m : ℤ) = f.eval (n : ℤ) → n ≤ m
  have h_loc_23778 : s ⊆ T := Finset.filter_subset _ _
  have h_loc_20356 : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hme_109 : ∀ n : ℕ, n ∈ s → integer_degree_condition_1 2 (f.eval (n : ℤ)) := fun n hn =>
    (Finset.mem_filter.mp (h_loc_23778 hn)).2
  have hcard : T.card ≤ f.natDegree * s.card :=
    card_le_mul_card_fiber_minima fun v => card_eval_fiber_le_nat_degree exists_weighted_homogeneous_monic_relation T v
  refine ⟨s, h_loc_23778.trans h_loc_20356, ?_, fun n hn => (hme_109 n hn).1, ?_⟩
  · have hd : (0 : ℝ) < f.natDegree := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    have h1 : (N : ℝ) / D f.natDegree H ≤ T.card := hL f hsep H hH hfix N hN₀
    have h2 : (T.card : ℝ) ≤ f.natDegree * s.card := by exact_mod_cast hcard
    change ((N : ℝ) / ((f.natDegree * D f.natDegree H : ℕ) : ℝ)) ≤ s.card
    rw [Nat.cast_mul, mul_comm, ← div_div, div_le_iff₀ hd]
    linarith
  · intro m hm n hn hmn hsq
    have heq := eq_of_square_product (hme_109 m hm) (hme_109 n hn) hsq
    have stable_subspace_of_commuting_span := (Finset.mem_filter.mp hm).2
    have h_loc_12570 := (Finset.mem_filter.mp hn).2
    exact hmn (le_antisymm (stable_subspace_of_commuting_span n (h_loc_23778 hn) heq.symm) (h_loc_12570 m (h_loc_23778 hm) heq))

end Corollaries_1
