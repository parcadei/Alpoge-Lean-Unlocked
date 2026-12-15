import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialSubspace
open w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {K : Type} [Field K]

def pole_orders (A : Subalgebra K K⸨X⸩) : Set ℕ := {k | ∃ f ∈ A, f.order = -(k : ℤ)}

def laurent_basis_condition (A : Subalgebra K K⸨X⸩) (j : ℕ) (e : K⸨X⸩) : Prop :=
  e ∈ A ∧ (∀ n < -(j : ℤ), e.coeff n = 0) ∧ e.coeff (-(j : ℤ)) = 1 ∧
    ∀ i ∈ pole_orders A, i ≠ j → e.coeff (-(i : ℤ)) = 0

theorem order_and_leading_coeff {x : K⸨X⸩} {m : ℤ} (hei_109 : ∀ n < m, x.coeff n = 0)
    (hm : x.coeff m ≠ 0) : x.order = m := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hm rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (hei_109 _ h)

theorem zero_mem_pole_orders (A : Subalgebra K K⸨X⸩) : 0 ∈ pole_orders A := by
  exact ⟨1, A.one_mem, by simp⟩

theorem exists_of_mem_pole_orders {A : Subalgebra K K⸨X⸩} {k : ℕ}
    (hk : k ∈ pole_orders A) : ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
  obtain ⟨f, hf, hfo⟩ := hk
  by_cases h0 : f = 0
  · subst h0
    have matrix_comparison_of_local_data : (k : ℤ) = 0 := by simpa using hfo.symm
    exact ⟨1, A.one_mem, one_ne_zero, by simp [matrix_comparison_of_local_data]⟩
  · exact ⟨f, hf, h0, hfo⟩

theorem pole_orders_add {A : Subalgebra K K⸨X⸩} {i j : ℕ} (hi : i ∈ pole_orders A)
    (hj : j ∈ pole_orders A) : i + j ∈ pole_orders A := by
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral, hfo⟩ := exists_of_mem_pole_orders hi
  obtain ⟨h, hh, log_height_linear_family, h_loc_2362⟩ := exists_of_mem_pole_orders hj
  refine ⟨f * h, A.mul_mem hf hh, ?_⟩
  rw [HahnSeries.order_mul eq_zero_of_rat_mul_integral log_height_linear_family, hfo, h_loc_2362]
  push_cast
  ring

theorem eq_zero_of_pole_coeff_zero {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {z : K⸨X⸩} (hz : z ∈ A) (N : ℕ) (hei_109 : ∀ n < -(N : ℤ), z.coeff n = 0)
    (hmid : ∀ i ≤ N, i ∈ pole_orders A → z.coeff (-(i : ℤ)) = 0) : z = 0 := by
  by_contra h0
  have h_loc_11950 := hA z hz
  have eva_108 : z.coeff z.order ≠ 0 := (mt HahnSeries.coeff_order_eq_zero.mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.order = -(k : ℤ) := ⟨(-z.order).toNat, by omega⟩
  have h_loc_21313 : k ≤ N := by
    by_contra hlt
    exact eva_108 (hei_109 _ (by omega))
  exact eva_108 (by rw [hk]; exact hmid k h_loc_21313 ⟨z, hz, hk⟩)

theorem exists_pole_order_witness (A : Subalgebra K K⸨X⸩) (j : ℕ) (hj : j ∈ pole_orders A) :
    ∃ e, laurent_basis_condition A j e := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose! E hE using ih
  obtain ⟨h, weighted_polynomial_element_1, log_height_linear_family, h_loc_2362⟩ := exists_of_mem_pole_orders hj
  have hc : h.coeff (-(j : ℤ)) ≠ 0 := by rw [← h_loc_2362]; exact (mt HahnSeries.coeff_order_eq_zero.mp log_height_linear_family)
  set c := h.coeff (-(j : ℤ))
  have h_lt_1161 : ∀ n < -(j : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (h_loc_2362 ▸ hn)
  set T := (Finset.range j).filter (· ∈ pole_orders A)
  have hT : ∀ i ∈ T, i < j ∧ i ∈ pole_orders A := fun i hi => by
    simp only [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  set e := c⁻¹ • h - ∑ i ∈ T, (c⁻¹ * h.coeff (-(i : ℤ))) • E i
  have hcoeff : ∀ n, e.coeff n = c⁻¹ * h.coeff n - ∑ i ∈ T, c⁻¹ * h.coeff (-(i : ℤ)) * (E i).coeff n := by
    intro n
    simp [e, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  have hei_109 : ∀ n < -(j : ℤ), e.coeff n = 0 := by
    intro n hn
    rw [hcoeff, h_lt_1161 n hn, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hE i (hT i hi).1 (hT i hi).2).2.1 n (by have := (hT i hi).1; omega), mul_zero]
  refine ⟨e, ?_, hei_109, ?_, ?_⟩
  · refine A.sub_mem (smul_mem_subalgebra A _ weighted_polynomial_element_1) (A.sum_mem fun i hi => ?_)
    exact smul_mem_subalgebra A _ (hE i (hT i hi).1 (hT i hi).2).1
  · rw [hcoeff, inv_mul_cancel₀ hc]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [(hE i (hT i hi).1 (hT i hi).2).2.2.2 j hj (by have := (hT i hi).1; omega), mul_zero]]
    simp
  · intro i' hi' eva_108
    rcases lt_or_gt_of_ne eva_108 with hlt | hgt
    · have h_mem_1211 : i' ∈ T := by simp [T, hlt, hi']
      rw [hcoeff, Finset.sum_eq_single i']
      · rw [(hE i' hlt hi').2.2.1]; ring
      · intro b hb hb'
        rw [(hE b (hT b hb).1 (hT  b hb).2).2.2.2 i' hi' (Ne.symm hb'), mul_zero]
      · intro h; exact absurd h_mem_1211 h
    · exact hei_109 _ (by omega)

theorem gap_basis_expansion_of_coeff_vanishing {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {E : ℕ → K⸨X⸩} (hE : ∀ j ∈ pole_orders A, laurent_basis_condition A j (E j)) {v : K⸨X⸩} (wed_100 : v ∈ A)
    (N : ℕ) (hei_109 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v = ∑ j ∈ (Finset.range (N + 1)).filter (· ∈ pole_orders A), v.coeff (-(j : ℤ)) • E j := by
  set F := (Finset.range (N + 1)).filter (· ∈ pole_orders A)
  have hF : ∀ j ∈ F, j ≤ N ∧ j ∈ pole_orders A := fun j hj => by
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hcoeff : ∀ n, (v - ∑ j ∈ F, v.coeff (-(j : ℤ)) • E j).coeff n =
      v.coeff n - ∑ j ∈ F, v.coeff (-(j : ℤ)) * (E j).coeff n := by
    intro n
    simp [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  refine (sub_eq_zero.mp (eq_zero_of_pole_coeff_zero hA ?_ N ?_ ?_))
  · exact A.sub_mem wed_100 (A.sum_mem fun j hj => smul_mem_subalgebra A _ (hE j (hF j hj).2).1)
  · intro n hn
    rw [hcoeff, hei_109 n hn, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hE j (hF j hj).2).2.1 n (by have := (hF j hj).1; omega), mul_zero]
  · intro i hi h_loc_1265
    have h_loc_24406 : i ∈ F := by simp [F, h_loc_1265]; omega
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [(hE i h_loc_1265).2.2.1]; ring
    · intro b hb hb'
      rw [(hE b (hF b hb).2).2.2.2 i h_loc_1265 (Ne.symm hb'), mul_zero]
    · intro h; exact absurd h_loc_24406 h

theorem exists_lower_coeff_cutoff {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {v : K⸨X⸩} (wed_100 : v ∈ A) : ∃ N : ℕ, ∀ n < -(N : ℤ), v.coeff n = 0 := by
  refine ⟨(-v.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have := hA v wed_100
  omega

theorem mem_pole_orders_of_twice_genus_le {A : Subalgebra K K⸨X⸩} {g : ℕ}
    (h_loc_11985 : {k : ℕ | k ∉ pole_orders A}.encard = g) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∈ pole_orders A := by
  by_contra h_loc_24641
  let φ : ℕ → ℕ := fun i => if i ∈ pole_orders A then k - i else i
  have hmaps : ∀ i ∈ Finset.range (g + 1), φ i ∈ {k : ℕ | k ∉ pole_orders A} := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i ∈ pole_orders A
    · have hφ : φ i = k - i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      intro hki
      apply h_loc_24641
      have := pole_orders_add h            hki
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have hφ : φ i = i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      exact h
  have hinj : Set.InjOn φ ↑(Finset.range (g + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_cases h1 : i ∈ pole_orders A <;> by_cases h2 : j ∈ pole_orders A <;>
      simp only [φ, h1, h2, ↓reduceIte] at hij
    · omega
    · have : i = j := by omega
      subst this
      exact absurd h1 h2
    · have : i = j := by omega
      subst this
      exact absurd h2 h1
    · exact hij
  have hcard : ((Finset.range (g + 1)).image φ).card = g + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑((Finset.range (g + 1)).image φ) : Set ℕ) ⊆ {k : ℕ | k ∉ pole_orders A} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmaps i hi
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, h_loc_11985] at this
  norm_cast at this
  omega

theorem exists_eventual_residue_bound {A : Subalgebra K K⸨X⸩} {g : ℕ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (h_loc_11985 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g) :
    ∃ C : FixedPairDecomposition K g, C.theta_value_entry_nonvanishing ∧ C.BlockNormalForm ∧ C.ring = A := by
  have h_loc_4613 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} = {k : ℕ | k ∉ pole_orders A} := by
    ext k
    simp [pole_orders]
  rw [h_loc_4613] at h_loc_11985
  have h_loc_15676 : ∀ k, 2 * g ≤ k → k ∈ pole_orders A := fun k hk =>
    mem_pole_orders_of_twice_genus_le h_loc_11985 hk
  choose! E hE using exists_pole_order_witness A
  let S : Finset ℕ := (Finset.range (2 * g)).filter (· ∉ pole_orders A)
  have hS : ∀ j, j ∈ S ↔ j ∉ pole_orders A := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h'
      exact h (h_loc_15676 j (by omega))
  have h_loc_10682 : (↑S : Set ℕ) = {k : ℕ | k ∉ pole_orders A} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, hS]
  let C : FixedPairDecomposition K g := ⟨S, fun j => if j ∈ pole_orders A then E j else 0⟩
  have hfA : ∀ j, C.f j ∈ A := by
    intro j
    simp only [C]
    split_ifs with h
    exacts [(hE j h).1, A.zero_mem]
  have h_loc_1940 : E 0 = 1 := by
    have h0 := hE 0 (zero_mem_pole_orders A)
    refine sub_eq_zero.mp (eq_zero_of_pole_coeff_zero hA (sub_mem h0.1 A.one_mem) 0 ?_ ?_)
    · intro n hn
      have form_nonneg_of_mem : n ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, h0.2.1 n hn, HahnSeries.coeff_one]
      simp [form_nonneg_of_mem]
    · intro i hi _
      have : i = 0 := by omega
      subst this
      rw [HahnSeries.coeff_sub, h0.2.2.1, HahnSeries.coeff_one]
      simp
  have hlo_136 : ∀ v ∈ A, v ∈ Submodule.span K (Set.range C.f) := by
    intro v wed_100
    obtain ⟨N, hN⟩ := exists_lower_coeff_cutoff hA wed_100
    rw [gap_basis_expansion_of_coeff_vanishing hA hE wed_100 N hN]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    have : j ∈ pole_orders A := (Finset.mem_filter.mp hj).2
    simp [C, this]
  have h_loc_16034 : C.ring = A := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hfA j)
    · intro v wed_100
      refine Submodule.span_induction (p := fun x _ => x ∈ C.ring) (fun x hx => ?_) ?_
        (fun x y _ _ hx hy => C.ring.add_mem hx hy)
        (fun c x _ hx => smul_mem_subalgebra C.ring c hx) (hlo_136 v wed_100)
      · exact Algebra.subset_adjoin hx
      · exact C.ring.zero_mem
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, h_loc_16034⟩
  · have := h_loc_11985
    rw [← h_loc_10682, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  · intro i hi
    rw [hS] at hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd (zero_mem_pole_orders A) hi
      · exact h
    · by_contra h
      exact hi (h_loc_15676 i (by omega))
  · show (if 0 ∈ pole_orders A then E 0 else 0) = 1
    simp only [zero_mem_pole_orders A, ↓reduceIte, h_loc_1940]
  · intro j hj
    rw [hS] at hj
    show (if j ∈ pole_orders A then E j else 0) = 0
    simp only [hj, ↓reduceIte]
  · intro j hj i hi
    rw [hS, not_not] at hj hi
    show (if j ∈ pole_orders A then E j else 0).coeff _ = _
    simp only [hj, ↓reduceIte]
    split_ifs with hij
    · subst hij
      exact (hE i hj).2.2.1
    · exact (hE j hj).2.2.2 i hi hij
  · intro i j
    exact hlo_136 _ (A.mul_mem (hfA i) (hfA j))
  · intro j w hw
    show (if j ∈ pole_orders A then E j else 0).coeff (w - j) = 0
    split_ifs with h
    · exact (hE j h).2.1 _ (by omega)
    · simp

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialSubspace
