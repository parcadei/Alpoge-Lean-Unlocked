module
public import P.BoundedAdjointLatticeOfIntertwining_M47958

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial Finset

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s ∪ t, g a ≤ ∑ a ∈ s, g a + ∑ a ∈ t, g a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hg a)

private lemma sum_biunion_le_sum {α ι : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le_add _ _ g hg).trans (by linarith)

private lemma tower_stage_map_compatibility (n : ℕ) (hn : 1 ≤ n) :
    (4 * Real.log ((n + 1 : ℕ) : ℝ) + 3) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      (4 * Real.log n + 8) / n - (4 * Real.log ((n + 1 : ℕ) : ℝ) + 8) / ((n + 1 : ℕ) : ℝ) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ Real.log n := Real.log_nonneg hx
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hb : (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ n * Real.log n + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / n by positivity)
    rw [Real.log_div (by positivity) (by positivity), hcast] at h1
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n)
    rw [mul_sub, mul_one_div_cancel (by linarith)] at h3
    linarith
  rw [hcast]
  set a := Real.log n
  set b := Real.log ((n : ℝ) + 1)
  set x : ℝ := (n : ℝ)
  have h4 : x * b * (x + 1) ≤ (x * a + 1) * (x + 1) := mul_le_mul_of_nonneg_right hb (by linarith)
  have key : 0 ≤ (4 * a + 8) * (x + 1) ^ 2 - (4 * b + 8) * x * (x + 1) - (4 * b + 3) * x := by
    nlinarith
  rw [← sub_nonneg]
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x + 1 ≠ 0 := by positivity
  have : (4 * a + 8) / x - (4 * b + 8) / (x + 1) - (4 * b + 3) / (x + 1) ^ 2 =
      ((4 * a + 8) * (x + 1) ^ 2 - (4 * b + 8) * x * (x + 1) - (4 * b + 3) * x) / (x * (x + 1) ^ 2) := by
    field_simp
  rw [this]
  exact div_nonneg key (by positivity)

private lemma log_weighted_square_tail_le (z N : ℕ) (hz : 1 ≤ z) :
    ∑ l ∈ Ioc z N, (4 * Real.log l + 3) / (l : ℝ) ^ 2 ≤ (4 * Real.log z + 8) / z := by
  rcases le_or_gt z N with h_le_7404 | h_le_7404
  · have valuation_sub_le_of_successive_bounds : ∀ M, z ≤ M → ∑ l ∈ Ioc z M, (4 * Real.log l + 3) / (l : ℝ) ^ 2 ≤
        (4 * Real.log z + 8) / z - (4 * Real.log M + 8) / M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M h_le_8236 ih =>
        rw [sum_Ioc_succ_top h_le_8236]
        have := tower_stage_map_compatibility M (hz.trans h_le_8236)
        linarith
    have hN : 0 ≤ (4 * Real.log N + 8) / N := by
      have := Real.log_natCast_nonneg N
      positivity
    linarith [valuation_sub_le_of_successive_bounds N h_le_7404]
  · rw [Ioc_eq_empty (by omega), sum_empty]
    have := Real.log_natCast_nonneg z
    positivity

open scoped Classical in
private lemma large_square_prime_log_sum_le (f : ℤ[X]) (z X : ℕ) :
    ∑ p ∈ Finset.range (X + 1) with
        ((p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
          ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)), Real.log p ≤
      projective_height f X * Real.log X +
        ∑ l ∈ Ioc z X with (l.Prime ∧ l ^ 2 ≤ X),
          ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
            ∑ p ∈ range (X + 1) with
              ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]), Real.log p := by
  set B := {m ∈ Icc 1 X | indexed_integer_polynomial_condition f m} with hB
  set L := {l ∈ Ioc z X | l.Prime ∧ l ^ 2 ≤ X} with hL
  set R : ℕ → Finset ℕ := fun l => {x ∈ range (l ^ 2) | ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ)} with hR
  set P : ℕ → ℕ → Finset ℕ := fun l x => {p ∈ range (X + 1) |
    (p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]} with hP
  have exh_100 : ∀ p : ℕ, 0 ≤ Real.log p := fun p => Real.log_natCast_nonneg p
  have hsub : {p ∈ range (X + 1) | (p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
      ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)} ⊆
      B ∪ L.biUnion (fun l => (R l).biUnion (P l)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨hpX, hp, eva_108, l, hl, h_le_1280, hdvd⟩ := hp
    rcases lt_or_ge p (l ^ 2) with mat_106 | mat_106
    · apply mem_union_left
      simp only [hB, mem_filter, mem_Icc]
      exact ⟨⟨hp.one_lt.le, by omega⟩, eva_108, l, hl, mat_106, hdvd⟩
    · apply mem_union_right
      have exc_100 : 0 < l ^ 2 := pow_pos hl.pos 2
      have orbit_height : ((p % l ^ 2 : ℕ) : ℤ) ≡ (p : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)] := by
        rw [Int.natCast_mod]
        exact Int.mod_modEq _ _
      simp only [mem_biUnion]
      refine ⟨l, ?_, p % l ^ 2, ?_, ?_⟩
      · simp only [hL, mem_filter, mem_Ioc]
        have : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l
        exact ⟨⟨h_le_1280, by omega⟩, hl, by omega⟩
      · simp only [hR, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ exc_100, ?_⟩
        have h2 := orbit_height.dvd.trans (sub_dvd_eval_sub (p : ℤ) ((p % l ^ 2 : ℕ) : ℤ) f)
        have h3 : ((l ^ 2 : ℕ) : ℤ) ∣ f.eval (p : ℤ) := by push_cast; exact hdvd
        simpa using dvd_sub h3 h2
      · simp only [hP, mem_filter, mem_range]
        exact ⟨by omega, hp, orbit_height.symm⟩
  calc _ ≤ ∑ p ∈ B ∪ L.biUnion (fun l => (R l).biUnion (P l)), Real.log p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => exh_100 p)
    _ ≤ ∑ p ∈ B, Real.log p + ∑ p ∈ L.biUnion (fun l => (R l).biUnion (P l)), Real.log p :=
        sum_union_le_add _ _ _ exh_100
    _ ≤ projective_height f X * Real.log X + ∑ l ∈ L, ∑ x ∈ R l, ∑ p ∈ P l x, Real.log p := by
        gcongr ?_ + ?_
        · have h := sum_le_card_nsmul B (fun p : ℕ => Real.log p) (Real.log X) (by
            intro p hp
            simp only [hB, mem_filter, mem_Icc] at hp
            exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2))
          rw [nsmul_eq_mul] at h
          exact h
        · exact (sum_biunion_le_sum _ _ _ exh_100).trans
            (sum_le_sum fun l _ => sum_biunion_le_sum _ _ _ exh_100)

private lemma prime_sum_over_square_roots_le (hU : prime_log_sum_in_progression_bound) (f : ℤ[X]) (A l X : ℕ) (hl : l.Prime) (h_diff_62 : l ^ 2 ≤ X)
    (hA : polynomial_complexity f (l ^ 2) ≤ A) :
    ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
      ∑ p ∈ range (X + 1) with
        ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]), Real.log p ≤
      (A : ℝ) * (2 * X) * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
  have hlo_200 : (0 : ℝ) < (l : ℝ) ^ 2 := by have := hl.pos; positivity
  have h_loc_23968 : (l : ℝ) ^ 2 ≤ X := by exact_mod_cast h_diff_62
  have exh_100 : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have e : 2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3 = 4 * Real.log l + 3 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hq : ((l ^ 2 : ℕ) : ℝ) = (l : ℝ) ^ 2 := by push_cast; ring
  have h1 : 1 ≤ (X : ℝ) / (l : ℝ) ^ 2 := by rw [le_div_iff₀ hlo_200]; linarith
  have hV0 : 0 ≤ ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) := by
    rw [e, hq]
    have : (0 : ℝ) ≤ 4 * Real.log l + 3 := by linarith
    have : (0 : ℝ) ≤ (X : ℝ) / (l : ℝ) ^ 2 + 1 := by linarith
    positivity
  have hV : ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) ≤
      2 * X * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
    rw [e, hq]
    calc ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (4 * Real.log l + 3) ≤
          (2 * ((X : ℝ) / (l : ℝ) ^ 2)) * (4 * Real.log l + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  have tangent_size_one_of_height_axioms : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ hl.pos
  calc _ ≤ ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
          ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) :=
        sum_le_sum fun x _ => hU (l ^ 2) (x : ℤ) X tangent_size_one_of_height_axioms
    _ = (polynomial_complexity f (l ^ 2) : ℝ) *
          (((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3)) := by
        rw [sum_const, nsmul_eq_mul]
        rfl
    _ ≤ (A : ℝ) * (2 * X * ((4 * Real.log l + 3) / (l : ℝ) ^ 2)) :=
        mul_le_mul (by exact_mod_cast hA) hV hV0 (Nat.cast_nonneg A)
    _ = _ := by ring

theorem prime_set_bound_of_polynomial_condition (hU : prime_log_sum_in_progression_bound) (hR : prime_polynomial_condition_5) : polynomial_prime_factor_condition := by
  intro f η hsep exists_weighted_homogeneous_monic_relation hη h_le_7698 h_loc_9509
  obtain ⟨Cb, h_loc_3918⟩ := h_loc_9509
  obtain ⟨C₀, hC₀⟩ := hR f 2 hsep exists_weighted_homogeneous_monic_relation (by norm_num)
  set A : ℕ := C₀ * f.natDegree with hA
  refine ⟨3, 24 * A, fun z hz => ⟨2 * Cb / η, fun X => ?_⟩⟩
  have coordinate_height_bound_one : 1 ≤ z := by omega
  have h_mem_1236 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have h_loc_5242 : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_le_3053 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hlt_103 : η ≠ 0 := hη.ne'
  have h_loc_2598 : (projective_height f X : ℝ) * Real.log X ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) := by
    have h0 : 0 ≤ Cb * (X : ℝ) ^ (1 - η) := (Nat.cast_nonneg _).trans (h_loc_3918 X)
    have h1 := Real.log_le_rpow_div hX (show 0 < η / 2 by linarith)
    have eva_108 : 1 - η + η / 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - η + η / 2).ne'
    calc (projective_height f X : ℝ) * Real.log X ≤ Cb * (X : ℝ) ^ (1 - η) * ((X : ℝ) ^ (η / 2) / (η / 2)) :=
          mul_le_mul (h_loc_3918 X) h1 h_le_3053 h0
      _ = 2 * Cb / η * ((X : ℝ) ^ (1 - η) * (X : ℝ) ^ (η / 2)) := by field_simp
      _ = 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) := by
          rw [← Real.rpow_add' hX eva_108, show 1 - η + η / 2 = 1 - η / 2 by ring]
  have scaled_root_bound : ∀ l : ℕ, l.Prime → polynomial_complexity f (l ^ 2) ≤ A := by
    intro l hl
    have := hC₀ l hl.prime.squarefree
    rwa [hl.primeFactors, card_singleton, pow_one] at this
  have hg : ∀ l : ℕ, 0 ≤ (4 * Real.log l + 3) / (l : ℝ) ^ 2 := fun l => by
    have := Real.log_natCast_nonneg l
    positivity
  have hc : (0 : ℝ) ≤ (A : ℝ) * (2 * X) := by positivity
  calc _ ≤ _ := large_square_prime_log_sum_le f z X
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + ∑ l ∈ Ioc z X with (l.Prime ∧ l ^ 2 ≤ X),
          (A : ℝ) * (2 * X) * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
        gcongr with l hl
        rw [mem_filter] at hl
        exact prime_sum_over_square_roots_le hU f A l X hl.2.1 hl.2.2 (scaled_root_bound l hl.2.1)
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + (A : ℝ) * (2 * X) * ((4 * Real.log z + 8) / z) := by
        gcongr
        rw [← mul_sum]
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _ => hg l)).trans
          (log_weighted_square_tail_le z X coordinate_height_bound_one)
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + (A : ℝ) * (2 * X) * (12 * Real.log z / z) := by
        gcongr
        linarith
    _ = _ := by ring

end w_arith.FinitePolynomialEstimates
