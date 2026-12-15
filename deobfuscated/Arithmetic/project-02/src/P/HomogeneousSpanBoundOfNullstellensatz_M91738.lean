import P.OrderedRootData_M33554
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialChangeOfVariables
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

theorem val_map_ring_hom {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : Sea_100) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold Sea_100.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem val_174 {R : Type} [CommRing R] (v : ℕ → R) (c : Sea_100) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← val_map_ring_hom (aeval (R := ℤ) v)]; simp only [aeval_X]

def homogeneous_span_bound_of_nullstellensatz (c : Sea_100) : Sea_100 := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : Sea_100) : Sea_100 := ((homogeneous_span_bound_of_nullstellensatz c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def list_search_procedure (l : List Sea_100) : Sea_100 := l.foldr Sea_100.mul [(false, [])]

theorem even_reindex_val {R : Type} [CommRing R] (c : Sea_100) (v : ℕ → R) : (homogeneous_span_bound_of_nullstellensatz c).val v = c.val fun j => v (2 * j) := by
  simp [homogeneous_span_bound_of_nullstellensatz, Sea_100.val, List.map_map, Function.comp_def]

theorem eval_nonzero_constraint {R : Type} [CommRing R] (c : Sea_100) (v : ℕ → R) : (nz c).val v = v 1 * (homogeneous_span_bound_of_nullstellensatz c).val v - 1 := by
  simp only [nz, Sea_100.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem interleave_even_1 (x y : ℕ → ℂ) (j : ℕ) : exists_iterate_close_to_constant x y (2 * j) = x j := by simp [exists_iterate_close_to_constant]

theorem first_iterate_eq_joint_value (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y 1 = y 0 := by simp [exists_iterate_close_to_constant]

theorem list_product_val (h : bombieri_lang_height_bound_2) (l : List Sea_100) (x : ℕ → ℂ) :
    (list_search_procedure l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [list_search_procedure, Sea_100.val]
  | cons c l ih =>
    simp only [list_search_procedure, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [val_174, (h c _).2.2.1, map_mul, ← val_174, ← val_174, ih]

open scoped Classical in
def enumerate_value_tests (E : List Sea_100) (x : ℕ → ℂ) : ℕ → List Sea_100
  | 0 => E
  | n + 1 => match (decode n : Option Sea_100) with
    | none => []
    | some c => if c.val x = 0 then [homogeneous_span_bound_of_nullstellensatz c] else [nz c]

theorem singleton_zero_iff (c : Sea_100) (x : ℕ → ℂ) : siegel_scale_estimate [homogeneous_span_bound_of_nullstellensatz c] x ↔ c.val x = 0 := by
  simp only [siegel_scale_estimate, List.mem_singleton, forall_eq, even_reindex_val, interleave_even_1, exists_const]

theorem singleton_nonzero_iff (c : Sea_100) (x : ℕ → ℂ) : siegel_scale_estimate [nz c] x ↔ c.val x ≠ 0 := by
  simp only [siegel_scale_estimate, List.mem_singleton, forall_eq, eval_nonzero_constraint, even_reindex_val, interleave_even_1, first_iterate_eq_joint_value]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end PolynomialChangeOfVariables
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable PolynomialChangeOfVariables
open scoped Classical

theorem mv_polynomial_specialization_2 : polynomial_height_condition_25 := by
  intro growth_duality_hypotheses_of_size_bounds tendsto_coeff_sum_smul exists_finite_valuation_cover_2 E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, siegel_scale_estimate (enumerate_value_tests E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := exists_finite_valuation_cover_2 (enumerate_value_tests E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (tendsto_coeff_sum_smul.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (growth_duality_hypotheses_of_size_bounds.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [enumerate_value_tests, encodek] at key
    rw [← hr, ← val_174, ← val_174]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (singleton_zero_iff r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((singleton_nonzero_iff r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List Sea_100 := (List.range N).filterMap fun n => (decode n : Option Sea_100)
  refine ⟨L.filter fun c => c.val x = 0, list_search_procedure (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [list_product_val growth_duality_hypotheses_of_size_bounds.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [enumerate_value_tests]
      cases h_mem_1416 : (decode n : Option Sea_100) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have extension_size_le : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), h_mem_1416⟩
        simp only
        split_ifs with h0
        · exact (singleton_zero_iff c x').mpr (hA c (List.mem_filter.mpr ⟨extension_size_le, by simpa using h0⟩))
        · refine (singleton_nonzero_iff c x').mpr fun h1 => hd ?_
          rw [list_product_val growth_duality_hypotheses_of_size_bounds.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨extension_size_le, by simpa using h0⟩, h1⟩)

end w_arith.EffectiveForm_1
