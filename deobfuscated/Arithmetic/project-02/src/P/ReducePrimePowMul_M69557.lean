import P.DistLeOfRareResidueError_M58254

namespace w_arith.UniformTestBounds
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem coordinate_mem_generated_field {R : Subring K} {s : Set L} {x : L} (h : x ∈ s) : x ∈ gen R s := Subring.subset_closure (.inr h)

theorem algebra_map_mem_gen_1 {R : Subring K} {s : Set L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ gen R s :=
  Subring.subset_closure (.inl ⟨a, h, rfl⟩)

theorem gen_mono_of_span_le {R : Subring K} {s : Set L} {C : Subring L} : gen R s ≤ C ↔ (∀ a ∈ R, algebraMap K L a ∈ C) ∧ s ⊆ C := by
  simp [gen, Subring.closure_le, Set.subset_def, or_imp, forall_and]

theorem coordinate_condition_of_subfield_le {R R' : Subring K} {s s' : Set L} (h : R ≤ R') (h' : s ⊆ s') : gen R s ≤ gen R' s' :=
  gen_mono_of_span_le.2 ⟨fun _ a => algebra_map_mem_gen_1 (h a), fun _ a => coordinate_mem_generated_field (h' a)⟩

theorem mem_integral_closure_adjoin_iff {R : Subring K} {φ x : L} : x ∈ preserves_product_and_polynomial_of_approx R φ ↔ IsIntegral (gen R {φ}) x := Iff.rfl

theorem coe_algebra_map_gen {R : Subring K} {s : Set L} (a : R) :
    ((algebraMap R (gen R s) a : gen R s) : L) = algebraMap K L a := rfl

namespace ValuationExtensionWithFrame
variable {W : ValuationSubring K} (V : ValuationExtensionWithFrame L W) {x y : L}

theorem residue_map_eq_residue_of_mem (h : x ∈ V.V) : V.dist_le_of_rare_residue_error x = residue V.V ⟨x, h⟩ := dite_eq_left h

theorem residue_eq_zero_of_not_mem_2 (h : x ∉ V.V) : V.dist_le_of_rare_residue_error x = 0 := dite_eq_right h

theorem dist_le_of_rare_residue_error_eq_residue (a : V.V) : V.dist_le_of_rare_residue_error a = residue V.V a := V.residue_map_eq_residue_of_mem a.2

theorem ad_mul_vec_eq_zero_map : V.dist_le_of_rare_residue_error 0 = 0 := (V.dist_le_of_rare_residue_error_eq_residue 0).trans (map_zero _)

theorem pow_succ_le_sup : V.dist_le_of_rare_residue_error 1 = 1 := (V.dist_le_of_rare_residue_error_eq_residue 1).trans (map_one _)

theorem residue_reduction_add (h : x ∈ V.V) (h' : y ∈ V.V) : V.dist_le_of_rare_residue_error (x + y) = V.dist_le_of_rare_residue_error x + V.dist_le_of_rare_residue_error y := by
  rw [V.residue_map_eq_residue_of_mem h, V.residue_map_eq_residue_of_mem h', ← map_add]; exact V.dist_le_of_rare_residue_error_eq_residue (⟨x, h⟩ + ⟨y, h'⟩)

theorem red_sub (h : x ∈ V.V) (h' : y ∈ V.V) : V.dist_le_of_rare_residue_error (x - y) = V.dist_le_of_rare_residue_error x - V.dist_le_of_rare_residue_error y := by
  rw [V.residue_map_eq_residue_of_mem h, V.residue_map_eq_residue_of_mem h', ← map_sub]; exact V.dist_le_of_rare_residue_error_eq_residue (⟨x, h⟩ - ⟨y, h'⟩)

theorem reduce_prime_pow_mul (h : x ∈ V.V) (h' : y ∈ V.V) : V.dist_le_of_rare_residue_error (x * y) = V.dist_le_of_rare_residue_error x * V.dist_le_of_rare_residue_error y := by
  rw [V.residue_map_eq_residue_of_mem h, V.residue_map_eq_residue_of_mem h', ← map_mul]; exact V.dist_le_of_rare_residue_error_eq_residue (⟨x, h⟩ * ⟨y, h'⟩)

theorem reduction_pow (h : x ∈ V.V) (n : ℕ) : V.dist_le_of_rare_residue_error (x ^ n) = V.dist_le_of_rare_residue_error x ^ n := by
  rw [V.residue_map_eq_residue_of_mem h, ← map_pow]; exact V.dist_le_of_rare_residue_error_eq_residue (⟨x, h⟩ ^ n)

theorem map_algebra_map_eq_algebra_map_residue (a : W) : V.dist_le_of_rare_residue_error (algebraMap K L a) = algebraMap (ResidueField W) V.extended_coordinate_values (residue W a) :=
  V.dist_le_of_rare_residue_error_eq_residue (V.exists_adjoin_lift a)

theorem valuation_bound_of_cusp_coeffs (h : x ∈ V.V) : V.dist_le_of_rare_residue_error x = 0 ↔ V.V.valuation x < 1 := by
  rw [V.residue_map_eq_residue_of_mem h, residue_eq_zero_iff, V.V.valuation_lt_one_iff]

theorem residue_ne_zero_iff_valuation_eq_one : V.dist_le_of_rare_residue_error x ≠ 0 ↔ V.V.valuation x = 1 := by
  by_cases h : x ∈ V.V
  · rw [Ne, V.valuation_bound_of_cusp_coeffs h, not_lt, ((V.V.valuation_le_one_iff x).2 h).ge_iff_eq]
  · exact iff_of_false (fun e => e (V.residue_eq_zero_of_not_mem_2 h)) fun e => h ((V.V.valuation_le_one_iff x).1 e.le)

theorem exists_preimage_of_integral (z : V.extended_coordinate_values) : ∃ x ∈ V.V, V.dist_le_of_rare_residue_error x = z := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨a, a.2, V.dist_le_of_rare_residue_error_eq_residue a⟩

theorem red_inv_of_valuation_one (h : V.V.valuation x = 1) : V.dist_le_of_rare_residue_error x⁻¹ = (V.dist_le_of_rare_residue_error x)⁻¹ := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← V.reduce_prime_pow_mul ((V.V.valuation_le_one_iff _).1 (by simp [h])) ((V.V.valuation_le_one_iff _).1 h.le),
    inv_mul_cancel₀ x0, pow_succ_le_sup]

theorem reduction_div_of_unit (h : x ∈ V.V) (h' : V.V.valuation y = 1) : V.dist_le_of_rare_residue_error (x / y) = V.dist_le_of_rare_residue_error x / V.dist_le_of_rare_residue_error y := by
  rw [div_eq_mul_inv, V.reduce_prime_pow_mul h ((V.V.valuation_le_one_iff _).1 (by simp [h'])), V.red_inv_of_valuation_one h', div_eq_mul_inv]

end ValuationExtensionWithFrame
end w_arith.UniformTestBounds
