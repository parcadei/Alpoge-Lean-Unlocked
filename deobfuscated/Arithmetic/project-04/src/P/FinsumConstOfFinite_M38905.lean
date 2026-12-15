import P.CurveCoverDerivationEstimate_M99164

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.PolynomialMeasure_8
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

private theorem finsum_const_of_finite {Y : Type} {F : Set Y} (hF : F.Finite) (c : ℝ) : ∑ᶠ _x ∈ F, c = F.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card F hF]

theorem boundary_control_add (hC : C.radial_contraction_condition) (hφ : C.boundary_control φ δ) (hψ : C.boundary_control ψ δ') :
    C.boundary_control (φ + ψ) (δ + δ') := by
  obtain ⟨a, c, T, hT, h⟩ := (log_potential_error_bound hC.1).1 hφ
  obtain ⟨a', c', T', hT', h'⟩ := (log_potential_error_bound hC.1).1 hψ
  refine (log_potential_error_bound hC.1).2 ⟨a + a', c + c', T ∪ T', hT.union hT', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  simp only [Pi.add_apply]
  rw [finsum_mem_add_distrib (hC.2.2.2 _), Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h z hz.1) (h' z hz.2)))
  congr 1
  ring

theorem boundary_control_smul (hC : C.radial_contraction_condition) (c : ℝ) (hφ : C.boundary_control φ δ) : C.boundary_control (c • φ) (c * δ) := by
  obtain ⟨a, b, T, hT, h⟩ := (log_potential_error_bound hC.1).1 hφ
  refine (log_potential_error_bound hC.1).2 ⟨c • a, |c| * b, T, hT, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, Finsupp.sum_smul_index (by simp)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg c))
  simp only [← abs_mul, mul_sub, Finsupp.mul_sum, mul_assoc]

theorem boundary_control_of_contraction (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) : C.boundary_control C.α C.finrank_adjoin_le_card_of_galois_labels := by
  refine (log_potential_error_bound hC.1).2 ⟨0, 0, _, directional_order_condition.finite_univariate_zero_set hC.1, fun z hz => ?_⟩
  have h : ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), C.α x = ∑ᶠ _x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), Real.log (1 + ‖z‖ ^ 2) :=
    finsum_mem_congr rfl fun x hx => by rw [BoundaryClosedFlags.α, show C.p x = _ from hx.2, directional_order_condition.radical_certificate_eq_norm_sq]
  simp [h, finsum_const_of_finite (hC.2.2.2 _), (sh 1 X C hC).2.1 _ hz]

theorem boundary_control_mono (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (hφ : C.boundary_control φ δ) (hψ : C.boundary_control ψ δ') {T : Set ℂ}
    (hT : T.Finite) {c : ℝ} (h : ∀ z ∉ T, ∀ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), φ x ≤ ψ x + c) : δ ≤ δ' := by
  refine le_of_fiber_sum_bound hC.1 hφ hψ (hT.union (directional_order_condition.finite_univariate_zero_set hC.1)) (c := C.finrank_adjoin_le_card_of_galois_labels * c) fun z hz => ?_
  rw [mem_union, not_or] at hz
  have hF := hC.2.2.2 fun _ => z
  rw [← (sh 1 X C hC).2.1 _ hz.2, ← finsum_const_of_finite hF, ← finsum_mem_add_distrib hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
  exact Finset.sum_le_sum fun x hx => h z hz.1 x (hF.mem_toFinset.1 hx)

theorem boundary_control_pullback (hC : C.radial_contraction_condition) (hφ : C.boundary_control φ δ) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {d : ℕ} (hπ : C.Isc_100 π d) : (C.pull π).boundary_control (φ ∘ π) (d * δ) := by
  obtain ⟨a, c, h⟩ := boundary_control_smul hC d hφ
  refine ⟨a, c, fun s hs hs' => le_trans (le_of_eq ?_) (h s hs hs')⟩
  have hf : ∀ x ∈ C.exists_nearby_value_with_bounded_finset s, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)
  have e : (C.pull π).exists_nearby_value_with_bounded_finset s = ⋃ x ∈ C.exists_nearby_value_with_bounded_finset s, π ⁻¹' {x} := (biUnion_preimage_singleton π (C.exists_nearby_value_with_bounded_finset s)).symm
  rw [e, finsum_mem_biUnion (fun x _ y _ hxy => (disjoint_singleton.2 hxy).preimage π) (hC.2.2.2 s) hf]
  congr 3
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [finsum_mem_congr (s := π ⁻¹' {x}) (f := φ ∘ π) (g := fun _ => φ x) rfl fun z hz => congrArg φ hz,
    finsum_const_of_finite (hf x hx), ncard, hπ.2 x hx.1]
  simp

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.PolynomialMeasure_8
