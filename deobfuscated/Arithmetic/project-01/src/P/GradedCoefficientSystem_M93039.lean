module

public import P.ExistsSumVariablesMul_M47534
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.GaussValuation
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev GradedCoefficientSystem := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : GradedCoefficientSystem w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem extension_power_compatibility {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem integer_coordinate_valuation_bound {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem reduce_one : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem reduce_sum {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s is_unit_of_invertible_change ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert is_unit_of_invertible_change, Finset.sum_insert is_unit_of_invertible_change,
      extension_power_compatibility (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem reduce_eq_zero_iff {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem reduce_sub {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← extension_power_compatibility (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem reduce_eq_iff_valuation_sub_lt_one {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← reduce_sub hx hy, reduce_eq_zero_iff (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def residue_denominators : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def faltings_coset_map (q : effective_faltings_cosets_3 E w) : residue_denominators (E := E) (w := w) →* GradedCoefficientSystem w where
  toFun x := reduce w (coset_automorphism E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact reduce_one
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [integer_coordinate_valuation_bound] <;> rw [valuation_poly_mem_span q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem valuation_polynomial_map_injective :
    Function.Injective (faltings_coset_map (E := E) (w := w)) := by
  intro q q' hlo_172
  set σ := coset_automorphism E w q
  set σ' := coset_automorphism E w q'
  have hσ : σ ∈ exists_sum_variables_mul E w := valuation_poly_mem_span q
  have hσ' : σ' ∈ exists_sum_variables_mul E w := valuation_poly_mem_span q'
  have hτ : σ⁻¹ * σ' ∈ valuation_congruence_of_fixed_coordinates E w := by
    refine mem_inertia_of_congruence (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have h_loc_10644 : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun hlo_172 ⟨x, hx, hxI⟩
    rw [reduce_eq_iff_valuation_sub_lt_one (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at h_loc_10644
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := h_loc_10644
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem exists_nonzero_tensor_transform (t : effective_faltings_cosets_3 E w → GradedCoefficientSystem w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x) ∧
      ∑ q, t q * reduce w (coset_automorphism E w q x) ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  have hind := (linearIndependent_monoidHom (residue_denominators (E := E) (w := w)) (GradedCoefficientSystem w)).comp _
    valuation_polynomial_map_injective
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact eva_108 x.1 x.2.1 x.2.2

theorem exists_fixed_element_same_valuation {y : N} (hy : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι y = y) :
    ∃ z, (∀ ρ ∈ exists_sum_variables_mul E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have com_102 : ∀ q, w (coset_automorphism E w q y / y) = 1 := fun q => by
    rw [map_div₀, valuation_poly_mem_span q, div_self hwy]
  set t : effective_faltings_cosets_3 E w → GradedCoefficientSystem w := fun q => reduce w (coset_automorphism E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [reduce_eq_zero_iff (com_102 _).le, com_102 _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := exists_nonzero_tensor_transform t ht
  have hyx : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => trace_fixed_by_stabilizer hyx hρ, ?_⟩
  have h_loc_5629 : ∀ q ∈ (Finset.univ : Finset (effective_faltings_cosets_3 E w)),
      w (coset_automorphism E w q y / y * coset_automorphism E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, com_102 q, one_mul, valuation_poly_mem_span q]; exact hx
  have height_ratio_le : trace E w (y * x) / y = ∑ q, coset_automorphism E w q y / y * coset_automorphism E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [height_ratio_le]; exact w.map_sum_le h_loc_5629
  have h_loc_10644 : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [height_ratio_le, reduce_sum _ _ h_loc_5629]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integer_coordinate_valuation_bound (com_102 q).le (by rw [valuation_poly_mem_span q]; exact hx)]
  have bounded_field_representation_one : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_loc_10644 ((reduce_eq_zero_iff hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at bounded_field_representation_one

theorem exists_weighted_orbit_point {c : N} (h_mem_2316 : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι c = c)
    (h_ne_zero_817 : ∀ ρ ∈ exists_sum_variables_mul E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ exists_sum_variables_mul E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : effective_faltings_cosets_3 E w → GradedCoefficientSystem w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, h_mem_1432, hsum⟩ := exists_nonzero_tensor_transform _ ht
  have h_loc_5629 : ∀ q ∈ (Finset.univ : Finset (effective_faltings_cosets_3 E w)), w (coset_automorphism E w q u) ≤ 1 :=
    fun q _ => by rw [valuation_poly_mem_span q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le h_loc_5629
  have h_loc_10644 : reduce w (trace E w u) ≠ 0 := by
    rw [trace, reduce_sum _ _ h_loc_5629]
    simpa only [one_mul] using hsum
  have bounded_field_representation_one : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_loc_10644 ((reduce_eq_zero_iff hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [bounded_field_representation_one]; exact one_ne_zero)
  have hcu : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, h_mem_2316 ι hι, h_mem_1432 ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, trace_fixed_by_stabilizer hcu hρ, trace_fixed_by_stabilizer h_mem_1432 hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (coset_automorphism E w q c - c) * coset_automorphism E w q u) / trace E w u := by
    have hsum' : ∑ q, (coset_automorphism E w q c - c) * coset_automorphism E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, bounded_field_representation_one, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [valuation_poly_mem_span q]; exact hu)).trans_lt
    (h_ne_zero_817 _ (valuation_poly_mem_span q))

end w_arith.AbelianHeights_1.RelativeForm_1.GaussValuation
