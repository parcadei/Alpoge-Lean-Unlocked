import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_extension_property_holds_1

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def exists_simultaneous_valuation_witness (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def sum_sq_norm_inner_matrix_mul_vec_eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem ext_apply_of_mem (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = exists_simultaneous_valuation_witness S v := by
  rw [exists_simultaneous_valuation_witness, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [ext_apply_of_mem S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem valuation_le_factorial_exp_bound (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ sum_sq_norm_inner_matrix_mul_vec_eq b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem scalar_tower_comparison (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (exists_simultaneous_valuation_witness S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, exists_simultaneous_valuation_witness, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    affine_relation_bifiltration_transfer b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (wed_100 : exists_simultaneous_valuation_witness S v = φ)
    (hq : sum_sq_norm_inner_matrix_mul_vec_eq b S v = exists_factor_cyclic_quotient (sum_sq_norm_inner_matrix_mul_vec_eq b S) (exists_simultaneous_valuation_witness S) ⊤ φ) :
    affine_relation_bifiltration_transfer b (S : Set Y) φ = exists_factor_cyclic_quotient (sum_sq_norm_inner_matrix_mul_vec_eq b S) (exists_simultaneous_valuation_witness S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← wed_100, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [ext_apply_of_mem S v hs]; exact valuation_le_factorial_exp_bound b S v _
  · refine le_csInf ⟨sum_sq_norm_inner_matrix_mul_vec_eq b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => valuation_le_factorial_exp_bound b S v _, ?_⟩ ?_
    · rw [← wed_100, exists_simultaneous_valuation_witness, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, h_mem_1460, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, h_mem_1460 i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : exists_simultaneous_valuation_witness S w = φ := by
        rw [hs, exists_simultaneous_valuation_witness, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : sum_sq_norm_inner_matrix_mul_vec_eq b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), exists_simultaneous_valuation_witness S v = φ ∧ sum_sq_norm_inner_matrix_mul_vec_eq b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end valuation_extension_property_holds_1

theorem valuation_extension_property_holds_1 : weight_cutout_valuation_extension_condition := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have log_height_le_of_size_bound : ∀ j : S, Pol_100 (fun _ : AbsoluteValueExtensionPoint L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (nonsingular_zero_1 : Isn_100 (0 : AbsoluteValueExtensionPoint L t → ℝ)) using 1
      funext b
      simp [eta_100]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) log_height_le_of_size_bound).1
  have hd : ∀ b : AbsoluteValueExtensionPoint L t, exists_rational_shift_diagonal (fun (_ : S) _ => (1 : ℝ≥0)) b = valuation_extension_property_holds_1.sum_sq_norm_inner_matrix_mul_vec_eq b.1 S := by
    intro b
    funext z
    simp [exists_rational_shift_diagonal, valuation_extension_property_holds_1.sum_sq_norm_inner_matrix_mul_vec_eq]
  have hA' : is_bounded_subspace (fun b : AbsoluteValueExtensionPoint L t => valuation_extension_property_holds_1.sum_sq_norm_inner_matrix_mul_vec_eq b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have hlo_102 : ∀ b : AbsoluteValueExtensionPoint L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      affine_relation_bifiltration_transfer b.1 (S : Set Y) φ = exists_factor_cyclic_quotient (valuation_extension_property_holds_1.sum_sq_norm_inner_matrix_mul_vec_eq b.1 S) (valuation_extension_property_holds_1.exists_simultaneous_valuation_witness S) ⊤ φ ∧
      ∃ v : S → Ω, valuation_extension_property_holds_1.exists_simultaneous_valuation_witness S v = φ ∧
        valuation_extension_property_holds_1.sum_sq_norm_inner_matrix_mul_vec_eq b.1 S v = exists_factor_cyclic_quotient (valuation_extension_property_holds_1.sum_sq_norm_inner_matrix_mul_vec_eq b.1 S) (valuation_extension_property_holds_1.exists_simultaneous_valuation_witness S) ⊤ φ := by
    intro b φ hφ
    rw [← valuation_extension_property_holds_1.scalar_tower_comparison] at hφ
    obtain ⟨v, -, wed_100, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).period_pair_map _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨valuation_extension_property_holds_1.eq b.1 S φ v wed_100 hq, v, wed_100, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).derivation_ratio_eq_shift _ (valuation_extension_property_holds_1.exists_simultaneous_valuation_witness S) ⊤ hA').1
    rw [valuation_extension_property_holds_1.scalar_tower_comparison] at hQ
    exact hQ.congr fun b φ hφ => ((hlo_102 b φ hφ).1).symm
  · obtain ⟨heq, v, wed_100, hq⟩ := hlo_102 b φ hφ
    refine ⟨valuation_extension_property_holds_1.ext S v, fun s hs => ?_, by rw [valuation_extension_property_holds_1.sum_ext, wed_100]⟩
    rw [valuation_extension_property_holds_1.ext_apply_of_mem S v hs]
    exact (valuation_extension_property_holds_1.valuation_le_factorial_exp_bound b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact valuation_extension_property_holds_1.le b.1 S c r hc

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
