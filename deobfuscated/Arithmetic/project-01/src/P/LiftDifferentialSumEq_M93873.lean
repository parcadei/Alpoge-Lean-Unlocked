module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Polynomial
open scoped NNReal ENNReal

namespace NumberFieldValuation_2

section DifferentialExactness
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem lift_differential_sum_eq {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [gram_form_eq_quadratic_of_sum, exteriorPower.zeroEquiv_ιMulti] using this

theorem regularity_in_smooth_coordinates {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : RegularOn_1 L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end DifferentialExactness

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_proper_flat_specialization (a : K →+* base_field) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* base_field, ProperFlatModel a ψ ∧ lattice_matrix_condition (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* base_field := a.comp e.symm.toRingHom
  have h_loc_7902 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have h_ne_zero_999 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => h_loc_7902 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap base_field base_field).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent base_field (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent base_field (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : Module.finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    have : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero h_ne_zero_999, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [gram_form_eq_quadratic_of_sum, inv_mul_cancel₀ h_ne_zero_999]

theorem dual_tangent_empty_of_surjective (hs : Function.Surjective (algebraMap K E)) : Dua_100 K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem algebraic_and_valuation_of_mem (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ valuation_subfield_element_condition w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end NumberFieldValuation_2

open NumberFieldValuation_2 in
public theorem number_field_condition_of_dedekind : WittHomogeneityHypotheses → number_field_ideal_principle → exists_smooth_place_in_valuation_ring → dedekind_domain_condition_2 := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := exists_proper_flat_specialization (algebraMap K base_field) hs h0 (m.coeff : A.coordinate_field_of_two_families)
    (fun j => (m.coord j : A.coordinate_field_of_two_families)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have h_loc_12373 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K base_field d := RingHom.congr_fun hψ.1
  let _ : Algebra base_field ℂ := (IsAlgClosed.lift (R := ℚ) (S := base_field) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : is_gauss_valuation_on_family s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap base_field ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.coordinate_field_of_two_families →+* ℂ := (algebraMap base_field ℂ).comp ψ
  let B := Subfield.closure (Set.range (exists_valuation_adapted_coordinates K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => algebraic_and_valuation_of_mem w B y hy)
    A.coordinate_field_of_two_families 0 Fin.elim0 ζ (dual_tangent_empty_of_surjective hs) (RingHom.ext fun d => by simp [ζ, h_loc_12373])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, h_loc_12373]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.coordinate_field_of_two_families c * m.coeff ∈ O := by
    refine regularity_in_smooth_coordinates (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.coordinate_field_of_two_families (m.coord j : A.coordinate_field_of_two_families)) ?_
    simpa [AffineFunctionFieldModel.base_change_volume_form, smul_smul] using hreg
  have h1 : s.v (algebraMap K base_field c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, h_loc_12373] using this
  simp only [weighted_local_height, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨wed_100, T₀, χ, -, e, rfl⟩ := ht
  have hχ := lift_differential_sum_eq h0 e
  have h_loc_2353 : v χ = s.v χ := by simpa using wed_100.const χ
  rw [← hχ, map_mul] at *
  rw [h_loc_2353, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end w_arith.AbelianHeights_1.RelativeForm_1
