module
public import P.ValuationAevalMapLeOne_M02457

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_local_valuation_condition
open MvPolynomial
open scoped WithZero

theorem homogeneous_derivation_valuation_bound {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (h_mem_1405 : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (h_arg_14049 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.projective_chart_condition_1 o ξ) (a : Fin ω.g) : w (ω.value_1 a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have analytic_polynomial_condition_of_special_linear : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior_1 ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using analytic_polynomial_condition_of_special_linear)).mpr (hb l)
  rw [HomogeneousCoefficientSystem.value_eq_affine_derivative_sum hρ ho analytic_polynomial_condition_of_special_linear a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (derivation_vanishes.valuation_aeval_map_le_one w hk _ hx _) ?_
  split_ifs with hl
  · exact h_arg_14049 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b analytic_polynomial_condition_of_special_linear l hl) analytic_polynomial_condition_of_special_linear)
  · exact h_mem_1405 _ (hx l)

theorem derivation_scalar_tower {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.projective_chart_condition_1 (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.value_1 a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact IntegralExtensions_2.derivation_zero_of_algebraic_3 (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let preserves_sum_symplectic_forms : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range preserves_sum_symplectic_forms) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let extend_matrix_subspace : K := preserves_sum_symplectic_forms none
  let intermediate_field_data_1 : Fin n → Fin (r + 1) → K := fun j l => preserves_sum_symplectic_forms (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ intermediate_field_data_1 j := fun j => rfl
  have hsK : Transcendental E extend_matrix_subspace := fun h => halg (h.algebraMap (A := L))
  have h_loc_1641 : ∀ j, ω.projective_chart_condition_1 (o j) (intermediate_field_data_1 j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, hle_121, hws, hres, hD, hc, h_loc_1476⟩ :=
    derivation_vanishes.exists_valuation_uniformizer_derivation hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_mem_1405, h_arg_14049, h_mem_15⟩ := derivation_vanishes.derivation_bound_of_algebraic_residue w hπ hle_121 hres hD hc h_loc_1476
  let h_loc_6339 : Derivation E K K := δ.restrictScalars E
  obtain ⟨BoundedTranscendenceData, h_loc_19869⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := L) h_loc_6339
  have h_loc_23993 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => hle_121 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact h_loc_23993 _
  have trace_bound_of_entry_bounds : ∀ j a, ω.value_1 a (o j) (x j) BoundedTranscendenceData = algebraMap K L (ω.value_1 a (o j) (intermediate_field_data_1 j) h_loc_6339) := fun j a => by
    simp only [HomogeneousCoefficientSystem.value_1, map_sum, map_mul, hxK, Function.comp_apply, h_loc_19869, aeval_algebraMap_apply]
  have hsum : h_loc_6339 extend_matrix_subspace = ∑ j, ∑ a, μ j a • ω.value_1 a (o j) (intermediate_field_data_1 j) h_loc_6339 := by
    apply (algebraMap K L).injective
    have h1 : BoundedTranscendenceData (algebraMap K L extend_matrix_subspace) = ∑ j, ∑ a, μ j a • ω.value_1 a (o j) (x j) BoundedTranscendenceData := hs BoundedTranscendenceData
    rw [h_loc_19869] at h1
    rw [h1]
    simp only [trace_bound_of_entry_bounds, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let h_loc_4078 : Derivation k K K := h_loc_6339.restrictScalars k
  have com_102 : ∀ j a, w (ω.value_1 a (o j) (intermediate_field_data_1 j) h_loc_6339) ≤ 1 := fun j a =>
    homogeneous_derivation_valuation_bound hρ ω w hk h_loc_4078 h_mem_1405 h_arg_14049 (h_loc_1641 j) a
  have hle : w (h_loc_6339 extend_matrix_subspace) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (h_loc_23993 _) (com_102 j a)
  exact (h_mem_15 extend_matrix_subspace hws).not_ge hle

end Corollaries_1.LogCotangent_1.number_field_local_valuation_condition
