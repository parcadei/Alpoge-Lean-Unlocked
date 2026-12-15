import P.LocalMatrixCriteria_M63273
import P.ExistsFiniteFiberOffExceptionalSet_M06368
set_option autoImplicit false

namespace ProjectiveVarieties_1.K
open Matrix

theorem adjoint_translation_formula.block_diagonal_mul_2 {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : FilteredNilpotentGenerators κ g) (hh : FilteredNilpotentGenerators κ h) :
    FilteredNilpotentGenerators κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem matrix_criterion_of_finite_conditions : local_test_absolute_valuation_condition → absolute_value_compatibility_6 → valuation_family_condition := by
  intro al galois_valuation_estimate Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (adjoint_translation_formula.exi_113 I n).symm
  have eva_108 : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | arithmeticAction_1 h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, arithmeticAction_1 h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := adjoint_translation_formula.exists_quartic_duplication_matrix (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, FilteredNilpotentGenerators κ h ∧ h.det ≠ 0 ∧ S = {I | arithmeticAction_1 h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (eva_108 h hd).to_subtype
      exact galois_valuation_estimate ι _ fun s i => (wt (s : {I | arithmeticAction_1 h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, h_loc_16786, rfl, local_matrix_condition_single⟩ := adjoint_translation_formula.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : FilteredNilpotentGenerators κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have h_loc_25009 : FilteredNilpotentGenerators n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, iterate_ack_le_higher_ack⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (arithmeticAction_1 h x)
  obtain ⟨a7, iterate_ack_six_le_ack_eight⟩ := (iterate_ack_le_higher_ack (fun i i' hh => h_loc_25009 i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact h_loc_25009 i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, cs⟩ := c2 _ ⟨l'.map ψ * h, adjoint_translation_formula.block_diagonal_mul_2 lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero local_matrix_condition_single hd, rfl⟩
    (fun I hI => iterate_ack_six_le_ack_eight I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, iterate_two_pow_le_ack, -⟩ := al R ι m d n l' l' (a ∘ lead d n (arithmeticAction_1 h x))
  have evr_100 := congrFun (iterate_two_pow_le_ack k j).1 I
  have blm_100 := congrFun (iterate_two_pow_le_ack Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (arithmeticAction_1 h x) = φ ∘ lead d n (arithmeticAction_1 h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (arithmeticAction_1 h x) = lead d n (arithmeticAction_1 h x) := funext fun J => h_loc_16786 _
  rw [e1, hI] at evr_100
  have def_100 : arithmeticAction_1 l' (a ∘ lead d n (arithmeticAction_1 h x)) I = 0 := hj (by rw [map_zero]; exact evr_100)
  rw [e2, ← a7, ← a1, Function.comp_apply, def_100, map_zero] at blm_100
  apply h1
  have par_102 : lead d n (arithmeticAction_1 (l'.map ψ * h) x) I = arithmeticAction_1 (l'.map ψ * h) x I := if_pos h2
  rw [← par_102]; exact blm_100.symm

end ProjectiveVarieties_1.K
