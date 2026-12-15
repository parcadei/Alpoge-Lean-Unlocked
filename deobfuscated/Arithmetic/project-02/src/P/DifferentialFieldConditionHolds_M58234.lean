import P.PlaneInterpolationBound_M03148
import P.ShiftMap_M74487

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem exists_integer_family_of_genus_bound (cl : Bou_101) (admissible_polynomial_family_estimate : differential_field_hypothesis) (pf : differential_extension_condition_3) (nm : laurent_algebra_prime_power_window_criterion) (sf : differential_field_condition_3)
    {g k d : ℕ} {C : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : GaloisEquivariantPlaneData k d),
      plane_coordinate_condition C (fun j => (a j : ℂ)) a' u → (monic_of_monic_specializations u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.exists_subset_shift_of_norm_le hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.card_mul_error_le (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have hlo_168 := (nm C.ring g k d φ f (w ()) (admissible_polynomial_family_estimate.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := exists_plane_coordinates cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 hlo_168.2
  obtain ⟨b, hb⟩ := exists_integer_eval_ne_zero (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem exists_uniform_specialization_parameter (cl : Bou_101) (exists_finite_level_representatives : quadratic_algebra_presentation_under_embedding) {g k d : ℕ} {R : Type} [CommRing R]
    {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : GaloisEquivariantPlaneData k d, QuadraticAlgebraPresentation φ f u ∧ ((monic_of_monic_specializations u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := exists_finite_level_representatives g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.exists_subset_shift_of_norm_le hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.exists_subset_shift_of_norm_le hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := exists_separability_test D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← shift_map, map_intCast])
    (by rw [h₂, hf, shift_zero_eq_value, shift_zero_eq_value]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (specialization_monic _) (nat_degree_monic_specialization _) hu'⟩

theorem differential_field_condition_holds : derivation_compatibility_condition := by
  intro cl admissible_polynomial_family_estimate dl exists_finite_level_representatives pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).theta_value_entry_nonvanishing := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := exists_complex_embedding_of_countable_domain R
  obtain ⟨a, ha⟩ := exists_integer_family_of_genus_bound cl admissible_polynomial_family_estimate pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := exists_uniform_specialization_parameter cl exists_finite_level_representatives hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.exists_subset_shift_of_norm_le (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.exists_subset_shift_of_norm_le (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have eva_108 := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => eva_108 (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.exists_subset_shift_of_norm_le (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, wed_100, hs⟩ := hh ρ φ f' hφ hf'
    have hA := admissible_polynomial_family_estimate.1 g _ (hV ρ)
    have huv : monic_of_monic_specializations u.2 = monic_of_monic_specializations v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨specialization_monic _, hu.2.2.2⟩ ⟨specialization_monic _, wed_100.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
