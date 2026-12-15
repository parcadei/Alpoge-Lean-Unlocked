import P.FgAdjoinAndIsTranscendenceBasis_M69025
import P.ShiftMap_M74487

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem discr_map_of_monic {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (ρ : R →+* S) {p : R[X]}
    (hp : p.Monic) : (p.map ρ).discr = ρ p.discr := by
  have := ρ.domain_nontrivial
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [eq_one_of_monic_natDegree_zero hp h, Polynomial.map_one, ← C_1, ← C_1, discr_C, discr_C, map_one]
  · have h₁ := resultant_deriv (natDegree_pos_iff_degree_pos.1 h)
    have h₂ := resultant_deriv (f := p.map ρ) (natDegree_pos_iff_degree_pos.1 (by rwa [hp.natDegree_map]))
    rw [hp.natDegree_map, derivative_map, resultant_map_map, h₁, (hp.map ρ).leadingCoeff, hp.leadingCoeff] at h₂
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at h₂
    exact ((isUnit_one.neg.pow _).mul_left_cancel h₂).symm

theorem QuadraticAlgebraPresentation.plane_interpolation_bound (hF : differential_field_condition) (hD : laurent_subalgebra_monic_polynomial_condition) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    {u v : GaloisEquivariantPlaneData k d} (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hu : QuadraticAlgebraPresentation φ f u) (wed_100 : QuadraticAlgebraPresentation φ f v) : u = v := by
  refine Prod.ext ((hF A γ k φ f hA hk hu.1 hu.2.1).2.1.unique hu.2.2.1 wed_100.2.2.1) (monic_coordinates_injective ?_)
  exact (hD A γ k φ f hA hk hu.1 hu.2.1).1.unique ⟨specialization_monic _, hu.2.2.2⟩ ⟨specialization_monic _, wed_100.2.2.2⟩

theorem integer_polynomial_differential_identity : intermediate_derivation_independence := by
  intro cl admissible_polynomial_family_estimate fl dl exists_finite_level_representatives exists_valuation_comparison_family g k d P S G C a a' hk hg hd hC hc ha ha'
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, fun _ => hS _, fun _ => hS _, hS _, fun p => isEmptyElim p⟩
  obtain ⟨C₀, hC₀, is_unit_of_matrix_base_change⟩ := exists_valuation_comparison_family g P S G C hC hc
  obtain ⟨c, hc₀, H⟩ := exists_finite_level_representatives g k d hk hd
  let a₀ : Fin k → S := fun j => ⟨_, ha j⟩
  let h_loc_13222 : Fin (k + 1) → S := fun j => ⟨_, ha' j⟩
  obtain ⟨h₁, h₂⟩ := ((cl g S C₀ hC₀).2.2.2.1 k hg (shift C₀ k a₀)).2 ⟨_, rfl⟩
  obtain ⟨h₃, h₄⟩ := ((cl g S C₀ hC₀).2.2.2.1 (k + 1) (hg.trans k.le_succ) (shift C₀ (k + 1) h_loc_13222)).2 ⟨_, rfl⟩
  obtain ⟨e, D, hD⟩ := H S C₀ _ _ hC₀ h₁ h₃ h₂ h₄
  let b : Fin d → S := fun i => (c : ℂ)⁻¹ • D.coeff i
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  refine ⟨fun p => (fun i => ev p (e i), fun i => ev p (b i)), fun i => (e i).2, fun i => (b i).2, ?_, fun p => ?_⟩
  · let q : S[X] := X ^ d + ∑ i : Fin d, Polynomial.C (b i) * X ^ (i : ℕ)
    have hq : ∀ p, (monic_of_monic_specializations fun i => ev p (b i)).discr = ev p q.discr := fun p => by
      rw [← discr_map_of_monic (ev p) (monic_X_pow_add (degree_sum_fin_lt b))]
      simp only [monic_of_monic_specializations, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    simp only [hq]
    exact q.discr.2
  · rw [← is_unit_of_matrix_base_change p]
    intro φ f hφ hf v
    obtain ⟨u, hu, he, hb⟩ := hD (ev p) φ f (hφ.trans (shift_map C₀ (ev p) a₀)) (hf.trans (shift_map C₀ (ev p) h_loc_13222))
    have h : u = (fun i => ev p (e i), fun i => ev p (b i)) := Prod.ext he (funext fun i => by
      have h := congrArg (coeff · i) hb
      simp only [coeff_map, coeff_C_mul, monic_specialization_coeff] at h
      change _ = (c : ℂ)⁻¹ * ev p (D.coeff i)
      rw [h, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hc₀)])
    exact ⟨fun wed_100 => (wed_100.plane_interpolation_bound fl dl (admissible_polynomial_family_estimate.1 g _ ((cl g S C₀ hC₀).2.2.2.2 ℂ (ev p)).1) hk hu).trans h,
      fun wed_100 => wed_100.trans h.symm ▸ hu⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
