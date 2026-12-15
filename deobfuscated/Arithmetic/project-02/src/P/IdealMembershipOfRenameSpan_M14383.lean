import P.MemValuationSubringIffOrderNonneg_M36664
import P.DistLeOfRareResidueError_M24081

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace ResidueFieldSpecialization
variable (D : ResidueFieldSpecialization F K g)

theorem ideal_membership_of_rename_span (pl : AbsoluteValueExtensionLaws) (weierstrass_invariants_and_torsion_mem : Regular_1) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (wed_100 : v ∈ D.ring ψ) (height_cons_one_le_sum : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : regular_at_laurent_place j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have h_mem_661 : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.exi_104.2]
  refine ⟨(-(j f).order).toNat + 1, ((weierstrass_invariants_and_torsion_mem F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.ring_le_of_generators_mem D.V h_mem_661 (fun a => (D.const a).2) wed_100) _) hf, (is_integral_adjoin_iff_mem_all_valuation_subrings _ _).2 fun P hP h_loc_13337 => ?_⟩⟩
  have coordinate_pair_polynomial_1 := D.ring_le_of_generators_mem P h_loc_13337 (fun a => hP a) wed_100
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem coordinate_pair_polynomial_1 _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.prime_matrix_condition_of_siegel_geometry.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | eq_zero_of_rat_mul_integral := eq_or_ne f 0
  · simp
  have h1 := (order_pos_iff_coeff_zero (h v coordinate_pair_polynomial_1)).2 ⟨(map_ne_zero j).2 h0, height_cons_one_le_sum (h ψ h_loc_13337)⟩
  rw [order_map_mul_2 j (pow_ne_zero _ h0) eq_zero_of_rat_mul_integral, order_map_pow]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem residue_mem_of_ring_mem (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.residue_zero_iff_valuation_small _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.ring_le_of_generators_mem Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.residue_const_eq a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end ResidueFieldSpecialization

end w_arith.PolynomialLinearAlgebra_1.Field
