module
public import P.LocalReconstructionWeight_M55670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem total_degree_map_le_1 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

theorem polynomial_family_estimate_1 : polynomial_relation_condition_112 := by
  intro h_exists_135 G hG ι _ _ V s hV K _ f hf
  obtain ⟨hcard, h_mem_1469, hΔ, -⟩ := hV
  obtain ⟨a₀, ha₀⟩ := h_exists_135 ι V K f hf
  have h_linIndep_45 : Fintype.card V.dependent ≤ s :=
    (Fintype.card_coe V.dependent).trans_le ((Finset.card_le_univ _).trans hcard)
  have h_ne_zero_901 : (map (Int.castRingHom K) V.Δ).totalDegree ≤ s :=
    (total_degree_map_le_1 _ _).trans hΔ
  obtain ⟨a, ha, c, hc, h_mem_1902⟩ := hG (2 * s) K ι V.dependent
    (fun i => map (Int.castRingHom K) (V.eqn i)) (map (Int.castRingHom K) V.Δ) f
    (by omega) (fun j => (total_degree_map_le_1 _ _).trans ((h_mem_1469 j).1.trans (by omega)))
    (h_ne_zero_901.trans (by omega)) ⟨a₀, ha₀⟩
  set d := f.totalDegree
  set g := G (2 * s)
  have hab : a ≤ (g + 1) * (d + 1) := by nlinarith
  set b := (g + 1) * (d + 1) - a
  refine ⟨fun i => map (Int.castRingHom K) V.Δ ^ b * c i, fun i => ?_, ?_⟩
  · have hb : b ≤ (g + 1) * (d + 1) := Nat.sub_le _ _
    calc (map (Int.castRingHom K) V.Δ ^ b * c i).totalDegree
        ≤ b * s + g * (d + 1) :=
          (totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_ne_zero_901)) (h_mem_1902 i))
      _ ≤ (g + 1) * (d + 1) * s + g * (d + 1) := by gcongr
      _ = (g + (g + 1) * s) * (d + 1) := by ring
  · have parabolic_lie_automorphism_exp_of_nilpotent_ad : (g + 1) * (d + 1) = b + a := by omega
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_add, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end w_arith.AbelianHeights_1
