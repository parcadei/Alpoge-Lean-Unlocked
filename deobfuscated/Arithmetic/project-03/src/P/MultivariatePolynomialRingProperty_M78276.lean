module
public import P.StandardMonomialFamily_M01572

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

private lemma pow_mem_filtered_space {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : WeightedRingFiltration R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem multivariate_polynomial_ring_property : archimedean_bound_3 := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, combine_arithmetic_bounds, hout⟩ := hc F M L S n J wt
  have hmem : map_of_equiv_add_smul u H ∈ S'.V 0 ρ (l + n) :=
    combine_arithmetic_bounds 0 ρ l (map_of_equiv_add_smul u H) (fun β => by simpa using hcoeff β) hcard
  have ten_101 : map_of_equiv_add_smul u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [map_of_equiv_add_smul, map_pow] using pow_mem_filtered_space S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (map_of_equiv_add_smul u (H ^ p)) ten_101 β

end Corollaries_1.Curves_1
