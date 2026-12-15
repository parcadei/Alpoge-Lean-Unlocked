import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace intermediate_algebra_property

variable {k : Type} [Field k]

theorem squarefree_mirror {G : k[X]} (hG : Squarefree G) : Squarefree G.mirror := by
  intro q hq
  have hne_106 : G ≠ 0 := hG.ne_zero
  obtain ⟨s, hs⟩ := hq
  have h2 : q.mirror * q.mirror ∣ G := by
    refine ⟨s.mirror, ?_⟩
    rw [← mirror_mul_of_domain, ← mirror_mul_of_domain, ← hs, mirror_mirror]
  have hu := hG _ h2
  have tan_101 : q ≠ 0 := by
    rintro rfl
    apply hne_106
    rw [← mirror_mirror (p := G), hs]
    simp
  have hd : q.natDegree = 0 := by
    rw [← mirror_natDegree]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hd]
  refine isUnit_C.mpr (Ne.isUnit ?_)
  intro h0
  apply tan_101
  rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]

theorem separable_reverse {G : k[X]} (hG : G.Separable) : G.reverse.Separable := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hm : (G.map φ).Separable := hG.map
  have hsq : Squarefree (G.map φ).mirror := squarefree_mirror hm.squarefree
  have hsep : (G.map φ).mirror.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have h_loc_12697 : (G.map φ).reverse.Separable :=
    hsep.of_dvd ⟨X ^ (G.map φ).natTrailingDegree, rfl⟩
  have he : (G.map φ).reverse = G.reverse.map φ := by
    rw [reverse, reverse, natDegree_map, reflect_map]
  rw [he] at h_loc_12697
  exact (separable_map φ).mp h_loc_12697

theorem nat_trailing_degree_le_one {G : k[X]} (hG : G.Separable) : G.natTrailingDegree ≤ 1 := by
  by_contra h
  replace h := not_le.mp h
  have hX : X ^ 2 ∣ G := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd h)
  rw [pow_two] at hX
  exact not_isUnit_X (hG.squarefree X hX)

end intermediate_algebra_property

theorem intermediate_algebra_property : number_field_valuation_condition := by
  intro k K _ _ _ g G hG
  obtain ⟨_, hsep, exists_weighted_homogeneous_monic_relation, _⟩ := hG
  have hR : reflect (2 * g + 2) G = G.reverse := by rw [reverse, exists_weighted_homogeneous_monic_relation]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; exact intermediate_algebra_property.separable_reverse hsep
  · rw [hR, reverse_natDegree, exists_weighted_homogeneous_monic_relation]
    have := intermediate_algebra_property.nat_trailing_degree_le_one hsep
    omega
  · intro x y ⟨trace_bound_of_entry_bounds, hy, hadj⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact trace_bound_of_entry_bounds (isAlgebraic_zero)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact trace_bound_of_entry_bounds (IsAlgebraic.inv_iff.mp h)
    · let _ : Invertible x := invertibleOfNonzero hx0
      have key := eval₂_reflect_mul_pow (algebraMap k K) x (2 * g + 2) G exists_weighted_homogeneous_monic_relation.le
      rw [invOf_eq_inv] at key
      rw [aeval_def, div_pow, ← pow_mul, hy, aeval_def, ← key]
      rw [show (g + 1) * 2 = 2 * g + 2 by ring]
      field_simp
    · rw [eq_top_iff, ← hadj]
      rw [adjoin_le_iff]
      intro z hz
      rcases hz with h | h <;> rw [h]
      · have : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        simpa using inv_mem this
      · have h1 : y / x ^ (g + 1) ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} :=
          subset_adjoin k _ (by simp)
        have h2 : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        have h3 := mul_mem h1 (pow_mem (inv_mem h2) (g + 1))
        rw [inv_inv, div_mul_cancel₀ _ (pow_ne_zero _ hx0)] at h3
        exact h3

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
