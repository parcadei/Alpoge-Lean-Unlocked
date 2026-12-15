module
public import P.FractionalLinearDifference_M62941
public import P.Jump_M35996
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open w_arith.V.EffectiveForm_1

private def nonarchimedean_unit_ball_subring (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd => (nd.1 : ℝ) / nd.2

private theorem card_ideal_family_le (b : ℕ) :
    (nonarchimedean_unit_ball_subring b).card ≤ (b + 1) * (b + 1) :=
  Finset.card_image_le.trans (by simp)

private theorem rat_cast_mem_of_parameter {b : ℕ} {t : ℚ} (ht : rational_parameter_condition b t) (h₀ : 0 ≤ t) :
    (t : ℝ) ∈ nonarchimedean_unit_ball_subring b := by
  refine Finset.mem_image.mpr ⟨(t.num.natAbs, t.den), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1), Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)⟩,
    ?_⟩
  have hnum : ((t.num.natAbs : ℤ) : ℝ) = t.num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)]
  simpa [Rat.cast_def] using congrArg (· / (t.den : ℝ)) hnum

private theorem circle_intersection_encard_le_two {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}.encard ≤ 2 := by
  by_cases h : ∃ x ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂},
      ∃ y ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (Set.encard_le_encard fun z hz => ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy => h x hx y hy).trans one_le_two

theorem bounded_tuple_condition.exists_finite_generators_affine_image {n b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (h : bounded_tuple_condition b T p) {i j : Fin n} (hij : p i ≠ p j) :
    T.Finite := by
  set D := nonarchimedean_unit_ball_subring b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p i) = r.1 ∧ dist z (p j) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := h z hz i
    obtain ⟨t₁, ht₁, h₁⟩ := h z hz j
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨rat_cast_mem_of_parameter ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        rat_cast_mem_of_parameter ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  refine Set.Finite.subset ((D ×ˢ D).finite_toSet.biUnion fun r _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (circle_intersection_encard_le_two hij _ _)

theorem rational_dedekind_condition : field_finiteness_condition := by
  intro G G' hL hF g S p hS
  refine (hF g S p hS).imp id fun hN => ?_
  have hG := hL.1
  set D := nonarchimedean_unit_ball_subring (G g)
  have hp : p 0 ≠ p 1 := hS.2.1.1.ne (by decide)
  have hsub : S ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p 0) = r.1 ∧ dist z (p 1) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := hN z hz 0
    obtain ⟨t₁, ht₁, h₁⟩ := hN z hz 1
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨rat_cast_mem_of_parameter ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        rat_cast_mem_of_parameter ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  have h_loc_18314 : S.encard ≤ ((D.card * D.card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ => circle_intersection_encard_le_two hp _ _).trans ?_
    simp [Finset.card_product]
  have hb : G g + 1 ≤ G^[2] g := by
    have h₁ := hG.add_le_iterate_succ_of_le_iterate_2 1 g
    exact hG.lev_100 (by rw [Function.iterate_one]) (by omega)
  have hD : D.card ≤ G^[3] g := (card_ideal_family_le _).trans (hG.mat_101 hb hb)
  have h₂ : 2 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.thousand_le_majorant g)) (by norm_num)
  exact h_loc_18314.trans (Nat.cast_le.mpr (hL.le (hG.mat_101 (hG.mat_101 hD hD) h₂) (by norm_num)))

end Corollaries_1.NumberFieldPolynomials_4
