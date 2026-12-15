module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace has_bounded_valuations

theorem algebraic_independent_point_bound {G : ℕ → ℕ} (hG : Pol_100.is_adapted_family G) (hG' : Num_100 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.FieldValuedPoint L} {x : Fin (S.r + 1) → L} (hx : η.BaseChangeCompatibility x)
    (hs : ∀ l, Alg_102 g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.projective_chart_condition_1 o z ∧ (a • η).BaseChangeCompatibility z ∧ ∀ l, Alg_102 (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.chart_multiple_size_bound hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, h_loc_2631, hws⟩ := S.compatible_point_size_bound hG hG' (hS.mono (hG'.le_iterate_of_growth _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact h_loc_2631
    · rw [← Function.iterate_add_apply]; exact hG'.iterate_le_size_add_mul (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.chart_pair_size_bound hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.iterate_le_size_add_mul (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.chart_multiple_size_bound hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.iterate_le_size_add_mul (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end has_bounded_valuations

open has_bounded_valuations in
theorem number_field_valuation_conclusion_holds : number_field_valuation_conclusion := by
  intro G G' blo_104 hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard wed_100 hη
  have hG' : Num_100 G := blo_104.1
  have hR : Pol_100.is_adapted_family G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.algebraic_independent_iff_rat v).1 wed_100
  have h_loc_5629 : ∀ i, ∃ o z, S.ω.projective_chart_condition_1 o z ∧ (a i • η i).BaseChangeCompatibility z ∧ ∀ l, Alg_102 (G^[3 * g + 2] g) v (z l) :=
    fun i => algebraic_independent_point_bound hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using h_loc_5629
  have hM : g ≤ G^[3 * g + 2] g := hG'.le_iterate_of_growth _ g
  obtain ⟨o', y, hy', h_loc_15097, uniform_points_of_torsion_orbit_sum⟩ :=
    S.independent_coordinates_bound hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', h_loc_15097, fun l => (uniform_points_of_torsion_orbit_sum l).mono ?_⟩
  have hn : n ≤ g := by omega
  have abv_100 : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.mat_101 (by have := hG'.thousand_le_majorant g; omega) (by have := hG'.add_le_iterate_succ_of_le_iterate_2 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up abv_100 (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.iterate_le_jump_2 hle).trans (by simpa using blo_104.2 g)

end Corollaries_1.LogCotangent_1
