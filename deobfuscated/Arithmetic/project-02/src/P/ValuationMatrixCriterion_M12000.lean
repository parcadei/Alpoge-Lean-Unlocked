import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valuation_matrix_criterion : valuation_matrix_condition_3 := by
  intro T h_loc_3728 h_loc_12207 h_loc_18844 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have local_basis_condition := h_loc_12207 L Ω F t hB X b S M hM 2
  have complex_function_degree_condition := h_loc_18844 L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.Pol_101 β.1, (comparison_condition_at M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := complex_function_degree_condition β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.adj_100 β.1).1 (M.par β.1)
    obtain ⟨c', h_ne_zero_1184, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have to_homogeneous_elimination_data : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact h_ne_zero_1184 ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr to_homogeneous_elimination_data
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := frame_valuation X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have uniform_point_valuation_bound : PeriodPairCorrespondence b.1 (frame_valuation X 2 b.1) (X.R 2 0) := by exact_mod_cast local_basis_condition.2.1
  have h_loc_12504 : PeriodPairCorrespondence b.1 ν (X.R 2 0) := h_loc_3728 Ω F P b.1 (frame_valuation X 2 b.1) (X.R 2 0) η uniform_point_valuation_bound
  have key : ∀ q ∈ X.R 2 0, (q ∈ valuation_locus_1 X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [exists_scaled_chart_comparison, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ exists_ball_differentiable_scaled_chart X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((local_basis_condition.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ exists_ball_differentiable_scaled_chart X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((local_basis_condition.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, hlo_136, h_loc_1051⟩ := h_loc_12504
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => hlo_136 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_1801 : ∀ i, e i ∈ valuation_locus_1 X b.1 M P := fun i => (key _ (heR i)).mpr (h_loc_1051.apply i).le
  have hAint : ∀ q ∈ valuation_locus_1 X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q hlo_100
    have h_monic_15 : q ∈ X.R 2 0 := hlo_100.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hlo_136 ▸ h_monic_15)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ h_monic_15).mp hlo_100
    rw [h_loc_1051 a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : valued_family_condition b.1 (affine_relation_bifiltration_transfer b.1 (valuation_locus_1 X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e h_loc_1051.integral_extension_map h_mem_1801 hAint
  refine ⟨⟨r, e, hlo_136, hG⟩, fun q hq => ?_⟩
  have heq : affine_relation_bifiltration_transfer b.1 (valuation_locus_1 X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hlo_136 ▸ hq)
    rw [hG a, h_loc_1051 a]
  rw [heq]
  exact (key q hq).symm

end w_arith.ValuedFieldExtensions_5.Loc
