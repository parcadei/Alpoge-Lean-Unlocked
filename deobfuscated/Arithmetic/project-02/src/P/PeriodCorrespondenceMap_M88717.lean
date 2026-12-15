import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 discriminant_error_bound
open scoped NNReal Matrix

namespace degree_valuation_restriction_condition

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem sum_smul_basis_fun (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem standard_basis_valued_family (b : Valuation Ω ℝ≥0) :
    valued_family_condition b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [sum_smul_basis_fun]

theorem valuation_det_le_one_1 (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section absolute_value_sum_dedekind_condition

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem bounded_coordinate_sup_on_top : is_bounded_subspace (fun (b : AbsoluteValueExtensionPoint L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, standard_basis_valued_family b.1⟩,
    IterateUpperBound.box_parametrization_bot, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => standard_basis_valued_family b.1⟩
  intro γ b b' h_cont_63 a
  simp only [sum_smul_basis_fun]
  exact Finset.sup_congr rfl fun i _ => h_cont_63 (a i)

theorem bounded_sup_matrix_action_on_top (k : ValuationNormMeanHypotheses) (h : TrivialPolynomialReduction L t) {ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0}
    (hν : is_bounded_subspace ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    is_bounded_subspace (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν bounded_coordinate_sup_on_top).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).derivation_ratio_eq_shift _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have is_unit_of_matrix_base_change : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [is_unit_of_matrix_base_change] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold exists_factor_cyclic_quotient
  have h_loc_4613 : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
      (ν b w.1 ⊔ Finset.univ.sup fun a => b.1 (w.2 a)) = x} =
      {ν b v ⊔ Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)} := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, hz, rfl⟩
      simp only [g, LinearMap.fst_apply, LinearMap.prod_apply] at hz
      subst hz
      rfl
    · rintro rfl
      exact ⟨g v, ⟨v, rfl⟩, rfl, rfl⟩
  rw [h_loc_4613, csInf_singleton]
  rfl

end absolute_value_sum_dedekind_condition

theorem period_correspondence_map (b : Valuation Ω ℝ≥0) (hN : ValuedSubspaceAxioms Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : PeriodPairCorrespondence b n ⊤) (hl' : PeriodPairCorrespondence b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (dif_105 : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ eta_100 (b m'.det) - eta_100 (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, h_loc_14014⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := PeriodPairCorrespondence.linear_independent_smul_generator he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [h_loc_14014]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.map_zero_1] at h1
    exact zero_ne_one h1
  have hx : ∀ j, ∃ x : Fin r' → Ω, ∑ k, x k • e k = m' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs ▸ Submodule.mem_top)
  choose X hX using hx
  have hy : ∀ k, ∃ y : Fin r' → b.integer, ∑ l, y l • m l = e k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hm _ (he.apply k).le)
  choose Y hY using hy
  let G : Matrix (Fin r') (Fin r') Ω := fun j k => X j k / c k
  let H : Matrix (Fin r') (Fin r') Ω := fun k l => (Y k l : Ω)
  have hG : ∀ j k, b (G j k) ≤ 1 := by
    intro j k
    have h1 := hce fun i => X j i / c i
    have h2 : ∑ i, (X j i / c i) • (c i • e i) = m' j := by
      rw [← hX j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hc i)]
    rw [h2] at h1
    exact (Finset.le_sup (f := fun i => b (X j i / c i)) (Finset.mem_univ k)).trans (h1 ▸ hm' j)
  have hX' : Matrix.of X = G * Matrix.diagonal c := by
    ext j k
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (hc k)).symm
  have lie_bracket_eq_zero_of_ne : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have h_loc_12176 : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have height_bound_prod : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [h_loc_12176, Matrix.det_mul, hX', lie_bracket_eq_zero_of_ne, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have h_ne_zero_1046 : m.det ≠ 0 := fun h0 => dif_105 (by rw [height_bound_prod, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [height_bound_prod, map_mul, map_mul, map_mul, map_prod]
    have h1 := valuation_det_le_one_1 b G hG
    have h2 := valuation_det_le_one_1 b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 dif_105
  have h_loc_1941 : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have h_loc_5390 : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 h_ne_zero_1046
  have h3 := fin_104 hpos hle
  rw [val_131 (Finset.prod_ne_zero_iff.2 h_loc_1941) h_loc_5390, log_prod_1 _ _ h_loc_1941] at h3
  linarith

end degree_valuation_restriction_condition

theorem matrix_bound_holds : valuation_restriction_of_witt_homogeneity := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := degree_valuation_restriction_condition.bounded_sup_matrix_action_on_top k.valuation_group_data h hν Ξ
  refine ⟨hA, ((k.valuation_group_data.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' dif_105
  exact degree_valuation_restriction_condition.period_correspondence_map b.1 (k.valuation_group_data.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) dif_105

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
