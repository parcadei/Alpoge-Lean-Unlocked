import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace natural_field_differentiation

theorem projective_character_matrix_relation {K : Type} [Field K] [Algebra ℂ K] (X : w_arith.V.SchemeSetting_1.ProjectiveImageCriterion ℂ K) (hV : ded_100)
    {n : ℕ} (y : Fin (X.M + 1) → ℂ) (b : Fin (X.M + 1)) (hy : point_character_compatible X y) (hb : y b ≠ 0)
    (M : Fin n → Fin n → K) (A : Fin n → Fin n → ℂ) (hM : ∀ i l, has_value_at X (M i l) y (A i l)) :
    has_value_at X (Matrix.of M).det y (Matrix.of A).det := by
  obtain ⟨q, ev, -, exi_115⟩ := hV ℂ K X y b hy hb
  choose hm he using fun i l => (exi_115 (M i l) (A i l)).1 (hM i l)
  let N : Matrix (Fin n) (Fin n) (exists_column_choice_for_det_product q) := Matrix.of fun i l => ⟨M i l, hm i l⟩
  have h1 : (exists_column_choice_for_det_product q).val N.det = (Matrix.of M).det := by
    rw [AlgHom.map_det]
    congr 1
  have h2 : ev N.det = (Matrix.of A).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i l
    exact he i l
  rw [← h1]
  exact (exi_115 _ _).2 ⟨N.det.2, h2⟩

end natural_field_differentiation

theorem natural_field_differentiation : field_size_bound_2 := by
  intro hV hS h_loc_16063 K _ _ X n b b' D D' z z' U U' W W' ψ ψ' hc hc'
  classical
  have hcont : ContinuousOn ψ U := hc.smooth.continuousOn
  have h1 : ContinuousOn (fun w => ψ w b') U := (continuous_apply b').comp_continuousOn hcont
  have dedekind_valuation : IsOpen (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    h1.isOpen_inter_preimage hc.isOpen.1 isOpen_compl_singleton
  have h2 : ContinuousOn (fun w => (ψ w b')⁻¹ • ψ w) (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    ((h1.mono Set.inter_subset_left).inv₀ fun w hw => hw.2).smul (hcont.mono Set.inter_subset_left)
  have hSo : IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} := by
    have := h2.isOpen_inter_preimage dedekind_valuation hc'.isOpen.2
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_singleton_iff]
    tauto
  refine ⟨hSo, ?_⟩
  set S := {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} with h_loc_17124
  have hex : ∀ w, ∃ v, w ∈ S → v ∈ U' ∧ ψ' v = (ψ w b')⁻¹ • ψ w := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨h_mem_1579, hb', hW'⟩ := hw
      obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, -, -⟩ := hc.point w h_mem_1579
      obtain ⟨v, wed_100, h_loc_13641⟩ := hc'.exists_theta_mem_mul_with_smul_identity _ hW' ((hS ℂ K X _ _ (inv_ne_zero hb')).1 exists_ad_nilpotent_eigenvector_of_row_pairings)
        (by simp [hb'])
      exact ⟨v, fun _ => ⟨wed_100, h_loc_13641⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose T hT using hex
  have com_102 : ∀ w ∈ S, ∀ l, has_value_at X (z' l) (ψ w) (T w l) := by
    intro w hw l
    have h := hc'.value (T w) (hT w hw).1 l
    rw [(hT w hw).2] at h
    have h' := (hS ℂ K X _ (ψ w b') hw.2.1).2 _ _ h
    rwa [smul_inv_smul₀ hw.2.1] at h'
  have h_le_1258 := fun l => h_loc_16063 K X n b D z U W ψ S (z' l) (fun w => T w l) hc hSo
    (fun w hw => hw.1) (fun w hw => com_102 w hw l)
  have hdiff : ∀ l, ∀ w ∈ S, DifferentiableAt ℂ (fun w => T w l) w := fun l w hw =>
    ((h_le_1258 l).1.differentiableOn one_ne_zero).differentiableAt (hSo.mem_nhds hw)
  have hcomp : ∀ w ∈ S, ∀ v l, fderiv ℂ T w v l = fderiv ℂ (fun w => T w l) w v := by
    intro w hw v l
    have := fderiv_pi (φ := fun l x => T x l) (x := w) (fun l => hdiff l w hw)
    exact congrArg (fun f => f v l) this
  refine ⟨T, ?_⟩
  intro w h_mem_1579 hb' hW'
  have hw : w ∈ S := ⟨h_mem_1579, hb', hW'⟩
  obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, hb1, -⟩ := hc.point w h_mem_1579
  have hA : ∀ i l, has_value_at X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l) := by
    intro i l
    rw [hcomp w hw]
    exact (h_le_1258 l).2 w hw i
  refine ⟨(hT w hw).1, (hT w hw).2, differentiableAt_pi.2 fun l => hdiff l w hw, ?_, hA⟩
  have hd := natural_field_differentiation.projective_character_matrix_relation X hV (ψ w) b exists_ad_nilpotent_eigenvector_of_row_pairings (by rw [hb1]; exact one_ne_zero)
    (fun i l => D i (z' l)) (fun i l => fderiv ℂ T w (Pi.single i 1) l) hA
  have dif_105 : (fderiv ℂ T w).det = (Matrix.of fun i l => fderiv ℂ T w (Pi.single i 1) l).det := by
    change LinearMap.det (fderiv ℂ T w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = _
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  rw [dif_105]
  exact hd

end w_arith.uniform_bombieri_lang
