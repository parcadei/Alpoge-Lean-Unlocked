import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

namespace w_arith.IntermediateFieldIndependence_2.RestrictedValuations_1

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem sum_smul_basis_change {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem linear_combination_matrix_mul {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, sum_smul_basis_change hQ]
  simp [Matrix.mul_apply]

theorem identity_matrix_sum_smul {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem matrix_eq_of_row_sums_eq {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem exists_matrix_of_mem_span {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem derivation_complement_of_bracket {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := exists_matrix_of_mem_span hf
  have h1 : M * M' = 1 := matrix_eq_of_row_sums_eq he fun i => by rw [← linear_combination_matrix_mul hM hM' i, identity_matrix_sum_smul]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem frame_comparison_of_right_inverse {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : valued_family_condition b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : valued_family_condition b ν e := by
  intro a
  rw [sum_smul_basis_change hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section absolute_value_sum_dedekind_condition

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem uniform_extension_of_element (x : Ω) : uniform_extension_property (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem uniform_extension_finset_forall (hB : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → AbsoluteValueExtensionPoint L t → Prop) (h : ∀ i, uniform_extension_property (p i)) :
    uniform_extension_property fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, uniform_extension_property fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem frame_invariant_eq_of_basis_change {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : is_adapted_family N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : AbsoluteValueExtensionPoint L t} (hm : b.TranslatedFrame γ b') :
    compact_chart_density_gluing Ω (ν b') e = compact_chart_density_gluing Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc compact_chart_density_gluing Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold compact_chart_density_gluing
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = compact_chart_density_gluing Ω (ν b) e := σ.iInf_comp

theorem frame_bound_of_coeff_bounds {N N' : IterateUpperBound L t} (hle : N.1 ≤ N'.1) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : is_adapted_family N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hle_103 : ∀ i j, c i j ∈ N'.1) : is_adapted_family N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, hle_103 i j⟩
  rw [sum_smul_basis_change hc, sum_smul_basis_change hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem exists_adapted_family_and_extension (hN : ∀ b : Valuation Ω ℝ≥0, ValuedSubspaceAxioms Ω V V b) (hM : ValuationActionHypotheses L t)
    {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : is_bounded_subspace ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, is_adapted_family N ν e) ∧ (uniform_extension_property fun b => valued_family_condition b.1 (ν b) e) ∧ Isn_100 fun b => eta_100 (compact_chart_density_gluing Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := exists_matrix_of_mem_span (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := exists_matrix_of_mem_span (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := matrix_eq_of_row_sums_eq he fun i => by rw [← linear_combination_matrix_mul hc hd i, identity_matrix_sum_smul]
  obtain ⟨N', hle, combine_arithmetic_bounds, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have hle_103 : ∀ i j, c i j ∈ N'.1 := fun i j => combine_arithmetic_bounds _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : is_adapted_family N' ν e := frame_bound_of_coeff_bounds hle hr hc hle_103
  have h_loc_1051 : uniform_extension_property fun b => valued_family_condition b.1 (ν b) e := by
    have h1 := uniform_extension_finset_forall hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => uniform_extension_of_element _
    have h2 := uniform_extension_finset_forall hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => uniform_extension_of_element _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, exists_normalized_moment_derivative⟩ := hp b hb
    exact frame_comparison_of_right_inverse hu hc hcd (fun i j => hc1 (i, j)) fun i j => exists_normalized_moment_derivative (i, j)
  refine ⟨⟨N', hR⟩, h_loc_1051, ⟨N', fun b b' h_loc_19963 => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' h_loc_19963
    show eta_100 (compact_chart_density_gluing Ω (ν b) e) = eta_100 (compact_chart_density_gluing Ω (ν b') e)
    rw [frame_invariant_eq_of_basis_change hR γ hm]
  · obtain ⟨x, hx, hp⟩ := h_loc_1051
    refine ⟨x, hx, fun b hb => ?_⟩
    show eta_100 (compact_chart_density_gluing Ω (ν b) e) = 0
    have h1 := (hN b.1).log_derivative_eq_derivative_mul_inv_prod (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (identity_matrix_sum_smul e)] at h1
    rw [h1, Matrix.det_one, map_one, multiplier_one]

theorem independent_frame_comparison (hN : ∀ b : Valuation Ω ℝ≥0, ValuedSubspaceAxioms Ω V V b) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : AbsoluteValueExtensionPoint L t, PeriodPairCorrespondence b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (lie_weight_generator : Submodule.span Ω (Set.range e) = W)
    (finite_place_sum_of_projective_image : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : AbsoluteValueExtensionPoint L t, eta_100 (compact_chart_density_gluing Ω (ν b) e) = eta_100 (b.1 x) + eta_100 (compact_chart_density_gluing Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [lie_weight_generator] at h1
    rw [finite_place_sum_of_projective_image] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [lie_weight_generator, ← finite_place_sum_of_projective_image]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := exists_matrix_of_mem_span (u := f) fun i => by rw [finite_place_sum_of_projective_image, ← lie_weight_generator]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, derivation_complement_of_bracket he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, finite_family_of_valuation_bound, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [finite_place_sum_of_projective_image, PeriodPairCorrespondence.linear_independent_smul_generator hu finite_family_of_valuation_bound] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := exists_matrix_of_mem_span (u := u) fun i => by rw [finite_family_of_valuation_bound, ← finite_place_sum_of_projective_image]; exact Submodule.subset_span ⟨i, rfl⟩
  have h_ne_zero_368 : Q.det ≠ 0 := derivation_complement_of_bracket hf hQ fun i => by
    rw [finite_place_sum_of_projective_image, ← finite_family_of_valuation_bound]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).log_derivative_eq_derivative_mul_inv_prod (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).log_derivative_eq_derivative_mul_inv_prod (ν b) _ u Q hu
  rw [← funext (linear_combination_matrix_mul hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, val_131 ((b.1.ne_zero_iff).mpr (derivation_complement_of_bracket he hM hfe))
    ((b.1.ne_zero_iff).mpr h_ne_zero_368)]

end absolute_value_sum_dedekind_condition

end w_arith.IntermediateFieldIndependence_2.RestrictedValuations_1

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal

theorem valued_frame_criterion : valued_subspace_condition := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have h_loc_19944 : ∀ b : Valuation Ω ℝ≥0, ValuedSubspaceAxioms Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, commuting_matrix_polynomial_relation⟩ := adapted_coordinates_span (Submodule.span Ω (Set.range e))
  obtain ⟨h_loc_23339, h_arg_3553, h_loc_16074⟩ := RestrictedValuations_1.exists_adapted_family_and_extension h_loc_19944 hML hA he
  obtain ⟨-, -, h_finite_53⟩ := RestrictedValuations_1.exists_adapted_family_and_extension h_loc_19944 hML (commuting_matrix_polynomial_relation ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := RestrictedValuations_1.independent_frame_comparison h_loc_19944 hA.1 he hi rfl commuting_matrix_polynomial_relation
  have hp := hML.product x hx
  have h_loc_24996 : (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) e)) =
      (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 x)) + fun b => eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨h_loc_16074, ?_, h_loc_23339, h_arg_3553⟩
  unfold weighted_subspace_height
  rw [h_loc_24996, hML.valuation_extension_condition_77.add _ _ hp.1 h_finite_53, hp.2, zero_add]

end w_arith.IntermediateFieldIndependence_2
