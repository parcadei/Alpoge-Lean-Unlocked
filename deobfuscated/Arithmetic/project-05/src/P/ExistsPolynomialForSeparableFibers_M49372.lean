module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.PolynomialRootSizeBound_M40361
public import P.AlgOfSizeOfMap_M84168
public import P.HomogeneousEvalOfCompatiblePoints_M97920

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem point_specialization_transfer {S : SmoothHomogeneousPresentation} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.FieldValuedPoint S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.FieldValuedPoint M)
    {a₀ : S.G.FieldValuedPoint M} (h₀ : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) a₀)
    (hf : ∀ i ∈ s, S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (f i)) :
    S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (0 : S.G.FieldValuedPoint M) := by
    simpa using valued_point_condition.ScalarTowerExtensions.subgroup_point_specialization S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using valued_point_condition.ScalarTowerExtensions.subgroup_point_specialization S H ha
    (valued_point_condition.ScalarTowerExtensions.subgroup_point_specialization S H h0 hb)

theorem exists_polynomial_for_separable_fibers {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_mem_603 : normalized_homogeneous_specialization G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.FieldValuedPoint K₀} {h_loc_18639 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) (h_loc_8499 : S.binary_witt_polynomials Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.FieldValuedPoint L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.field_point_coordinate_condition_1 g δ o b T) {H : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (hH : S.binary_witt_polynomials δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.FieldValuedPoint Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.FieldValuedPoint S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.projective_chart_condition_1 o' y ∧ Ψ.BaseChangeCompatibility y ∧ ∀ l, Alg_102 (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have h_loc_21209 : S.r + 1 ≤ g := hD.2.2.2.1
  have h_loc_22492 : Pol_100.is_adapted_family G := hT.1.2.1
  have h_loc_23042 : Pol_100.rational_matrix_height_condition G := hT.1.2.2.2.2.2.2.2.2.1
  set h_loc_24140 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with h_arg_1444
  have hx : h_loc_24140.BaseChangeCompatibility x := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) int_109.2.1
  have hxo : x h_loc_18639 = 1 := by simp [h_arg_1444, int_109.1.2.1]
  have exi_115 : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (valued_point_condition.map_polynomial_substitution (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, exists_bounded_automorphy_factor_1⟩ := h_mem_603 S g θ hS K₀ Z h_loc_18639 ζ T₀ int_109 h_loc_8499 L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [exi_115]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨scaled_root_bound, hex⟩ := exists_bounded_automorphy_factor_1 Ω h_loc_24140 x hx hxo
  have h_ne_158 : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.FieldValuedPoint Ω) :=
    {η | κ.Specialises_1 S.E η ∧ δ.Specialises_1 S.E (h_loc_24140 - η) ∧ ∃ y, η.BaseChangeCompatibility y ∧ y h_loc_18639 = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.BaseChangeCompatibility y → y h_loc_18639 = 1 → y ∈ U := by
    rintro η ⟨hκη, h_arg_12630, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h_ne_158 l), Polynomial.IsRoot, Polynomial.eval_map]
    exact scaled_root_bound η y hκη h_arg_12630 hy hyo l
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ η ∈ A, ∃ y, η.BaseChangeCompatibility y ∧ y h_loc_18639 = 1 := fun η hη => hη.2.2
  choose! exists_residue_unit_generator h_mem_2362 h_arg_4745 using co_mul_vec_eq_map_of_real_mul_vec
  have hmaps : Set.MapsTo exists_residue_unit_generator A U := fun η hη => hyU η hη _ (h_mem_2362 η hη) (h_arg_4745 η hη)
  have hinj : Set.InjOn exists_residue_unit_generator A := fun η hη η' complex_coordinates e =>
    HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (h_mem_2362 η hη) (e ▸ h_mem_2362 η' complex_coordinates)
  have h_finite_2 : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := h_finite_2.toFinset
  set Ψ := ∑ η ∈ Af, η
  have h_loc_11736 : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A h_finite_2).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn exists_residue_unit_generator hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have ten_101 : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  obtain ⟨h_loc_230, y₀, h_loc_8506, prime_bound_le, hy0, h_ne_zero_157⟩ := hex inferInstance hlc
  have parameter_pos_1 : h_loc_230 ∈ Af := h_finite_2.mem_toFinset.2 ⟨h_loc_8506, prime_bound_le, y₀, hy0, h_ne_zero_157⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨h_loc_230, parameter_pos_1⟩
  have h_loc_25242 : ∀ η ∈ Af, S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (h_loc_24140 - η) := fun η hη => by
    have h1 := (S.point_condition_iff_specialises δ (h_loc_24140 - η)).2 (h_finite_2.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (Af.card • h_loc_24140 - Ψ) := by
    have e : Af.card • h_loc_24140 - Ψ = ∑ η ∈ Af, (h_loc_24140 - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact point_specialization_transfer Af _ (h_loc_25242 h_loc_230 parameter_pos_1) h_loc_25242
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.FieldValuedPoint S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_loc_24140 = h_loc_24140 + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs h_loc_12784
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.FieldValuedPoint Ω, P.Specialises_1 S.E (S.G.map S.homogeneous φ P) := fun P =>
      HomogeneousCoefficientSystem.FieldValuedPoint.point_specialization_of_base_change (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P) (S.G.base_change_compatibility_map S.homogeneous φ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, h_arg_12630, y, hy, hyo⟩ := h_finite_2.mem_toFinset.1 hη
      rw [h_finite_2.mem_toFinset]
      have h_loc_9540 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (S.G.map S.homogeneous φ (h_loc_24140 - η)) := by
        have h1 := (S.point_condition_iff_specialises δ _).2 (h_arg_12630.trans (hspec (h_loc_24140 - η)))
        rwa [hH] at h1
      have h_loc_3732 := number_field_valuation_hypothesis_2.point_specialization_translate_1 S H h_loc_9540 (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (h_loc_24140 - η) + S.const Ω (-s) = h_loc_24140 - S.G.map S.homogeneous φ η := by
        rw [map_sub, h_loc_12784, map_neg]
        abel
      rw [e] at h_loc_3732
      refine ⟨hκη.trans (hspec η), (S.point_condition_iff_specialises δ _).1 (by rw [hH]; exact h_loc_3732),
        fun l => φ (y l), S.G.base_change_compatibility_map S.homogeneous φ hy, by simp [hyo]⟩
    have h_loc_2541 : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.map_injective_1 S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.map_injective_1 S.homogeneous φ e).symm
      _ = Ψ := by rw [h_loc_2541]
  set sign_order_of_weights_3 : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ sign_order_of_weights_3 := by
    have h1 : AlgebraicIndependent S.E sign_order_of_weights_3 :=
      int_109.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (SmoothHomogeneousPresentation.algebraic_independent_iff_rat S sign_order_of_weights_3).1 h1
  let NaturalMatrixEmbedding : FinitelyIndexedField := { K := Ω, τ := T₀, y := sign_order_of_weights_3, indep := hind }
  have hxs : ∀ l, Alg_102 g sign_order_of_weights_3 (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := int_109.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) sign_order_of_weights_3) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) sign_order_of_weights_3) P = 0
    rw [e]
    exact (valued_point_condition.map_polynomial_substitution (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : Bounded_1 (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (bombieri_lang_height_conjecture_holds_1 (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have h_loc_16179 : ∀ l i, Alg_102 (G (G g)) sign_order_of_weights_3 (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (h_loc_22492 NaturalMatrixEmbedding (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.weight_lt_of_boundary_bound g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have h_mem_2324 : ∀ η ∈ Af, ∀ l, Alg_102 (G^[4] g) sign_order_of_weights_3 (exists_residue_unit_generator η l) := fun η hη l => by
    have complex_coordinates := h_finite_2.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (exists_residue_unit_generator η l) = 0 := by
      rw [Polynomial.eval_map]
      exact scaled_root_bound η _ complex_coordinates.1 complex_coordinates.2.1 (h_mem_2362 η complex_coordinates) (h_arg_4745 η complex_coordinates) l
    have exists_weighted_homogeneous_monic_relation : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.weight_lt_of_boundary_bound (G g)).le)
    have h1 := polynomial_root_size_bound h_loc_23042 NaturalMatrixEmbedding (h_ne_158 l) exists_weighted_homogeneous_monic_relation (h_loc_16179 l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have integral_polynomial_data_1 : S.homogeneous_chart_data (G^[4] g) θ := hS.mono (hG.le_iterate_of_growth 4 g)
  obtain ⟨o', z, hz, h_loc_16655, hzs⟩ := SmoothHomogeneousPresentation.independent_coordinates_bound S h_loc_22492 hG integral_polynomial_data_1 hind hn
    (fun i => (Af.equivFin.symm i : S.G.FieldValuedPoint Ω)) (fun i => exists_residue_unit_generator (Af.equivFin.symm i))
    (fun i => h_mem_2362 _ (h_finite_2.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => h_mem_2324 _ (Af.equivFin.symm i).2 l)
  have h_mem_1279 : ∑ i, (Af.equivFin.symm i : S.G.FieldValuedPoint Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.FieldValuedPoint Ω))]
    exact Finset.sum_coe_sort Af id
  rw [h_mem_1279] at h_loc_16655
  refine ⟨Af.card, Ψ, o', z, hn, h_loc_11736.trans ten_101, nonvanishing_on_closed_ball_of_frequently, hinv, hz, h_loc_16655, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.iterate_le_size_add_mul (by omega) le_rfl

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
