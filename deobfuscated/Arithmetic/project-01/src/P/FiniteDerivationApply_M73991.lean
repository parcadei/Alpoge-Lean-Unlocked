module
public import P.ModelCoordinate_M85616
public import P.InvMemLocalizationOfDvd_M05911

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity

open MvPolynomial valuation_level_condition Matrix w_arith.number_field_valuation_condition_1 PolynomialAlgebra_1

def localized_reduction_entry {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
    {k : Type} [Field k] {ρ : F.ResidueFieldSpecialization k} {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    (P : LocalizedReductionModel ρ h T) (b : Fin g) (c : F.index_type) : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord :=
  letI := P.algebra
  P.approximate_translations_of_small_range.coordinate_derivations_1 b (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c) *
    ((coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ : (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord)ˣ)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}

private theorem det_update_row_eq_sum {L : Type} [CommRing L] (M : Matrix (Fin g) (Fin g) L) (a : Fin g)
    (x : Fin g → L) : (M.updateRow a x).det = ∑ j, x j * (M.updateRow a (Pi.single j 1)).det := by
  rw [det_eq_sum_mul_adjugate_row _ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, updateRow_idem, updateRow_self]

private theorem coordinate_norm_is_unit {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : CompatibleCoordinateModel F B)
    (a : Fin g) : IsUnit (π.weighted_norm_mul_le a) := by
  unfold CompatibleCoordinateModel.weighted_norm_mul_le coordinate_factor_2
  split_ifs
  exacts [isUnit_one, π.polynomial_compatibility_7]

def coordinate_model_matrix {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : CompatibleCoordinateModel F B) :
    Matrix (Fin g) (Fin g) K :=
  fun a j => π.polynomial_eq_1.polynomial_list_entry π.base a j / algebraMap B K (π.weighted_norm_mul_le a)

private theorem model_coordinate_expansion {B E : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : CompatibleCoordinateModel F B) (ι : E → F.rank_condition_eq) (e : E) (a : Fin g) :
    algebraMap B K (model_coordinate π ι e a) = ∑ j, coordinate_model_matrix π a j * F.index_eq (ι e) j := by
  obtain ⟨u, hu⟩ := coordinate_norm_is_unit π a
  have hw : algebraMap B K (Ring.inverse (π.weighted_norm_mul_le a)) = (algebraMap B K (π.weighted_norm_mul_le a))⁻¹ := by
    rw [← hu, Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : algebraMap R K (F.minor (Function.update π.base a (ι e))) = π.polynomial_eq_1.volume *
      ((Matrix.of fun i j => F.index_eq (π.base i) j).updateRow a (F.index_eq (ι e))).det := by
    rw [IsScalarTower.algebraMap_apply R B K, ← π.scaled_minor_formula, π.polynomial_eq_1.matrix_strict_bound, π.eq_trans_2]
    congr 2
    ext i j
    by_cases hi : i = a
    · subst hi
      simp
    · simp [hi]
  rw [model_coordinate, map_mul, hw, ← IsScalarTower.algebraMap_apply, hm, det_update_row_eq_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coordinate_model_matrix, GeneratingPointData.polynomial_list_entry, π.eq_trans_2]
  ring

private theorem finite_derivation_apply {B S ι : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : Finset ι) (f : ι → Derivation B S S) (z : S) : (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem localization_coordinate_identity {k : Type} [Field k] {ρ : F.ResidueFieldSpecialization k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : LocalizedReductionModel ρ h T) (a : Fin g) (z : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) :
    (letI := P.algebra; (P.approximate_translations_of_small_range.coordinate_derivations_1 a z : K)) = ∑ j, coordinate_model_matrix P.patch a j * F.deriv j z := by
  letI := P.algebra
  have h1 := P.standard.2.2.2.2.2.2 a z
  have hw : algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K (P.patch.weighted_norm_mul_le a) ≠ 0 := ((coordinate_norm_is_unit P.patch a).map _).ne_zero
  simp only [GeneratingPointData.field, finite_derivation_apply, Derivation.smul_apply,
    P.patch.deriv_eq, smul_eq_mul] at h1
  simp only [coordinate_model_matrix, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hw, mul_comm, h1]

private theorem derivation_mem_adjoin_1 {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation ℤ S S) (s : Set S) (hb : ∀ b, D (algebraMap B S b) ∈ Algebra.adjoin B s)
    (hs : ∀ x ∈ s, D x ∈ Algebra.adjoin B s) : ∀ z ∈ Algebra.adjoin B s, D z ∈ Algebra.adjoin B s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap b => exact hb b
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def restrict_derivation_to_subalgebra {B : Type} [CommRing B] [Algebra B K] (A : Subalgebra B K)
    (D : Derivation ℤ K K) (hA : ∀ z ∈ A, D z ∈ A) : Derivation ℤ A A where
  toFun z := ⟨D (z : K), hA _ z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

private theorem congruence_inverse_cancel {L : Type} [Field L] (A M N v : Matrix (Fin g) (Fin g) L)
    (hN : N = M * Aᵀ) (dif_105 : IsUnit N.det) : Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = v := by
  have h1 : Aᵀ * (N⁻¹ * M) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, ← hN, nonsing_inv_mul _ dif_105]
  calc Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = (Aᵀ * (N⁻¹ * M)) * v * (Aᵀ * (N⁻¹ * M))ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = v := by rw [h1]; simp

private theorem dot_product_congruence {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

private theorem sum_bilinear_eq_congruence {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) := by
  have h1 : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, dot_product_congruence]

private theorem log_deriv_sub_eq_log_deriv_div {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (u u' : Sˣ) :
    D u * ↑u⁻¹ - D u' * ↑u'⁻¹ = D (↑u * ↑u'⁻¹) * (↑u' * ↑u⁻¹) := by
  have h1 : D (↑u'⁻¹ : S) = -(↑u'⁻¹ : S) ^ 2 * D u' := by
    have := D.leibniz_of_mul_eq_one (a := (↑u'⁻¹ : S)) (b := ↑u') (by simp)
    simpa [smul_eq_mul] using this
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul]
  have hu : (u : S) * ↑u⁻¹ = 1 := u.mul_inv
  have hu' : (u' : S) * ↑u'⁻¹ = 1 := u'.mul_inv
  linear_combination (D u' * ↑u'⁻¹ * (↑u * ↑u⁻¹) - D u * ↑u⁻¹) * hu' + (D u' * ↑u'⁻¹) * hu

private theorem patch_derivation_coordinate_ratio {k : Type} [Field k] {ρ : F.ResidueFieldSpecialization k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : LocalizedReductionModel ρ h T) (b : Fin g) (c : F.index_type) :
    (localized_reduction_entry P b c : K) = ∑ l, coordinate_model_matrix P.patch b l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin)) := by
  letI := P.algebra
  show (P.approximate_translations_of_small_range.coordinate_derivations_1 b (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c) : K) *
    (F.coord F.origin / F.coord c) = _
  rw [localization_coordinate_identity, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show coordinate_model_matrix P.patch b l * F.deriv l (F.coord c / F.coord F.origin) * (F.coord F.origin / F.coord c) = _
  rw [div_eq_mul_inv _ (F.coord c / F.coord F.origin), inv_div]
  ring

theorem finite_field_condition_of_matrix (h₁ : polynomial_coefficient_condition_50) (h₂ : polynomial_elimination_condition_15) : polynomial_evaluation_condition_29 := by
  intro R K E Θ _ _ _ _ g F ι Λ k _ ρ h T _ _ _ _ P hg hh ⟨o, ho⟩ h_arg_11916
  letI := P.algebra
  refine ⟨{ η := model_coordinate P.patch ι, det_eq := ?_, ℓ := localized_reduction_entry P, sub_mem := ?_, fderiv_eq_quadratic_integral := ?_ }, rfl⟩
  · intro I
    rw [h_arg_11916.2.1 I]
    exact h₁ R K g F (localization_relation_of_weighted_sum_eq_zero K h) P.patch hg (ι ∘ I)
  · intro b c c'
    have hlc := P.standard.2.2.1
    have key := log_deriv_sub_eq_log_deriv_div (P.approximate_translations_of_small_range.coordinate_derivations_1 b) (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)
      (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c')
    change P.approximate_translations_of_small_range.red (localized_reduction_entry P b c) - P.approximate_translations_of_small_range.red (localized_reduction_entry P b c') ∈ P.approximate_translations_of_small_range.overlap c c'
    rw [← map_sub, show localized_reduction_entry P b c - localized_reduction_entry P b c' = _ from key, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hx : ((coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) *
          ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c')⁻¹) ∈ P.approximate_translations_of_small_range.local_ideal_lift c' := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c, by simp⟩
      convert P.approximate_translations_of_small_range.chart_le_overlap_1 c c' (P.approximate_translations_of_small_range.field_mem_fiber b c' _ (P.approximate_translations_of_small_range.reduction_mem_chart c' _ hx)) using 1
      exact (P.approximate_translations_of_small_range.action_red b _).symm
    · have hy : ((coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c' : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) *
          ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹) ∈ P.approximate_translations_of_small_range.local_ideal_lift c := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c', by simp⟩
      exact P.approximate_translations_of_small_range.chart_le_overlap c c' (P.approximate_translations_of_small_range.reduction_mem_chart c _ hy)
  · intro f i
    obtain ⟨v, d, hd₁, hd₂, hd₃, h_le_2633, h_arg_10747⟩ := h_arg_11916.2.2 f i
    have hle : localization_relation_of_weighted_sum_eq_zero K (F.den o) ≤ localization_relation_of_weighted_sum_eq_zero K h := (field_ring_condition_holds_1 R K F.injective h hh).2 _ ho
    have h_loc_2086 : algebraMap R K (F.jacobian f) ≠ 0 := fun e =>
      ρ.jacobian_reduction_ne_zero f (by rw [F.injective (e.trans (map_zero _).symm), map_zero])
    have hbase : ∀ c (b : localization_relation_of_weighted_sum_eq_zero K h), d c (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K b) =
        algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K ((P.patch.univariate_coordinate_grading f).part i b) :=
      fun c => h₂ R K g F (localization_relation_of_weighted_sum_eq_zero K h) P.patch f i (d c) h_loc_2086 (hd₁ c)
    have hsub : ∀ c, ∀ w ∈ exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K (F.den o)) F.coord c, w ∈ exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K h) F.coord c := by
      intro c w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a', rfl⟩ := hx
        exact div_coordinate_mem_chart_1 F.coord a' c
      | algebraMap b => exact Subalgebra.algebraMap_mem (exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K h) F.coord c) (⟨b, hle b.2⟩ : localization_relation_of_weighted_sum_eq_zero K h)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have h_loc_84 : ∀ c a, d c (F.coord a / F.coord c) ∈ exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K h) F.coord c :=
      fun c a => hsub c _ (hd₂ o c a)
    have h_loc_20120 : ∀ c, ∀ z ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord, d c z ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord := by
      intro c
      refine derivation_mem_adjoin_1 (B := localization_relation_of_weighted_sum_eq_zero K h) (d c) _ (fun b => ?_) ?_
      · rw [hbase]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have e : F.coord a / F.coord b = F.coord a / F.coord c * (F.coord b / F.coord c)⁻¹ := by
          rw [inv_div, div_mul_div_cancel₀ (F.selected_coordinate_ne_zero_of_minor_ne_zero c)]
        have hT : ∀ x y, F.coord x / F.coord y ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord := div_mem_coordinate_field _ _
        have hD : ∀ x, d c (F.coord x / F.coord c) ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord :=
          fun x => chart_coordinate_le_transform _ _ c (h_loc_84 c x)
        have hI : (F.coord b / F.coord c)⁻¹ ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord := by
          rw [inv_div]
          exact hT c b
        show d c (F.coord a / F.coord b) ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord
        rw [e, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem (hT a c) (mul_mem (neg_mem (pow_mem hI 2)) (hD b))) (mul_mem hI (hD a))
    have hcoe : ∀ a c, (((coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a *
        (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ : (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord)ˣ) :
          witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) : K) = F.coord a / F.coord c := fun a c => by
      show F.coord a / F.coord F.origin * (F.coord F.origin / F.coord c) = _
      exact div_mul_div_cancel₀ (F.selected_coordinate_ne_zero_of_minor_ne_zero _)
    have h_loc_12721 : ∀ c, ∀ x ∈ exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K h) F.coord c, ∃ w ∈ coordinate_subalgebra (localization_relation_of_weighted_sum_eq_zero K h)
        (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin) c, (w : K) = x := by
      intro c x hx
      have is_unit_of_matrix_base_change : exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K h) F.coord c ≤ (coordinate_subalgebra (localization_relation_of_weighted_sum_eq_zero K h)
          (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin) c).map (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩, hcoe a c⟩
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.1 (is_unit_of_matrix_base_change hx)
      exact ⟨w, hw, rfl⟩
    let d' : F.index_type → Derivation ℤ (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) :=
      fun c => restrict_derivation_to_subalgebra (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) (d c) (h_loc_20120 c)
    let analytic_polynomial_bound_3 : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => F.index_eq (P.patch.base i) j
    let mul_pair_matrix_eq_mul_single : Matrix (Fin g) (Fin g) (localization_relation_of_weighted_sum_eq_zero K h) :=
      Matrix.of fun i a => model_coordinate P.patch id (P.patch.base i) a
    have h_loc_21998 : IsUnit mul_pair_matrix_eq_mul_single.det := by
      rw [h₁ R K g F (localization_relation_of_weighted_sum_eq_zero K h) P.patch hg P.patch.base, ← P.patch.scaled_minor_formula]
      exact P.patch.polynomial_compatibility_7
    have analytic_extension_condition_14 : mul_pair_matrix_eq_mul_single.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) = analytic_polynomial_bound_3 * (coordinate_model_matrix P.patch)ᵀ := by
      ext i a
      simp only [Matrix.map_apply, Matrix.of_apply, mul_pair_matrix_eq_mul_single, analytic_polynomial_bound_3, Matrix.mul_apply, transpose_apply]
      rw [model_coordinate_expansion]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : (mul_pair_matrix_eq_mul_single⁻¹).map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) = (mul_pair_matrix_eq_mul_single.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K))⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, mul_nonsing_inv _ h_loc_21998, Matrix.map_one _ (map_zero _) (map_one _)]
    let fin_108 : Matrix (Fin g) (Fin g) (localization_relation_of_weighted_sum_eq_zero K h) := fun i i' =>
      ⟨F.index_eq (P.patch.base i) ⬝ᵥ v *ᵥ F.index_eq (P.patch.base i'), hle (h_le_2633 o _ _)⟩
    have hX : fin_108.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) = analytic_polynomial_bound_3 * v * analytic_polynomial_bound_3ᵀ := by
      ext i i'
      show F.index_eq (P.patch.base i) ⬝ᵥ v *ᵥ F.index_eq (P.patch.base i') = _
      simp only [analytic_polynomial_bound_3, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let v' : Matrix (Fin g) (Fin g) (localization_relation_of_weighted_sum_eq_zero K h) := mul_pair_matrix_eq_mul_single⁻¹ * fin_108 * (mul_pair_matrix_eq_mul_single⁻¹)ᵀ
    have hv' : (coordinate_model_matrix P.patch)ᵀ * v'.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) * coordinate_model_matrix P.patch = v := by
      have h_loc_10199 : IsUnit (mul_pair_matrix_eq_mul_single.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K)).det := by
        have := h_loc_21998.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K)
        rw [RingHom.map_det] at this
        exact this
      rw [show v'.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) = (mul_pair_matrix_eq_mul_single.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K))⁻¹ *
          (analytic_polynomial_bound_3 * v * analytic_polynomial_bound_3ᵀ) * ((mul_pair_matrix_eq_mul_single.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K))⁻¹)ᵀ by
        simp only [v', Matrix.map_mul, transpose_map, hinv, hX]]
      rw [analytic_extension_condition_14] at h_loc_10199 ⊢
      exact congruence_inverse_cancel _ analytic_polynomial_bound_3 _ v rfl h_loc_10199
    have hℓ := patch_derivation_coordinate_ratio P
    refine ⟨v', d', fun c b => Subtype.ext (hbase c b), fun c z hz => ?_, fun c z => ?_, fun a e e' => ?_⟩
    · change z ∈ P.approximate_translations_of_small_range.local_ideal_lift c at hz
      change d' c z ∈ P.approximate_translations_of_small_range.local_ideal_lift c
      rw [P.standard.2.2.1] at hz ⊢
      refine derivation_mem_adjoin_1 (d' c) _ (fun b => ?_) ?_ z hz
      · rw [show d' c (algebraMap _ _ b) = algebraMap _ _ ((P.patch.univariate_coordinate_grading f).part i b) from
          Subtype.ext (hbase c b)]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw, hwz⟩ := h_loc_12721 c _ (h_loc_84 c a)
        have h_loc_24226 : d' c ((coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a *
            (coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ : (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord)ˣ) :
              witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) = w := by
          refine Subtype.ext ?_
          show d c _ = _
          rw [hwz]
          exact congrArg (d c) (hcoe a c)
        rw [h_loc_24226]
        exact hw
    · apply Subtype.ext
      have h_loc_9670 : P.approximate_translations_of_small_range.origin = F.origin := P.standard.2.2.2.2.2.1
      show d c (z : K) = ((d' P.approximate_translations_of_small_range.origin z - ∑ a, ∑ b,
        v' a b • (localized_reduction_entry P b c * P.approximate_translations_of_small_range.coordinate_derivations_1 a z) : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) : K)
      rw [h_loc_9670, hd₃ c z]
      push_cast
      congr 1
      rw [← hv', ← sum_bilinear_eq_congruence]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show _ = algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K (v' a b) * ((localized_reduction_entry P b c : K) * (P.approximate_translations_of_small_range.coordinate_derivations_1 a z : K))
      rw [hℓ b c, localization_coordinate_identity]
      rfl
    · have hη : ∀ e, (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) ∘ model_coordinate P.patch ι e =
          coordinate_model_matrix P.patch *ᵥ F.index_eq (ι e) :=
        fun e => funext fun a => model_coordinate_expansion P.patch ι e a
      have h_cont_63 : ∀ w : Fin g → localization_relation_of_weighted_sum_eq_zero K h, (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) ∘ (v' *ᵥ w) =
          v'.map (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) *ᵥ ((algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K) ∘ w) :=
        fun w => funext fun a => RingHom.map_mulVec _ _ _ _
      apply P.patch.injective
      show algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K (2 ^ g * algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (Λ.t a) ^ 2 *
          (model_coordinate P.patch ι e ⬝ᵥ v' *ᵥ model_coordinate P.patch ι e')) =
        algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K (∑ c, algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (Λ.R a e e' c) *
          (P.patch.univariate_coordinate_grading f).part i (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (Λ.t c)))
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, RingHom.map_dotProduct, h_cont_63, hη, hη,
        dot_product_congruence, hv', ← IsScalarTower.algebraMap_apply, h_arg_10747 a e e', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← hbase F.origin, ← IsScalarTower.algebraMap_apply]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity
