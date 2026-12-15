module
public import P.ModelCoordinate_M85616

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity

open MvPolynomial valuation_level_condition Matrix w_arith.number_field_valuation_condition_1 PolynomialAlgebra_1 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}

private theorem mem_witt_transform_of_extension (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ witt_transform_of_linear_independent R y) : x ∈ witt_transform_of_linear_independent B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def admissible_auxiliary_polynomial {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ witt_transform_of_linear_independent R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem admissible_auxiliary_polynomial.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : admissible_auxiliary_polynomial y h x)
    (hx' : admissible_auxiliary_polynomial y h x') : admissible_auxiliary_polynomial y h (x + x') := by
  obtain ⟨M, hM, first_period_eq⟩ := hx
  obtain ⟨N, hN, lie_103⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [first_period_eq h0, lie_103 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((witt_transform_of_linear_independent R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((witt_transform_of_linear_independent R y).algebraMap_mem h) _) hN)

private theorem admissible_auxiliary_polynomial.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : admissible_auxiliary_polynomial y h x)
    (hx' : admissible_auxiliary_polynomial y h x') : admissible_auxiliary_polynomial y h (x * x') := by
  obtain ⟨M, hM, first_period_eq⟩ := hx
  obtain ⟨N, hN, lie_103⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [first_period_eq h0, lie_103 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem admissible_auxiliary_polynomial.weight_parity_of_finite_steps {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ witt_transform_of_linear_independent R y) :
    admissible_auxiliary_polynomial y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem admissible_auxiliary_polynomial_of_localization {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) y) : admissible_auxiliary_polynomial y h x := by
  have hbase : ∀ b ∈ localization_relation_of_weighted_sum_eq_zero K h, admissible_auxiliary_polynomial y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact admissible_auxiliary_polynomial.weight_parity_of_finite_steps (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact admissible_auxiliary_polynomial.weight_parity_of_finite_steps ((witt_transform_of_linear_independent R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact admissible_auxiliary_polynomial.weight_parity_of_finite_steps (div_mem_coordinate_field R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem exists_witt_transform_family {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : CompatibleCoordinateModel F B) (c : F.rank_condition_eq) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ witt_transform_of_linear_independent B F.coord) ∧
      (∀ m, V m ∈ witt_transform_of_linear_independent R F.coord) ∧ ∀ j, F.index_eq c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.polynomial_eq_1.gradient F.origin c
  rw [π.eq_trans_2] at hgr
  have hy : F.coord F.origin ≠ 0 := F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ witt_transform_of_linear_independent B F.coord) ∧
      (∀ m, V m ∈ witt_transform_of_linear_independent R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.index_eq c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.index_eq c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v wed_100 =>
    obtain ⟨w, hw, a, b, rfl⟩ := wed_100
    have hw' : w / F.coord F.origin ^ 2 ∈ witt_transform_of_linear_independent B F.coord := (coordinate_estimate_map B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (div_mem_coordinate_field B _ a F.origin))
      · exact mul_mem hw' (div_mem_coordinate_field B _ b F.origin)
    · cases t
      · exact div_mem_coordinate_field R _ b F.origin
      · exact div_mem_coordinate_field R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ wed_100 hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := wed_100
    obtain ⟨κ', _, U', V', hU', hV', h_loc_13598⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, h_loc_13598 j]
    rfl
  | smul r v _ wed_100 =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := wed_100
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((witt_transform_of_linear_independent B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem evaluation_of_weighted_forms {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : CompatibleCoordinateModel F B) (L : Fin g → witt_transform_of_linear_independent B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.weighted_norm_mul_le i) * ev (L i v) = π.polynomial_eq_1.field π.base i v) {E : Type}
    (ι : E → F.rank_condition_eq) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → witt_transform_of_linear_independent B F.coord)
    (hrep : ∀ j, F.index_eq (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (model_coordinate π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.weighted_norm_mul_le a) := by
    unfold CompatibleCoordinateModel.weighted_norm_mul_le coordinate_factor_2
    split_ifs
    · exact isUnit_one
    · exact π.polynomial_compatibility_7
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, model_coordinate, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.polynomial_eq_1.field π.base a f =
      ∑ j, π.polynomial_eq_1.polynomial_list_entry π.base a j * F.deriv j f := fun f => by
    rw [π.polynomial_eq_1.derivative_eq_det_update_row, ← π.polynomial_eq_1.sum_mul_eq_volume_det_update_row]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.weighted_norm_mul_le a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.polynomial_eq_1.polynomial_list_entry π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.polynomial_eq_1.minor_update_expansion π.base a (ι e)
  rw [π.eq_trans_2, π.scaled_minor_formula] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem pole_eq_reduction_inv {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : CompatibleCoordinateModel F B} {𝒟 : approximate_root_translation_type F B T} (hs : π.LargeParameterHypotheses 𝒟) (c : F.index_type) :
    𝒟.pole c = 𝒟.red ↑(coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (localization_relation_of_weighted_sum_eq_zero K h) T] [CommRing T']
  [Algebra (localization_relation_of_weighted_sum_eq_zero K h') T']

private theorem conjugate_point_translation {conjugate_point_condition h_arg_840 : Type} [CommRing conjugate_point_condition] [Algebra T conjugate_point_condition] [CommRing h_arg_840]
    [Algebra T' h_arg_840] {n n' : ℕ}
    {𝒟 : ApproximateRootTranslations g n n' F.index_type (localization_relation_of_weighted_sum_eq_zero K h) (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) T conjugate_point_condition}
    {h_arg_11444 : ApproximateRootTranslations g n n' F.index_type (localization_relation_of_weighted_sum_eq_zero K h') (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) T' h_arg_840}
    (hb : 𝒟.base = algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T) (hb' : h_arg_11444.base = algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹)
    (hp' : ∀ c, h_arg_11444.pole c = h_arg_11444.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹)
    (ψ : 𝒟.RootTranslationMorphism_1 h_arg_11444)
    (hc : ∀ r, ψ.map_additive_coeffs (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T (algebraMap R _ r)) =
      algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ witt_transform_of_linear_independent R F.coord) (h₁ : x ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord)
    (h₂ : x ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = h_arg_11444.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹) =
      h_arg_11444.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.map_pole]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)) =
      h_arg_11444.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := h_arg_11444.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) =
        ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a) *
          ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) =
        ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a) *
          ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) =
        algebraMap (localization_relation_of_weighted_sum_eq_zero K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) =
        algebraMap (localization_relation_of_weighted_sum_eq_zero K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.residue_expansion_of_constant, h_arg_11444.residue_expansion_of_constant, ψ.on_fun_algebra_map, hb, hb', hc]
  | add x x' hx hx' ihx h_arg_4703 =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) =
        ⟨x, mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx⟩ + ⟨x', mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) =
        ⟨x, mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx⟩ + ⟨x', mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx) (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx), h_arg_4703 (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx') (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx')]
  | mul x x' hx hx' ihx h_arg_4703 =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) =
        ⟨x, mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx⟩ * ⟨x', mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) =
        ⟨x, mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx⟩ * ⟨x', mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx) (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx), h_arg_4703 (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h) hx') (mem_witt_transform_of_extension (localization_relation_of_weighted_sum_eq_zero K h') hx')]

private theorem approximate_root_translations_of_localization {conjugate_point_condition h_arg_840 : Type} [CommRing conjugate_point_condition] [Algebra T conjugate_point_condition] [CommRing h_arg_840]
    [Algebra T' h_arg_840] {n n' : ℕ} {π : CompatibleCoordinateModel F (localization_relation_of_weighted_sum_eq_zero K h)} {π' : CompatibleCoordinateModel F (localization_relation_of_weighted_sum_eq_zero K h')}
    {𝒟 : ApproximateRootTranslations g n n' F.index_type (localization_relation_of_weighted_sum_eq_zero K h) (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) T conjugate_point_condition}
    {h_arg_11444 : ApproximateRootTranslations g n n' F.index_type (localization_relation_of_weighted_sum_eq_zero K h') (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) T' h_arg_840}
    (hb : 𝒟.base = algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T) (hb' : h_arg_11444.base = algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h) F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹)
    (hp' : ∀ c, h_arg_11444.pole c = h_arg_11444.red ↑(coordinate_ratio_unit (localization_relation_of_weighted_sum_eq_zero K h') F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (localization_relation_of_weighted_sum_eq_zero K h) K (π.weighted_norm_mul_le i) * (𝒟.coordinate_derivations_1 i v : K) =
      π.polynomial_eq_1.field π.base i v)
    (hf' : ∀ i v, algebraMap (localization_relation_of_weighted_sum_eq_zero K h') K (π'.weighted_norm_mul_le i) * (h_arg_11444.coordinate_derivations_1 i v : K) =
      π'.polynomial_eq_1.field π'.base i v) (ψ : 𝒟.RootTranslationMorphism_1 h_arg_11444)
    (hc : ∀ r, ψ.map_additive_coeffs (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T (algebraMap R _ r)) =
      algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.rank_condition_eq) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.map_additive_coeffs (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T (model_coordinate π ι e i))) =
      fun i => algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T' (model_coordinate π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := exists_witt_transform_family π (ι e)
  choose N hN lie_103 using fun m => admissible_auxiliary_polynomial_of_localization F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have h_mem_2352 : H ∈ witt_transform_of_linear_independent R F.coord := (witt_transform_of_linear_independent R F.coord).algebraMap_mem h
  have analytic_differentiability_13 : ∀ m, H ^ M * U m ∈ witt_transform_of_linear_independent R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem h_mem_2352 _) (hN m)
  have first_period_eq : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => lie_103 m h0
  let V₁ : κ → witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord := fun m => ⟨V m, mem_witt_transform_of_extension _ (hV m)⟩
  let V₂ : κ → witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord := fun m => ⟨V m, mem_witt_transform_of_extension _ (hV m)⟩
  have hc₁ := evaluation_of_weighted_forms π _ _ hf ι e U V₁ hrep
  have hc₂ := evaluation_of_weighted_forms π' _ _ hf' ι e U V₂ hrep
  let χ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord := ⟨H ^ M, mem_witt_transform_of_extension _ (pow_mem h_mem_2352 _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, first_period_eq h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord :=
        (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, mem_witt_transform_of_extension _ h_mem_2352⟩ : witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (localization_relation_of_weighted_sum_eq_zero K h) (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord) (model_coordinate π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.coordinate_derivations_1 a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, h_arg_11444.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (conjugate_point_translation hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply h_arg_11444.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.map_additive_coeffs (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T
      (model_coordinate π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * h_arg_11444.red (h_arg_11444.coordinate_derivations_1 b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.map_additive_coeffs (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T (model_coordinate π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.on_fun_algebra_map, ← hb, ← 𝒟.residue_expansion_of_constant, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.action_red]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (h_arg_11444.action_red b (V₂ m)).symm.trans ((congrArg (h_arg_11444.field b) (hV₂ m)).trans
      (ψ.field_on_fun b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_loc_1778 : χ u = h_arg_11444.red ⟨H ^ M, mem_witt_transform_of_extension _ (pow_mem h_mem_2352 _)⟩ :=
    conjugate_point_translation hb hb' hp hp' ψ hc (pow_mem h_mem_2352 _) _ _
  have h_loc_6669 : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      h_arg_11444.red ⟨H ^ M * U m, mem_witt_transform_of_extension _ (analytic_differentiability_13 m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (conjugate_point_translation hb hb' hp hp' ψ hc (analytic_differentiability_13 m) _ _)
  have h_loc_15115 : χ u * algebraMap T' _ (algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T' (model_coordinate π' ι e b)) =
      h_arg_11444.red (⟨H ^ M, mem_witt_transform_of_extension _ (pow_mem h_mem_2352 _)⟩ *
        algebraMap (localization_relation_of_weighted_sum_eq_zero K h') (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) (model_coordinate π' ι e b)) := by
    simp only [RingHom.map_mul, h_arg_11444.residue_expansion_of_constant, hb', h_loc_1778]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ h_loc_15115.symm)
  simp only [Finset.mul_sum, ← mul_assoc, h_loc_6669, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (localization_relation_of_weighted_sum_eq_zero K h') (witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) (model_coordinate π' ι e b) :
    witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h') F.coord) : K) = algebraMap (localization_relation_of_weighted_sum_eq_zero K h') K (model_coordinate π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem field_ring_compatibility_5 : polynomial_degree_condition_78 := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.map_additive_coeffs (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T (algebraMap R _ r)) =
      algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.map_coord (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.map_additive_coeffs (P.approximate_translations_of_small_range.base (model_coordinate P.patch ι e i))) =
    fun i => P'.approximate_translations_of_small_range.base (model_coordinate P'.patch ι e i)
  rw [e₁, e₂]
  exact approximate_root_translations_of_localization P.standard.1 P'.standard.1 (pole_eq_reduction_inv P.standard) (pole_eq_reduction_inv P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.toRootTranslationMorphism_1 hc ι e

end w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity
