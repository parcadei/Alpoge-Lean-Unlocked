import P.TwoSidedPhaseProductIdentity_M54935
import P.DifferentialBasisOfUnitDet_M97488
import P.ExistsAbsoluteValueExtension_M34868
import P.AlgebraicOfTranscendenceBasis_M73787
import P.DifferentialPairSpanMono_M85736
import P.ValuationAlgebraMapLtOneIff_M01610

namespace w_arith.dyadic_derivation_condition.ValuationIdeals

open Matrix

noncomputable def ten_variable_degree_induction {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem induced_derivation_apply {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    ten_variable_degree_induction φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem derivation_of_differential_mem_span {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (h_loc_8654 : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, h_loc_8654, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem comp_der_apply {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem intermediate_field_valuation_reduction (hR : finite_pair_condition) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ complement_jacobian D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (complement_jacobian D z) ≤ O.valuation (complement_jacobian D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (complement_jacobian D z) < O.valuation (complement_jacobian D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨h_loc_18207, h_mem_1949⟩ := exists_absolute_value_extension (L := L) O
  have h_le_3510 : ∀ a : k, algebraMap k L a ∈ h_loc_18207 := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (h_mem_1949 _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ h_loc_18207 := fun q => by simpa using h_le_3510 (q : k)
  have h_ne_zero_467 : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have h_loc_1133 : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have h_loc_23293 : ∀ x : K, h_loc_18207.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key h_loc_18207 _ (h_loc_1133 x hx), key O _ hx, ← map_inv₀, h_mem_1949]
  have hv1 : ∀ x : K, h_loc_18207.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, h_loc_18207.valuation_le_one_iff, O.valuation_le_one_iff, h_mem_1949, h_loc_23293]
  have log_height_rat_cast_le_1 : ∀ q : ℚ, q ≠ 0 → h_loc_18207.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((h_loc_18207.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key h_loc_18207 _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, h_arg_1297, h_arg_12776, hlo_200⟩ : ∃ l : L → ℚ, valuation_subring_functional_condition h_loc_18207 l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, h_loc_18099, hy0, hy1⟩ := h
      obtain ⟨l, hl, h_loc_8379⟩ := absolute_value_inverse_coordinate_bound h_loc_18207 (h_loc_1133 y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, h_loc_18099, hy0, fun _ => h_loc_8379⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set h_loc_14616 : Fin p → L := fun a => ι (τ a : K) with h_mem_1985
  have h_loc_8092 : AlgebraicIndependent k h_loc_14616 :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨lie_word_valuation_family, hDL⟩ := differential_basis_of_unit_det h_loc_14616 h_loc_8092
  set polynomial_integrality_principle : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with h_loc_24591
  have h_iff_8 : ∀ y, y ∈ polynomial_integrality_principle ↔ ∃ x ∈ E, ι x = y := fun y => by simp [h_loc_24591, hι]
  set g : L → Fin p → L := fun y a => lie_word_valuation_family a y / y with hg
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ y ∈ polynomial_integrality_principle, derivation_eval_quotient k y = ∑ a, g y a • KaehlerDifferential.D k L (h_loc_14616 a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (h_iff_8 y).mp hy
    rw [derivation_eval_quotient, derivation_of_differential_mem_span h_loc_14616 lie_word_valuation_family hDL (algebraic_of_transcendence_basis E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, rea_104⟩ := hR k L h_loc_18207 l polynomial_integrality_principle (T.image ι) h_le_3510 hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 polynomial_integrality_principle.one_mem c
  set coordinate_transform_condition := T.filter (· ≠ 0) with h_loc_6865
  obtain ⟨pol_105, h_mem_1528, h_arg_839⟩ := exists_finite_pair_generators h_loc_18207 l polynomial_integrality_principle
    (coordinate_transform_condition.image fun z => r (derivation_eval_quotient k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, h_loc_6865, Finset.mem_filter]
      rintro _ ⟨z, ⟨h_loc_16434, h_loc_8439⟩, rfl⟩
      exact rea_104 _ (Finset.mem_image_of_mem _ h_loc_16434) (h_loc_1133 z h_loc_8439))
  set Y : Finset L := pol_105 ∪ Finset.univ.image h_loc_14616 ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ polynomial_integrality_principle ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact h_mem_1528 hy
    · exact ⟨(h_iff_8 _).mpr ⟨_, (τ a).2, rfl⟩, h_loc_8092.ne_zero a⟩
    · exact ⟨(h_iff_8 _).mpr ⟨_, h_arg_1297, rfl⟩, h_loc_1133 _ h_arg_12776⟩
  have h_loc_1115 : (Matrix.of fun a i => g (h_loc_14616 i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (h_loc_14616 i) a) = Matrix.diagonal fun i => (h_loc_14616 i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h_loc_8092.ne_zero i)
  obtain ⟨h_loc_24651, h_arg_11770, h_le_3674, h_loc_16502⟩ := exists_invertible_evaluation_matrix h_loc_18207 Y g
    ⟨h_loc_14616, fun i => by simp [hY], h_loc_1115⟩
  choose! e he has_independent_restrictions using h_loc_16502
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (h_loc_24651 i) a with hG
  have h_le_5658 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr h_le_3674)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (lie_word_valuation_family a).liftKaehlerDifferential with hκ
  have h_loc_24204 : ∀ i y, κ i (derivation_eval_quotient k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, derivation_eval_quotient, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_loc_24811 : ∀ i j, κ i (derivation_eval_quotient k (h_loc_24651 j)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_loc_24204]
    have := congrFun (congrFun h_le_5658 i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have h_mem_1829 : ∀ y ∈ Y, ∀ i, κ i (derivation_eval_quotient k y) = e y i := by
    intro y hy i
    rw [h_loc_24204, has_independent_restrictions y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (h_loc_24651 j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, h_le_5658, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, derivation_eval_quotient k y = ∑ i, e y i • derivation_eval_quotient k (h_loc_24651 i) := by
    intro y hy
    have hu : ∀ i, derivation_eval_quotient k (h_loc_24651 i) = ∑ a, g (h_loc_24651 i) a • KaehlerDifferential.D k L (h_loc_14616 a) :=
      fun i => parabolic_lie_automorphism_exp_of_nilpotent_ad _ (hYE _ (h_arg_11770 i)).1
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (has_independent_restrictions y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, h_loc_18207.valuation (∑ i, e y i * (l (h_loc_24651 i) : L) - l y) < 1 := by
    intro y hy
    have := finite_differential_pair_bound hR h_loc_18207 l h_le_3510 hl (ι := Option (Fin p)) (fun o => o.elim y h_loc_24651)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (h_arg_11770 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, h_loc_18207.neg_mem _ h_loc_18207.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have h_mem_128 : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (derivation_eval_quotient k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have h_mem_57 : ∀ y ∈ polynomial_integrality_principle, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have h_ne_zero_152 : ∀ i j, ℓ i (KaehlerDifferential.D k L (h_loc_24651 j)) = if i = j then h_loc_24651 j else 0 := by
    intro i j
    rw [h_mem_57 _ (hYE _ (h_arg_11770 j)).1]
    have hD : KaehlerDifferential.D k L (h_loc_24651 j) = h_loc_24651 j • derivation_eval_quotient k (h_loc_24651 j) := by
      rw [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ (hYE _ (h_arg_11770 j)).2, one_smul]
    rw [hD, map_smul, h_loc_24811, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ differential_pair_span k h_loc_18207 l (↑pol_105 : Set L), (∀ i, κ i w.1 ∈ h_loc_18207) ∧ w.2 ∈ h_loc_18207 ∧
      h_loc_18207.valuation (∑ i, κ i w.1 * (l (h_loc_24651 i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨h_loc_7960, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have h_mem_917 : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp h_loc_7960))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [h_mem_1829 y h_mem_917 i]; exact he y h_mem_917 i
        · simp only [h_mem_1829 y h_mem_917]; exact hV y h_mem_917
      · refine ⟨fun i => by simp, (h_loc_18207.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (h_loc_24651 i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (h_loc_24651 i) - w₁.2) + (∑ i, κ i w₂.1 * l (h_loc_24651 i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (h_loc_24651 i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (h_loc_24651 i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((h_loc_18207.valuation_le_one_iff _).mpr a.2)) h.2.2
  have h_loc_22457 : ∀ z i, ℓ i (derivation_eval_quotient k (ι z)) = κ i (r (derivation_eval_quotient k (ι z), (l (ι z) : L))).1 -
      s * κ i (derivation_eval_quotient k (ι u0)) * ((r (derivation_eval_quotient k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have h_ne_zero_640 : r (derivation_eval_quotient k (ι z), 0) = r (derivation_eval_quotient k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, h_ne_zero_640]
  have h_le_7404 : ∀ z ∈ coordinate_transform_condition, (∀ i, κ i (r (derivation_eval_quotient k (ι z), (l (ι z) : L))).1 ∈ h_loc_18207) ∧
      (r (derivation_eval_quotient k (ι z), (l (ι z) : L))).2 ∈ h_loc_18207 ∧
      h_loc_18207.valuation (∑ i, κ i (r (derivation_eval_quotient k (ι z), (l (ι z) : L))).1 * (l (h_loc_24651 i) : L) -
        (r (derivation_eval_quotient k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (h_arg_839 _ (Finset.mem_image_of_mem _ hz))
  have h_mem_1134 : ∀ z ∈ coordinate_transform_condition, ∀ i, ℓ i (derivation_eval_quotient k (ι z)) ∈ h_loc_18207 := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := h_le_7404 z hz
    rw [h_loc_22457]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [h_mem_1829 _ h_mem_128]; exact he _ h_mem_128 i
  have h_mem_10 : l (ι u0) ≠ 0 → ∀ z ∈ coordinate_transform_condition,
      h_loc_18207.valuation (∑ i, ℓ i (derivation_eval_quotient k (ι z)) * (l (h_loc_24651 i) : L) - l (ι z)) < 1 := by
    intro h_le_8110 z hz
    obtain ⟨h1, h2, h3⟩ := h_le_7404 z hz
    set x := r (derivation_eval_quotient k (ι z), (l (ι z) : L)) with hx
    have exists_bounded_automorphy_factor_1 : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast h_le_8110)
    have local_valuation_transfer_of_variable_family : ∑ i, ℓ i (derivation_eval_quotient k (ι z)) * (l (h_loc_24651 i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (h_loc_24651 i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (h_loc_24651 i) - l (ι u0)) := by
      simp only [h_loc_22457, h_mem_1829 _ h_mem_128, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (h_loc_24651 i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (h_loc_24651 i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * exists_bounded_automorphy_factor_1
    rw [local_valuation_transfer_of_variable_family]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ h_mem_128)
    exact (h_loc_18207.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := coordinate_transform_condition.biUnion fun z => insert (∑ i, ℓ i (derivation_eval_quotient k (ι z)) * (l (h_loc_24651 i) : L))
    (Finset.univ.image fun i => ℓ i (derivation_eval_quotient k (ι z))) with hS
  obtain ⟨φ, hφ1, h_loc_13001⟩ := exists_valuation_preserving_linear_retraction O h_loc_18207 h_mem_1949 S
  have h_loc_704 : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set IsHypersurfacePresentation : Fin p → Derivation k K K := fun i => ten_variable_degree_induction φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with h_loc_9617
  set D₀ : Fin p → Derivation k K K := fun a => ten_variable_degree_induction φ (lie_word_valuation_family a) with h_loc_8654
  have hu : ∀ j, ∃ x ∈ E, ι x = h_loc_24651 j := fun j => (h_iff_8 _).mp (hYE _ (h_arg_11770 j)).1
  choose u h_mem_758 h_arg_8595 using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (h_arg_11770 j)).2 (by rw [← h_arg_8595, h, map_zero])
  have h_loc_829 : ∀ i j, IsHypersurfacePresentation i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [h_loc_9617, induced_derivation_apply, comp_der_apply, ← hι, h_arg_8595, h_ne_zero_152]
    split_ifs
    · rw [← h_arg_8595, h_loc_704]
    · simp
  have h_loc_9779 : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [h_loc_8654, induced_derivation_apply, ← hι]
    have := hDL a b
    simp only [h_mem_1985] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have commuting_matrix_polynomial_relation := algebraic_of_transcendence_basis (L := K) E τ hτ (h_mem_758 j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at commuting_matrix_polynomial_relation
    have h2 := congrArg Δ.liftKaehlerDifferential (derivation_of_differential_mem_span (fun a => (τ a : K)) D₀ h_loc_9779 commuting_matrix_polynomial_relation)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, h_loc_13017, h_loc_14607, hDz⟩ := derivation_expansion_of_hypersurface (fun a => (τ a : K)) D₀ u hu0 hE IsHypersurfacePresentation h_loc_829
  have h_mem_56 : ∀ z ∈ coordinate_transform_condition, ∀ i, IsHypersurfacePresentation i z / z = φ (ℓ i (derivation_eval_quotient k (ι z))) := by
    intro z hz i
    have h_loc_8439 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [h_loc_9617, induced_derivation_apply, comp_der_apply, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • derivation_eval_quotient k (ι z) := by
      rw [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ (h_loc_1133 z h_loc_8439), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ h_loc_8439]
  refine ⟨u, D, h_mem_758, h_loc_13017, h_loc_14607, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => IsHypersurfacePresentation a (z i) / z i with hA
  have h_loc_7099 : complement_jacobian IsHypersurfacePresentation z = A.det := rfl
  have h_loc_7295 : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have h_loc_16434 : z i ∈ coordinate_transform_condition := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, h_mem_56 _ h_loc_16434]
      refine (h_loc_13001 _ ?_).1 (h_mem_1134 _ h_loc_16434 a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, h_loc_16434, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (complement_jacobian D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_loc_14607)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (h_loc_7099 ▸ two_sided_phase_product_identity O A h_loc_7295)), fun hui hzu => ?_⟩
  obtain ⟨i0, mul_vec_mem_kernel⟩ := hui
  have h_le_8110 : l (ι u0) ≠ 0 := hlo_200 ⟨u i0, h_mem_758 i0, hu0 i0, mul_vec_mem_kernel⟩
  have hq : (fun i => l (h_loc_24651 i)) ≠ 0 := by
    intro h0
    have := hV _ h_mem_128
    simp only [show ∀ i, l (h_loc_24651 i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [log_height_rat_cast_le_1 _ h_le_8110] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [h_loc_7099]
  refine rational_combination_valuation_bound O h_ne_zero_467 A h_loc_7295 (fun i => l (h_loc_24651 i)) hq fun j => ?_
  have h_loc_8439 : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have h_loc_16434 : z j ∈ coordinate_transform_condition := Finset.mem_filter.mpr ⟨hz j, h_loc_8439⟩
  have hsum : ∑ i, (l (h_loc_24651 i) : K) * A i j = φ (∑ i, ℓ i (derivation_eval_quotient k (ι (z j))) * (l (h_loc_24651 i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, h_mem_56 _ h_loc_16434]
    rw [mul_comm _ ((l (h_loc_24651 i) : ℚ) : L), show ((l (h_loc_24651 i) : ℚ) : L) = ι ((l (h_loc_24651 i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (h_loc_13001 _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, h_loc_16434, Or.inl rfl⟩
  · have := h_mem_10 h_le_8110 (z j) h_loc_16434
    have h_loc_12021 : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [h_loc_12021] using this

end w_arith.dyadic_derivation_condition.ValuationIdeals
