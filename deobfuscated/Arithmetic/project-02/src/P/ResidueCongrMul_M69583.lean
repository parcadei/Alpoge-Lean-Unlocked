module
public import P.DifferentialExpression_M29544
public import P.ExistsChartForParameterFiber_M04861
public import P.ExistsNonzeroDetOfTrivialKernel_M32629
public import P.MvPolynomialMulBoundedAdd_M59459
public import P.ExistsUniversalChartOverlap_M39694
public import P.IterateLeMajorant_M66690
public import P.OneAddLogAbsDiscrNonneg_M92854
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1
open scoped Pointwise

namespace is_intermediate_number_field

theorem homogeneous_point_base_change (S : SmoothHomogeneousPresentation) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous_1 σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.FieldValuedPoint K₀} {h_loc_13854 : Fin (S.r + 1) → K₀} (h₀ : P₀.BaseChangeCompatibility h_loc_13854) (h_ne_zero_819 : ∀ i, aeval h_loc_13854 (σ i) = 0)
    {p : S.G.FieldValuedPoint S.E} (hp : P₀.Specialises_1 S.E p) : p.power_series_evaluation_condition σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have is_unit_of_matrix_base_change : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : Homogeneous_1 fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact h_ne_zero_819 j) i
  have h2 := hp _ e is_unit_of_matrix_base_change h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom_of_mem {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, h]

theorem place_aeval {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [val_eq_hom_of_mem zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', val_eq_hom_of_mem zp (hu j)]

theorem has_value_at_add {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := place_aeval zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem residue_congr_mul {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := place_aeval zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem val_sub_1 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := place_aeval zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem place_val_zero : zp.val 0 = 0 := by
  have := (place_aeval zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem val_100 : zp.val 1 = 1 := by
  have := (place_aeval zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem map_inv_of_mem {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, place_val_zero]
  · have h := (residue_congr_mul zp ha hi).2
    rw [mul_inv_cancel₀ h0, val_100] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem place_val_linear_combination {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [place_val_zero] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := has_value_at_add zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem det_mem_and_map_1 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [val_eq_hom_of_mem zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, val_eq_hom_of_mem zp (hM i j)]
  rfl

end Val

theorem bounded_var_sub_one {σ : Type} (i : σ) : Bounded_1 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have eva_108 : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair eva_108]
  simp [coeff_sub, coeff_X', coeff_one, eva_108, Ne.symm eva_108]

theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem bounded_of_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : Alg_102 g y 0 :=
  ⟨X none, X_ne_zero _, bounded_of_lift (degree_coeff_bound_variable none) hg, by simp⟩

theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : Alg_102 g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, bounded_of_lift (bounded_var_sub_one none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem derivation_coordinate_quotient {K F : Type} [Field K] [Field F] (zp : w_arith.V.FieldValuedPoint K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    differential_expression Λ b ξ cf D ∈ zp.A ∧
      zp.val (differential_expression Λ b ξ cf D) = differential_expression Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← map_inv_of_mem zp (hξ b) hb]
    exact residue_congr_mul zp (hξ l) hb
  have h_loc_5629 : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, h_loc_17076⟩ := hD _ (hq l).1
    split_ifs with h_loc_9020
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h_loc_1265 : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (residue_congr_mul zp (hξ b) (hl l h_loc_9020)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(residue_congr_mul zp hDA h_loc_1265).1, ?_⟩
      rw [(residue_congr_mul zp hDA h_loc_1265).2, map_inv_of_mem zp (hq l).1 h_loc_1265, h_loc_17076, (hq l).2]
    · exact ⟨hDA, by rw [h_loc_17076, (hq l).2]⟩
  unfold differential_expression
  have hs := place_val_linear_combination zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (residue_congr_mul zp (hc l) (h_loc_5629 l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(residue_congr_mul zp (hc l) (h_loc_5629 l).1).2, (h_loc_5629 l).2]

end is_intermediate_number_field

open is_intermediate_number_field in
theorem is_intermediate_number_field_holds : is_intermediate_number_field := by
  intro hSI G G' G'' blo_104 hJ' hT h_loc_8440 h_loc_1282 S g p ι' _ σ c hσ h_loc_18205 hcard h_loc_10965 hdc z P hPz h_loc_9292
  classical
  obtain ⟨o, h_loc_3064, h_ne_208⟩ := hPz.interior_of_base_change
  have h_loc_14389 : z o ≠ 0 := fun h => h_ne_208 (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun h_arg_12777 => c h_arg_12777.1 h_arg_12777.2.1 h_arg_12777.2.2
  have h_loc_4188 : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact h_loc_10965 i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let block_matrix_complexity_bound : polynomial_family_algebra_1 π → S.E := fun j => algebraMap S.k S.E (indexed_polynomial_coeff π j)
  let h_loc_6950 : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have ten_101 : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, h_loc_13854, D, D₀, zp, hgm, h_measurable_43, hgen, hind, hsize, hD, hspec, h_loc_3318,
      hadj, denominator_mul_height_le_prod, h_arg_14210, bounded_integral_weighted_coeff, h_loc_15105, h_loc_5154, h_analytic_18⟩ :=
    h_loc_8440 (Fintype.card (polynomial_family_algebra_1 π) + g + (g + 2) ^ (g + 2)) (polynomial_family_algebra_1 π) (Fin (S.r + 1)) S.E block_matrix_complexity_bound h_loc_6950
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_21843 : Num_100 G := blo_104.1
  obtain ⟨hlt, -, -, hmono, h_arg_3746, hlo_156, -⟩ := polynomial_presentation_property G h_loc_21843
  have h_le_2072 : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have h_le_6360 : ∀ i, W i ∈ zp.A := fun i => (h_analytic_18 _ (alg_of_size_mono (hsize i) h_le_2072)).1
  have h_loc_3366 : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (block_matrix_complexity_bound j)) h_loc_13854 i := by
    rintro (j | l)
    exacts [bounded_integral_weighted_coeff j, h_loc_15105 l]
  have house_zero_2 : ∀ h, Bounded_1 (G^[30] m) h → aeval (Sum.elim block_matrix_complexity_bound h_loc_6950) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun eva_108 => h_loc_3318 h hb eva_108 h0
  have hxE : P.BaseChangeCompatibility h_loc_6950 := by
    have h := hPz.smul (inv_ne_zero h_ne_208)
    convert h using 1
    funext l
    simp [h_loc_6950, x, div_eq_inv_mul]
  have h_loc_1672 : h_loc_6950 o = 1 := by simp [h_loc_6950, x, h_loc_14389]
  have h_le_4059 : ∀ i, aeval h_loc_6950 (σ i) = 0 := (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hxE).1 h_loc_9292
  have h_le_2852 : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have h_loc_21209 : S.r ≤ g := by omega
  have hbu : ∀ i, Bounded_1 m (exists_universal_chart_overlap π i) := fun i =>
    bounded_of_lift (bounded_universal_chart_overlap π h_loc_4188 i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have h_loc_23709 : W (.inr o) = 1 := by
    have h := house_zero_2 (X (.inr o) - 1) (bounded_of_lift (bounded_var_sub_one _) (h_le_2852 (by omega))) (by simp [h_loc_1672])
    simpa [sub_eq_zero] using h
  have h_loc_12284 : ∀ i, aeval W (exists_universal_chart_overlap π (.inl i)) = 0 := fun i => by
    refine house_zero_2 _ (bounded_of_lift (hbu _) (h_le_2852 le_rfl)) ?_
    · rw [show Sum.elim block_matrix_complexity_bound h_loc_6950 = Sum.elim (fun j => algebraMap S.k S.E (indexed_polynomial_coeff π j)) h_loc_6950 from rfl,
        aeval_chart_overlap]
      exact h_le_4059 i
  have h_loc_8644 : ∀ i, zp.val (aeval W (exists_universal_chart_overlap π i)) = aeval h_loc_13854 (π i) := fun i => by
    rw [(place_aeval zp _ h_le_6360).2, ← aeval_chart_overlap π i K₀ h_loc_13854]
    congr 2
    funext j
    rcases j with j | l
    · rw [h_loc_3366]; rfl
    · rw [h_loc_3366]; rfl
  have h_loc_19135 : h_loc_13854 o = 1 := by rw [← h_loc_15105 o, h_loc_23709, val_100]
  have h_ne_zero_819 : ∀ i, aeval h_loc_13854 (σ i) = 0 := fun i => by
    have h := h_loc_8644 (.inl i)
    rw [h_loc_12284 i, place_val_zero] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := h_loc_18205
  have h_loc_1940 := hμ K₀ o h_loc_13854 h_loc_3064 h_loc_19135 h_ne_zero_819
  obtain ⟨P₀, hP₀⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_1940.1.2.2 ⟨o, h_loc_3064, by rw [h_loc_19135]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      derivation_coordinate_condition_1 (fun D : Derivation S.E K₀ K₀ => S.point_derivation_coordinate D (P₀ : S.G.FieldValuedPoint K₀)) D'
  · left
    obtain ⟨D', h_ne_zero_9, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, h_loc_13854, h_loc_1940.1, hP₀, hadj⟩ D' h_ne_zero_9 hD'
    refine ⟨S.point_subgroup P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.binary_witt_polynomials P₀ := (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing hP₀ hxE h_loc_19135 h_loc_1672).2 h_arg_14210
    have h : b +ᵥ P ∈ S.binary_witt_polynomials P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact homogeneous_point_base_change S hσ hP₀ h_ne_zero_819 h
  · right
    push_neg at hst
    have h_loc_16134 : ∀ t t' : T, D₀ t (h_loc_13854 t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (h_loc_5154 t (W (.inr t')) (h_le_6360 _)).2
      rw [h_loc_15105, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact val_100 zp
      · exact place_val_zero zp
    have dif_105 : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (h_loc_13854 t) = 0) → D' = 0 := by
      intro D' h0
      have halg := denominator_mul_height_le_prod.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval h_loc_13854 (c i o l)
    have complex_function_pairing : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.value_1 a o h_loc_13854 D' = ∑ i, μ a i • ∑ l, V i l * D' (h_loc_13854 l) :=
      fun D' a => (h_loc_1940.2 D').1 a
    have h_loc_21805 : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.point_derivation_coordinate D' (P₀ : S.G.FieldValuedPoint K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (h_loc_13854 l) :=
      fun D' a => (S.G.sum_assignment_terms S.homogeneous a (D'.restrictScalars S.k) hP₀ h_loc_1940.1).trans (complex_function_pairing D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (h_loc_13854 l) = 0) → D' = 0 := by
      intro D' h0
      refine dif_105 D' fun t => ?_
      exact S.spanning K₀ o h_loc_13854 h_loc_1940.1 (D'.restrictScalars S.k) (fun a => (complex_function_pairing D' a).trans (by simp [h0])) t
    have h_loc_21743 : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (h_loc_13854 l)) = ∑ l, V i l * s (h_loc_13854 l)) → D' = 0 := by
      intro D' h
      by_contra eva_108
      refine hst D' eva_108 fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.point_derivation_coordinate u (P₀ : S.G.FieldValuedPoint K₀) a) = S.point_derivation_coordinate s (P₀ : S.G.FieldValuedPoint K₀) a
      rw [h_loc_21805, h_loc_21805, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, h_loc_16021, h_exists_166⟩ := derivation_expansion_in_dual_basis (fun t : T => h_loc_13854 t) D₀ h_loc_16134 dif_105 V h_loc_13854 hinj h_loc_21743
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (polynomial_family_algebra_1 π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => exists_universal_chart_overlap π (.inr (i, b, l))
    obtain ⟨⟨h_mem_1466, h_loc_22492, -, -, -, -, -, h_loc_4808, -⟩, -⟩ := hT
    let B : FinitelyIndexedField :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have h_loc_25005 : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (polynomial_family_algebra_1 π ⊕ Fin (S.r + 1)) ⊕ (T × (polynomial_family_algebra_1 π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have h_loc_10179 : ∀ i, Quo_100 1 w (W i) := fun i => by
      simpa [w] using valuation_bound_of_nonzero_eval (w := w) (degree_coeff_bound_variable (Sum.inl i))
    have h_loc_24982 : ∀ (t : T) i, Quo_100 1 w (D t (W i)) := fun t i => by
      simpa [w] using valuation_bound_of_nonzero_eval (w := w) (degree_coeff_bound_variable (Sum.inr (t, i)))
    have h_loc_7484 : ∀ j, Alg_102 (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact alg_of_size_mono (hsize i) (hlt m).le
      · refine h_loc_4808 B m (D t) (W i) ⟨h_loc_25005, h_loc_25005, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact zero_alg_of_size _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [alg_103 _ hm1, zero_alg_of_size _ hm1]
    have hlo_167 : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have h_loc_17504 : ∀ e N, N ≤ G^[8] m → Quo_100 N w e → Alg_102 (G (G^[9] m)) B.y e := fun e N hN hq =>
      (h_loc_22492 B (G^[9] m) _).1 w e (fun j => alg_of_size_mono (h_loc_7484 j) (hlift (i := 1) (by omega) le_rfl))
        (quot_of_size_mono hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, Alg_102 (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      h_analytic_18 e (alg_of_size_mono he (hlo_167 (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have exi_122 : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (h_arg_3746 0 m m m a0 a0).2.2.2.1
      have h_le_2793 : m + m ≤ G^[1] m := (h_arg_3746 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (h_arg_3746 1 m _ _ h_le_2793 (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (h_arg_3746 2 m _ 1 a2 (hlift (by norm_num) exi_122)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have le_one_sub_inv_mul : C₁ ≤ G^[4] m := (h_arg_3746 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have iterate_two_pow_le_ack : C₁ + 10 ≤ G^[5] m :=
        (h_arg_3746 4 m _ _ le_one_sub_inv_mul (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (hlo_156 m)))).1
      have iterate_ack_le_higher_ack : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans h_le_2793)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (h_arg_3746 5 m _ _ iterate_ack_le_higher_ack iterate_two_pow_le_ack).2.1
      have iterate_ack_six_le_ack_eight : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (h_arg_3746 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (h_arg_3746 7 m _ 1 iterate_ack_six_le_ack_eight (hlift (by norm_num) exi_122)).1
    have h_loc_5967 : ∀ (P : MvPolynomial (polynomial_family_algebra_1 π ⊕ Fin (S.r + 1)) ℤ), Bounded_1 m P →
        ∀ u : polynomial_family_algebra_1 π ⊕ Fin (S.r + 1) → K, (∀ j, Quo_100 2 w (u j)) → Quo_100 C₁ w (aeval u P) :=
      fun P hP u hu => quot_of_size_aeval hP u hu
    have h_loc_18547 : ∀ i (t : T), Quo_100 ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := quotient_size_weighted_sum (N := C₁ + 9) Finset.univ
        (fun l => aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          quot_of_size_mono (quot_size_mul (h_loc_5967 _ (hbu _) W fun j => quot_of_size_mono (h_loc_10179 j) (by norm_num))
            (h_loc_24982 t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (h_loc_13854 l) := fun i t => by
      have hm : ∀ l, aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (h_loc_13854 l) := fun l => by
        have h1 := (place_aeval zp (exists_universal_chart_overlap π (.inr (i, o, l))) h_le_6360).1
        have h2 := h_loc_5154 t _ (h_le_6360 (.inr l))
        refine ⟨(residue_congr_mul zp h1 h2.1).1, ?_⟩
        rw [(residue_congr_mul zp h1 h2.1).2, h2.2, h_loc_15105, h_loc_8644]
        rfl
      have hs := place_val_linear_combination zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let complex_function_space : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (exists_universal_chart_overlap π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (h_loc_13854 l)).det
    have hfA : ∀ s, complex_function_space s ∈ zp.A ∧ zp.val (complex_function_space s) = f₀ s := fun s => by
      have h := det_mem_and_map_1 zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have eq_zero_of_rat_mul_integral : complex_function_space none ≠ 0 := fun h0 => h_loc_16021 ((hfA none).2.symm.trans (by rw [h0, place_val_zero]))
    have h_loc_24839 : (complex_function_space none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, Alg_102 (G (G^[9] m)) B.y
          (∑ l, aeval W (exists_universal_chart_overlap π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        h_loc_17504 _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (h_loc_18547 _ _)
      have dif_105 := (h_loc_22492 B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (exists_universal_chart_overlap π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (h_mem_1466 B _ _ _ dif_105 dif_105).2.2.2.1
      exact (h_analytic_18 _ (alg_of_size_mono hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have h_loc_2086 : (Matrix.of fun s t : T => D t (complex_function_space (some s) / complex_function_space none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (complex_function_space (some s) / complex_function_space none) ∈ zp.A ∧
          zp.val (D t (complex_function_space (some s) / complex_function_space none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : complex_function_space (some s) / complex_function_space none ∈ zp.A ∧ zp.val (complex_function_space (some s) / complex_function_space none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← map_inv_of_mem zp (hfA none).1 h_loc_24839]
          exact residue_congr_mul zp (hfA _).1 h_loc_24839
        have h2 := h_loc_5154 t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (det_mem_and_map_1 zp (Matrix.of fun s t : T => D t (complex_function_space (some s) / complex_function_space none)) fun s t => (hq s t).1).2
      rw [h0, place_val_zero] at h2
      refine h_exists_166 (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have h_ne_zero_1281 : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l)) =
          differential_expression (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (exists_universal_chart_overlap π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have analytic_polynomial_condition_of_special_linear : h_loc_13854 b ≠ 0 := by
        rw [← h_loc_15105 b]
        exact (h_analytic_18 _ (alg_of_size_mono (hsize _) h_le_2072)).2 hb
      have hunit := S.ω.unit K₀ h_loc_13854 h_loc_1940.1.2.2 ⟨o, h_loc_3064, by rw [h_loc_19135]; exact one_ne_zero⟩ b analytic_polynomial_condition_of_special_linear
      have hlo_200 : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← h_loc_15105 l, h0, place_val_zero])
      have h_loc_8250 : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (h_analytic_18 _ (alg_of_size_mono (h_mem_1466 B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨hlo_200, fun i t => ?_⟩
      by_contra eva_108
      have h_loc_24499 : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (exists_universal_chart_overlap π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (exists_universal_chart_overlap π (.inr (i, b, l)))) = aeval (fun j => h_loc_13854 j / h_loc_13854 b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (indexed_polynomial_coeff π j)) (fun j => h_loc_13854 j / h_loc_13854 b) j := by
          rintro (j | j)
          · exact ⟨h_le_6360 _, by rw [Sum.elim_inl, bounded_integral_weighted_coeff]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← h_loc_15105, ← h_loc_15105, ← map_inv_of_mem zp (h_le_6360 _) (h_loc_8250 b)]
            exact residue_congr_mul zp (h_le_6360 _) (h_loc_8250 b)
        have h := place_aeval zp (exists_universal_chart_overlap π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (indexed_polynomial_coeff π j)) (fun j => h_loc_13854 j / h_loc_13854 b) from funext fun j => (hu j).2]
        exact aeval_chart_overlap π _ K₀ _
      have h_le_1793 := derivation_coordinate_quotient zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => h_le_6360 _)
        (h_loc_8250 b) (fun l _ => h_loc_8250 l) (fun l => (h_loc_24499 l).1) (fun a ha => h_loc_5154 t a ha)
      have h_loc_10252 := hentry i t
      have h_le_1258 : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (exists_universal_chart_overlap π (.inr (i, b, l)))) = aeval (fun j => h_loc_13854 j / h_loc_13854 b) (c i b l) := fun l => (h_loc_24499 l).2
      have com_102 : zp.val ((∑ l, aeval W (exists_universal_chart_overlap π (.inr (i, o, l))) * D t (W (.inr l))) -
          differential_expression (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (exists_universal_chart_overlap π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(val_sub_1 zp h_loc_10252.1 h_le_1793.1).2, h_loc_10252.2, h_le_1793.2]
        simp only [h_loc_15105, h_le_1258]
        rw [sub_eq_zero]
        exact (h_loc_1940.2 (D₀ t)).2 i b analytic_polynomial_condition_of_special_linear
      have h_loc_3709 : ∀ l, Quo_100 2 w (W (.inr l) / W (.inr b)) := fun l => quot_of_size_div_of_common_denom (h_loc_10179 _) (h_loc_10179 _) hb
      have h_le_7266 : ∀ l, Quo_100 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact quot_of_size_div_of_common_denom (quot_size_sub (quot_size_mul (h_loc_10179 _) (h_loc_24982 t _)) (quot_size_mul (h_loc_10179 _) (h_loc_24982 t _)))
          (by simpa [pow_two] using quot_size_mul (h_loc_10179 (.inr b)) (h_loc_10179 (.inr b))) (pow_ne_zero 2 hb)
      have h2 : Quo_100 ((S.r + 1) * (C₁ + 10)) w (differential_expression (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (exists_universal_chart_overlap π (.inr (i, b, l)))) (D t)) := by
        have h_loc_5629 : ∀ l, Quo_100 (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (exists_universal_chart_overlap π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine quot_size_mul (h_loc_5967 _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact quot_of_size_mono (h_loc_10179 _) (by norm_num)
            · exact h_loc_3709 j
          · split_ifs with hl
            · exact quot_of_size_div_of_common_denom (h_le_7266 l) (h_loc_3709 l) (div_ne_zero (hlo_200 l hl) hb)
            · exact quot_of_size_mono (h_le_7266 l) (by norm_num)
        have h := quotient_size_weighted_sum Finset.univ _ fun l _ => h_loc_5629 l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact quot_of_size_mono h (le_of_eq (by ring))
      have hq := quot_of_size_mono (quot_size_sub (h_loc_18547 i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (h_loc_17504 _ _ hN hq)).2 (sub_ne_zero.2 eva_108) com_102
    have key := h_loc_1282 m S.r p (polynomial_family_algebra_1 π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, h_loc_13043, h_loc_4783, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) h_loc_23709 h_ne_zero_1281 eq_zero_of_rat_mul_integral h_loc_2086
    have hcomp : ∀ f : MvPolynomial (polynomial_family_algebra_1 π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim block_matrix_complexity_bound h_loc_6950) f = algebraMap S.k S.E (aeval (Sum.elim (indexed_polynomial_coeff π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (indexed_polynomial_coeff π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have h_loc_15164 : Specialises_1 W (Sum.elim (indexed_polynomial_coeff π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have h_le_4225 : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have h_ne_zero_782 : aeval (Sum.elim (indexed_polynomial_coeff π) x) h ≠ 0 := by
      intro h0
      exact h_loc_3318 h ⟨h_loc_13043.1.trans h_le_4225, h_loc_13043.2.trans (Nat.pow_le_pow_right two_pos h_le_4225)⟩ h_loc_4783
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, h_loc_13353, hV⟩ := exists_finite_prime_norm_bound S.ω z h_loc_3064 h_loc_14389
    have hb := hbound S.k (indexed_polynomial_coeff π) x h_loc_15164 h_ne_zero_782 V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero h_loc_14389)).symm
    have hsum : ∑ j, logHeight₁ (indexed_polynomial_coeff π j) =
        ∑ i, coeffHeight_1 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight_1 (c a b l) := by
      rw [sum_log_height_eq_sum_coeff_height, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨continuous_matrix_eq, differential_eq⟩ := growth_pair_le_of_iterate (d := finrank ℚ S.k) blo_104 hJ' (add_self_pow_le_pow hcard (by
      have := card_coefficient_indices_le π h_loc_4188
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) h_measurable_43
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ coeffHeight_1 q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, coeffHeight_1 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight_1 (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := coordinate_height_nonneg S.ω z
    have hd := one_add_log_abs_discr_nonneg S.k
    rw [hz, add_assoc (S.ω.filtered_finite_place_log_norm_sum z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.filtered_finite_place_log_norm_sum z + (∑ i, coeffHeight_1 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight_1 (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add h_loc_13353 le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast continuous_matrix_eq) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast differential_eq) hd

end Corollaries_1.LogCotangent_1
