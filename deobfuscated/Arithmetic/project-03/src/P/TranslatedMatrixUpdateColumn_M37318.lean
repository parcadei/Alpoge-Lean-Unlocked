module
public import P.SliceIntersectionDimensionBound_M19729
public import P.FirstSymmEqFst_M03227
public import P.ZeroEqMkZero_M64983
public import P.PolynomialAtlas_M05564
public import P.PolynomialConditionOfPrimeData_M19931
public import P.PrimeRingTheorem_M03637
public import P.MonicRelationPowerBasis_M27878
public import P.PolynomialDegreeConditionReduction_M07421

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

namespace has_prime_rank_condition

section Slot
variable {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} {T : Type} [CommRing T] [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T)

private theorem translated_matrix_update_column (l : DiscreteScaleBounds 𝒮) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : slice_intersection_dimension_bound M l ω =
    ((Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.binary_polynomial_map_1.form (l.2 i) (j.elim 0 fun b => M.approximate_translations_of_small_range.translation_linear_map (M.binary_polynomial_map_1.func (l.1 b)))).updateCol none
      fun i => M.binary_polynomial_map_1.form (l.2 i) ω).det := by
  unfold slice_intersection_dimension_bound
  congr 1
  ext i j
  cases j <;> simp [Matrix.updateCol_apply]

private def filtered_piece_functional (l : DiscreteScaleBounds 𝒮) : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image →ₗ[T] T where
  toFun := slice_intersection_dimension_bound M l
  map_add' ω ω' := by
    rw [translated_matrix_update_column, translated_matrix_update_column, translated_matrix_update_column, ← Matrix.det_updateCol_add]
    congr 2
    ext i
    simp
  map_smul' t ω := by
    rw [translated_matrix_update_column, translated_matrix_update_column, RingHom.id_apply, smul_eq_mul, ← Matrix.det_updateCol_smul]
    congr 2
    ext i
    simp

private theorem slice_bound_add (l : DiscreteScaleBounds 𝒮) (ω ω' : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : slice_intersection_dimension_bound M l (ω + ω') = slice_intersection_dimension_bound M l ω + slice_intersection_dimension_bound M l ω' :=
  (filtered_piece_functional M l).map_add ω ω'

private theorem slice_bound_smul (l : DiscreteScaleBounds 𝒮) (t : T) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : slice_intersection_dimension_bound M l (t • ω) = t * slice_intersection_dimension_bound M l ω :=
  (filtered_piece_functional M l).map_smul t ω

private theorem slice_map_sum (l : DiscreteScaleBounds 𝒮) {κ : Type} (s : Finset κ) (ω : κ → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) :
    slice_intersection_dimension_bound M l (∑ i ∈ s, ω i) = ∑ i ∈ s, slice_intersection_dimension_bound M l (ω i) :=
  map_sum (filtered_piece_functional M l) ω s

private theorem slice_bound_translation (l : DiscreteScaleBounds 𝒮) (z : M.approximate_translations_of_small_range.exists_polynomial_of_independent_ratios 𝒮.order) :
    slice_intersection_dimension_bound M l (M.approximate_translations_of_small_range.translation_linear_map z) = 0 := by
  have h := M.one_condition_of_char_two (fun j => ((finSuccEquiv 𝒮.rank) j).elim z fun b => M.binary_polynomial_map_1.func (l.1 b))
    (fun i => l.2 ((finSuccEquiv 𝒮.rank) i))
  rw [slice_intersection_dimension_bound, ← Matrix.det_submatrix_equiv_self (finSuccEquiv 𝒮.rank).symm.symm]
  convert h using 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
  cases (finSuccEquiv 𝒮.rank) j <;> rfl

end Slot

private theorem det_mul_eq_sum_update {B E : Type} [CommRing B] {g : ℕ} (η : E → Fin g → B) (D : (Fin g → E) → B)
    (dif_105 : ∀ I, (Matrix.of fun i => η (I i)).det = D I) (I : Fin g → E) (e : E) (a : Fin g) :
    D I * η e a = ∑ j, D (Function.update I j e) * η (I j) a := by
  have h := congrFun (Matrix.mulVec_cramer (Matrix.of fun i => η (I i))ᵀ (η e)) a
  rw [Matrix.det_transpose, dif_105] at h
  rw [← smul_eq_mul, ← Pi.smul_apply, ← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose, ← dif_105]
  refine congrArg₂ (· * ·) (congrArg Matrix.det ?_) rfl
  ext i b
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.updateRow_apply, hij, Function.update_of_ne hij]

private theorem eq_of_localization_away_eq {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) : u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

section DifferentialExactness
variable {p g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : ApproximateRootTranslations g n n' ι B S R K}

private theorem filtered_coordinate_relation [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_loc_18529 : scaled_derivation_expansion) (hT : matrix_family_continuity_condition) {f' : σ → B} {W' : B}
    (F' : ScaledCoordinateDerivations ℤ f' W') {δ : B → R} {h_arg_3325 : Fin g → 𝒟.filtered_piece_le_homogeneous_image} {h_loc_19683 : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image}
    (hδ : FrobeniusDerivation p 𝒟.base 1 δ) (hF' : 𝒟.scaled_translation_derivation p F' δ h_arg_3325 h_loc_19683) {ε : R} {j : B → R}
    {h_arg_6752 : Fin g → 𝒟.filtered_piece_le_homogeneous_image} (hj : FrobeniusDerivation p 𝒟.base ε j) (h_arg_12518 : 𝒟.lift_compatibility p ε j h_arg_6752) (a : Fin g) :
    ∃ z : 𝒟.exists_polynomial_of_independent_ratios n, 𝒟.base W' ^ p • h_arg_6752 a =
      ε • h_arg_3325 a + ∑ s, j (f' s) • h_loc_19683 s a + 𝒟.translation_linear_map z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_mem_1416⟩ := h_loc_18529 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.exists_root_reflection_matrix 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.scaled_derivation_value_1 p 𝒟.base δ) (F'.scaled_derivation_value p 𝒟.base))
    (Option.elim · h_arg_3325 h_loc_19683) ε j h_arg_6752 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_arg_12518.exists_root_reflection_matrix
    (by simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, Fintype.sum_option] using
        h_mem_1416 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [ApproximateRootTranslations.RootTranslationMorphism_1.push_eq_self] at hz
  simpa [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

end DifferentialExactness

private theorem linear_system_change_of_generators {A G τ : Type} [CommRing A] [Fintype G] [Fintype τ] (w w' : A) (c : G → A)
    (S₀ S₀' : G → A) (S S' : τ → G → A) (d d' b₀ : τ → A) (b : τ → τ → A)
    (h₀ : ∀ a, w' * S₀ a = w * S₀' a + ∑ s, b₀ s * S' s a)
    (h : ∀ i a, w' * S i a = ∑ s, b i s * S' s a)
    (hd : ∀ s, w * d' s = b₀ s + ∑ i, d i * b i s) :
    w' * (∑ a, c a * S₀ a + ∑ i, (∑ a, c a * S i a) * d i) =
      w * (∑ a, c a * S₀' a + ∑ s, (∑ a, c a * S' s a) * d' s) := by
  have hrw : ∀ (U₀ : G → A) (U : τ → G → A) (e : τ → A),
      ∑ a, c a * U₀ a + ∑ i, (∑ a, c a * U i a) * e i = ∑ a, c a * (U₀ a + ∑ i, e i * U i a) := by
    intro U₀ U e
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, hrw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, mul_left_comm w]
  congr 1
  have e1 : ∀ i, w' * (d i * S i a) = d i * ∑ s, b i s * S' s a := fun i => by rw [mul_left_comm, h]
  have e2 : ∀ s, w * (d' s * S' s a) = (b₀ s + ∑ i, d i * b i s) * S' s a := fun s => by
    rw [← mul_assoc, hd]
  rw [mul_add, h₀, Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [e1, e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [hp : Fact p.Prime] {k E Θ : Type} [Field k] [CharP k p] [Fintype E] [DecidableEq E]
  [Fintype Θ] {𝒮 : SmoothHomogeneousPresentation k}

private theorem coordinate_reduction_formula {T : Type} [CommRing T] [Nontrivial T] [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T)
    {Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim} (η : PrescribedDeterminantFamily M Λ) (l : DiscreteScaleBounds 𝒮) (ϖ : Fin 𝒮.dim → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image)
    (I : Fin 𝒮.dim → E) (e : E) :
    M.coord (𝒮.red (Λ.D I)) ^ p * filtered_coordinate_map_1 M p l (η.η e) ϖ =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * filtered_coordinate_map_1 M p l (η.η (I j)) ϖ := by
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  have hc : ∀ a, M.coord (𝒮.red (Λ.D I)) ^ p * M.approximate_translations_of_small_range.base (η.η e a) ^ p =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * M.approximate_translations_of_small_range.base (η.η (I j) a) ^ p := by
    intro a
    have h := congrArg (frobenius T p ∘ M.approximate_translations_of_small_range.base)
      (det_mul_eq_sum_update η.η (fun I => algebraMap _ _ (Λ.D I)) η.det_eq I e a)
    simp only [Function.comp_apply, map_mul, map_sum] at h
    simpa only [frobenius_def, M.base_eq_coord_red] using h
  simp only [filtered_coordinate_map_1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hc a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {𝒜 : PolynomialReconstructionConditions 𝒮} {Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim} {η : ReconstructionMatrixData 𝒜 Λ}
  {P₀ : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}

private theorem polynomial_condition_of_prime_matrix (hD : frame_reduction_condition η p P₀ P) : polynomial_scaling_condition Λ p P₀ P := by
  obtain ⟨δ₀, h_arg_4253, ϖ, -, -, h_loc_23857⟩ := hD.1
  have e₀ := fun l f e => (h_loc_23857 l f e).1
  have e₁ := fun l f e => (h_loc_23857 l f e).2
  intro l f e I
  refine ⟨𝒜.generator_indices_eq ?_, fun i => 𝒜.generator_indices_eq ?_⟩
  · simp only [map_mul, map_pow, map_sum, e₀]
    exact coordinate_reduction_formula 𝒜.gen η.gen l (h_arg_4253 f) I e
  · simp only [map_mul, map_pow, map_sum, e₁]
    exact coordinate_reduction_formula 𝒜.gen η.gen l (ϖ f i) I e

private theorem localization_map_of_coordinates (hD : frame_reduction_condition η p P₀ P) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (hδ : FrobeniusDerivation p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c) (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w))
    (l : DiscreteScaleBounds 𝒮) (f f' : 𝒮.Frame) (e : E) :
    algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f')) ^ p *
        (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i))) =
      algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f)) ^ p *
        (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).approximate_translations_of_small_range.injective p
  have := (𝒜.loc a).polynomial_instance
  obtain ⟨δ', prime_measure_eq_3, ring_hom_ext_of_surjective_mod⟩ := polynomial_interpolation_condition_holds (polynomial_estimate_holds polynomial_atlas_1) p 𝒮.Base
    (𝒜.loc a).polynomial_ring_eq (Localization.Away c) (y.comp (𝒜.loc a).approximate_translations_of_small_range.base) 1
    (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).base_eq_coord_red, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, h_arg_4253, ϖ, hδ₀, hF, h_loc_23857⟩ := hD.2 a
  have h_loc_18529 := polynomial_condition_of_prime_data prime_ring_theorem
  have hT := prime_modular_submodule_criterion (polynomial_degree_condition_reduction prime_ring_theorem)
  obtain ⟨hb, shear_error_le_max, -, -, -⟩ := h_loc_18529 p _ _ _ _ _ ((𝒜.loc a).univariate_coordinate_grading f) (𝒜.loc a).approximate_translations_of_small_range.base δ₀ hδ₀
  obtain ⟨-, -, -, -, h_mem_1416⟩ := h_loc_18529 p _ _ _ _ _ ((𝒜.loc a).univariate_coordinate_grading f) (𝒜.loc a).approximate_translations_of_small_range.base δ₀ hδ₀
  have h₀ : ∀ b, y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (slice_intersection_dimension_bound (𝒜.loc a) l (h_arg_4253 f b)) = y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      y (slice_intersection_dimension_bound (𝒜.loc a) l (h_arg_4253 f' b)) + ∑ s, y (((𝒜.loc a).univariate_coordinate_grading f).scaled_derivation_value_1 p (𝒜.loc a).approximate_translations_of_small_range.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) * y (slice_intersection_dimension_bound (𝒜.loc a) l (ϖ f' s b)) := fun b => by
    obtain ⟨z, hz⟩ := filtered_coordinate_relation h_loc_18529 hT ((𝒜.loc a).univariate_coordinate_grading f') hδ₀ (hF f') hb (hF f).1 b
    have := congrArg (fun ω => y (slice_intersection_dimension_bound (𝒜.loc a) l ω)) hz
    simpa only [slice_bound_add, slice_bound_smul, slice_map_sum, slice_bound_translation, add_zero, map_mul, map_pow, map_add,
      map_sum] using this
  have h₁ : ∀ i b, y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (slice_intersection_dimension_bound (𝒜.loc a) l (ϖ f i b)) = ∑ s, y (((𝒜.loc a).univariate_coordinate_grading f).scaled_derivation_value p (𝒜.loc a).approximate_translations_of_small_range.base i
        (algebraMap _ _ (𝒮.frame f' s))) * y (slice_intersection_dimension_bound (𝒜.loc a) l (ϖ f' s b)) := fun i b => by
    obtain ⟨z, hz⟩ := filtered_coordinate_relation h_loc_18529 hT ((𝒜.loc a).univariate_coordinate_grading f') hδ₀ (hF f') (shear_error_le_max i)
      ((hF f).2 i) b
    have := congrArg (fun ω => y (slice_intersection_dimension_bound (𝒜.loc a) l ω)) hz
    simpa only [slice_bound_add, slice_bound_smul, slice_map_sum, slice_bound_translation, add_zero, zero_mul, zero_add, map_mul,
      map_pow, map_add, map_sum, map_zero] using this
  have hd : ∀ s, y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      δ' (algebraMap _ _ (𝒮.frame f' s)) = y (((𝒜.loc a).univariate_coordinate_grading f).scaled_derivation_value_1 p (𝒜.loc a).approximate_translations_of_small_range.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) + ∑ i, δ' (algebraMap _ _ (𝒮.frame f i)) *
        y (((𝒜.loc a).univariate_coordinate_grading f).scaled_derivation_value p (𝒜.loc a).approximate_translations_of_small_range.base i (algebraMap _ _ (𝒮.frame f' s))) :=
    fun s => by simpa only [one_mul] using h_mem_1416 _ y 1 δ' prime_measure_eq_3 (algebraMap _ _ (𝒮.frame f' s))
  have e₀ := fun l f e => (h_loc_23857 l f e).1
  have e₁ := fun l f e => (h_loc_23857 l f e).2
  simp only [map_mul, map_pow, map_add, map_sum, ← hy, e₀, e₁, ← (𝒜.loc a).base_eq_coord_red, ← ring_hom_ext_of_surjective_mod, filtered_coordinate_map_1]
  exact linear_system_change_of_generators _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd

end has_prime_rank_condition

open has_prime_rank_condition in
public theorem prime_rank_condition_1 : has_prime_rank_condition := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD
  refine ⟨polynomial_condition_of_prime_matrix hD, fun A _ x δ hx hδ l f f' e => ?_⟩
  obtain ⟨s, hs, hc⟩ := hx
  refine eq_of_localization_away_eq hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact localization_map_of_coordinates hD x δ hδ c a y hy l f f' e

end w_arith.AbelianHeights_1.GradedOperatorExpansion
