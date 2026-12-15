module
public import P.TranslationScaleBound_M04227
public import P.EventuallySiegelFamilyEstimate_M90723

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

namespace has_full_rank_mod_prime

variable {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : ProjectiveImageCriterion 𝒮 T) (y : T →+* A)

def row_100 (l : DiscreteScaleBounds 𝒮) (w : 𝒮.CommonFormallyEtaleHypersurfaceChart → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.binary_polynomial_map_1.specialization_at_marked_point y (M.approximate_translations_of_small_range.translation_linear_map (M.binary_polynomial_map_1.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def discrete_scale_functional (l : DiscreteScaleBounds 𝒮) : (𝒮.CommonFormallyEtaleHypersurfaceChart → A) →ₗ[A] A where
  toFun := row_100 M y l
  map_add' w w' := by
    simp only [row_100]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [row_100, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem coefficient_det_eq (l : DiscreteScaleBounds 𝒮) (w : 𝒮.CommonFormallyEtaleHypersurfaceChart → A) : discrete_scale_functional M y l w = row_100 M y l w := rfl

theorem specialize_coefficient_det (l : DiscreteScaleBounds 𝒮) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : y (slice_intersection_dimension_bound M l ω) = row_100 M y l (M.binary_polynomial_map_1.specialization_at_marked_point y ω) := by
  rw [translation_scale_bound, RingHom.map_det, row_100]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, ApproximateRootTranslations.TranslationTestFamily.specialization_at_marked_point]

theorem specialize_linear_system (l : DiscreteScaleBounds 𝒮) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) :
    y (slice_intersection_dimension_bound M l ω) = discrete_scale_functional M y l (M.binary_polynomial_map_1.specialization_at_marked_point y ω) := by
  rw [coefficient_det_eq, specialize_coefficient_det]

end has_full_rank_mod_prime

open has_full_rank_mod_prime in
public theorem full_rank_mod_prime : has_full_rank_mod_prime := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ eva_108
  obtain ⟨δ, h_arg_4253, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).approximate_translations_of_small_range.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at eva_108
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp eva_108
  obtain ⟨Ψ, h_loc_22401, h_loc_17562⟩ := w_arith.AbelianHeights_1.valuation_level_condition.prime_ring_property_2 p _ _ _ _ _ _ _ _ (𝒜.loc a).approximate_translations_of_small_range
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.CommonFormallyEtaleHypersurfaceChart → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have com_102 : ∀ b ϑ, Φ b ((𝒜.loc a).binary_polynomial_map_1.specialization_at_marked_point y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, ApproximateRootTranslations.TranslationTestFamily.specialization_at_marked_point, Algebra.smul_def, he]
  obtain ⟨w, h_arg_5646⟩ : ∃ w : Fin 𝒮.dim → 𝒮.CommonFormallyEtaleHypersurfaceChart → A, ∀ a', w a' = (𝒜.loc a).binary_polynomial_map_1.specialization_at_marked_point y (h_arg_4253 f a') +
      ∑ i, ξ i • (𝒜.loc a).binary_polynomial_map_1.specialization_at_marked_point y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).base_eq_coord_red, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [h_arg_5646, map_sum, com_102, h_loc_17562 _ _ _ (hϖ f).1, h_loc_17562 _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).approximate_translations_of_small_range.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have weierstrass_root_parameters : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      discrete_scale_functional (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, filtered_coordinate_map_1, map_sum, map_mul, map_pow, specialize_linear_system, hc, h_arg_5646, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam homogeneous_pred
  obtain ⟨matrix_pair_compatible_1, h_loc_3366⟩ : ∃ matrix_pair_compatible_1 : 𝒮.CommonFormallyEtaleHypersurfaceChart → A, matrix_pair_compatible_1 = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have house_zero_2 : ∀ l, row_100 (𝒜.loc a) y l matrix_pair_compatible_1 = 0 := by
    intro l
    have h := congrFun homogeneous_pred l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weierstrass_root_parameters, Pi.zero_apply] at h
    rw [← coefficient_det_eq, h_loc_3366, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have hlo_136 : matrix_pair_compatible_1 ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).binary_polynomial_map_1.specialization_at_marked_point y ((𝒜.loc a).approximate_translations_of_small_range.translation_linear_map ((𝒜.loc a).binary_polynomial_map_1.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim matrix_pair_compatible_1 fun b =>
        (𝒜.loc a).binary_polynomial_map_1.specialization_at_marked_point y ((𝒜.loc a).approximate_translations_of_small_range.translation_linear_map ((𝒜.loc a).binary_polynomial_map_1.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := w_arith.AbelianHeights_1.valuation_level_condition.matrix_linear_independence_criterion A _ _ _ hli
    apply hγ
    have h := house_zero_2 (β, γ)
    rw [row_100] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have exists_det_difference_representation : ∀ b, Φ b matrix_pair_compatible_1 = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [com_102, h_loc_22401, map_zero]))) hlo_136
  have h_loc_24055 : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := exists_det_difference_representation b
    simp only [h_loc_3366, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).approximate_translations_of_small_range.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have dif_105 : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).approximate_translations_of_small_range.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).base_eq_coord_red, hy, frobenius_def]
    exact pow_ne_zero p hD
  have wed_100 : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using h_loc_24055 b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero dif_105 wed_100) j
