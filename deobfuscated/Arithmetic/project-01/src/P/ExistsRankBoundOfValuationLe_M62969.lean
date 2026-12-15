import P.RadicalModuleHypotheses_M20782

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1
namespace number_field_dedekind_domain_condition_1

theorem exists_rank_bound_of_valuation_le {K L M M' J : Type} [Field K] [Field L] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module L M']
    [Fintype J] (φ : K →+* L) (f : M →+ M') (hf : ∀ (a : K) x, f (a • x) = φ a • f x) (G : J → M) :
    Module.finrank L (Submodule.span L (Set.range fun j => f (G j))) ≤
      Module.finrank K (Submodule.span K (Set.range G)) := by
  haveI : FiniteDimensional K (Submodule.span K (Set.range G)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range G)
  let b := Module.finBasis K (Submodule.span K (Set.range G))
  haveI : FiniteDimensional L (Submodule.span L (Set.range fun i => f (b i : M))) :=
    FiniteDimensional.span_of_finite L (Set.finite_range _)
  have h1 : Submodule.span L (Set.range fun j => f (G j)) ≤ Submodule.span L (Set.range fun i => f (b i : M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have e := congrArg (fun v : Submodule.span K (Set.range G) => f (v : M))
      (b.sum_repr ⟨G j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, hf] at e
    show f (G j) ∈ Submodule.span L (Set.range fun i => f (b i : M))
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := finrank_range_le_card (R := L) (fun i => f (b i : M))
  rw [Fintype.card_fin] at h2
  exact (Submodule.finrank_mono h1).trans h2

theorem ratio_generators_map (k : RadicalModuleHypotheses) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : matrix_coordinate_polynomial s N A) :
    exists_ratio_generators d (map φ F) = eval_eq_zero_of_aeval_eq_zero_of_indep φ (exists_ratio_generators d F) := by
  obtain ⟨e, -, he⟩ := (k.exists_ratio_generators s N d).1
  funext β
  ext α
  rw [he, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, he]

theorem ratio_generators_constant_mul (k : RadicalModuleHypotheses) {s N d : ℕ} {A : Type} [CommRing A] (u : A) (F : matrix_coordinate_polynomial s N A) (β : PairedCoordinateIndices s N d) :
    exists_ratio_generators d (C u * F) β = u • exists_ratio_generators d F β := by
  obtain ⟨e, -, he⟩ := (k.exists_ratio_generators s N d).1
  ext α
  rw [he, coeff_C_mul, coeff_smul, he, smul_eq_mul]

theorem gen_eq_adjoin_of_range_eq {N : ℕ} {A J J' : Type} [CommRing A] {G : J → is_polynomial_map N A} {G' : J' → is_polynomial_map N A}
    (h : Submodule.span A (Set.range G) = Submodule.span A (Set.range G')) : gen G = gen G' := by
  unfold gen Ideal.span
  rw [← Submodule.span_span_of_tower A (is_polynomial_map N A) (Set.range G), h, Submodule.span_span_of_tower]

theorem rename_matrix_action_1 {s N : ℕ} {A : Type} [CommRing A] (g : Matrix (Fin N) (Fin N) A) (π : Equiv.Perm (Fin (s + 1)))
    (F : matrix_coordinate_polynomial s N A) : rename (Prod.map π id) (matrix_action_on_polynomial g F) = matrix_action_on_polynomial g (rename (Prod.map π id) F) := by
  have : (rename (Prod.map π id) : matrix_coordinate_polynomial s N A →ₐ[A] matrix_coordinate_polynomial s N A).comp
      (aeval (fun q : RelationTerm s N => ∑ j, C (g q.2 j) * X (q.1, j))) =
      (aeval (fun q : RelationTerm s N => (∑ j, C (g q.2 j) * X (q.1, j) : matrix_coordinate_polynomial s N A))).comp (rename (Prod.map π id)) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [Prod.map]
  exact DFunLike.congr_fun this F

theorem iterated_derivative_bound_of_cone (k : RadicalModuleHypotheses) {s N n d a b : ℕ} {K : Type} [Field K] {F : matrix_coordinate_polynomial s N K} (h : cone_transform_condition n d a b F) :
    iterated_derivative_bound (N - (n + 1)) d ⊤ F := by
  let ψ : K →+* ↥(⊤ : ValuationSubring K) :=
    (RingHom.id K).codRestrict (⊤ : ValuationSubring K) fun x => ValuationSubring.mem_top x
  obtain ⟨I, hI⟩ := h.trans
  refine ⟨map ψ F, ?_, ?_, I, ?_⟩
  · rw [map_map]
    exact map_id F
  · rw [ratio_generators_map k]
    refine (((k.gen N K _ (exists_ratio_generators d F)).2.2.2 _ ψ).2.2.1 _).1 fun E _ φ x hx => ?_
    obtain ⟨ι, κ, q, -, hq⟩ := h.nice.1.2.1 E φ x hx
    rw [eval₂_mul] at hq
    exact ⟨ι, κ, right_ne_zero_of_mul hq⟩
  · rw [((k.matrix_action_on_polynomial s N K F).2.2.2.2.2.1 _ ψ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map ψ
    rwa [ψ.map_det] at this

theorem quadratic_annihilator_matrix_action (k : RadicalModuleHypotheses) (admissible_polynomial_family_estimate : iterated_derivative_bound_matrix_action) {s N n d a b : ℕ} {K : Type} [Field K] {F : matrix_coordinate_polynomial s N K}
    (h : cone_transform_condition n d a b F) (g : GL (Fin N) K) :
    cone_transform_condition n d a b (matrix_action_on_polynomial g.val F) ∧ eval_eq_zero_of_mapped_theta_vanishing d (matrix_action_on_polynomial g.val F) = move g (eval_eq_zero_of_mapped_theta_vanishing d F) := by
  have hs := ((k.exists_ratio_generators s N d).2 K F h.multiadditive_extension).2.1 g
  refine ⟨⟨h.pos, ?_, ((k.matrix_action_on_polynomial s N K F).2.2.2.1 d h.multiadditive_extension).1 _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h.ne
    have e := (k.matrix_action_on_polynomial s N K F).2.1 g.val (g⁻¹).val
    rw [h0, Units.mul_inv, (k.matrix_action_on_polynomial s N K F).1] at e
    rw [← e]
    exact map_zero _
  · intro π
    rw [rename_matrix_action_1, h.alt, Units.smul_def, Units.smul_def]
    exact map_zsmul (aeval _) _ _
  · rw [hs]
    refine le_trans ?_ h.rank
    exact exists_rank_bound_of_valuation_le (RingHom.id K)
      (aeval (fun i => (∑ j, C (g.val i j) * X j : is_polynomial_map N K)) : is_polynomial_map N K →ₐ[K] is_polynomial_map N K).toRingHom.toAddMonoidHom
      (fun a x => map_smul (aeval (fun i => (∑ j, C (g.val i j) * X j : is_polynomial_map N K)) : is_polynomial_map N K →ₐ[K] is_polynomial_map N K) a x) (exists_ratio_generators d F)
  · exact (k.nice N n d a b K _ (exists_ratio_generators d F) h.nice).2 _ g hs
  · obtain ⟨F₀, h0, -, I, hI⟩ := admissible_polynomial_family_estimate s N _ d K ⊤ F g h.multiadditive_extension
      (fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) (iterated_derivative_bound_of_cone k h)
    refine ⟨I, ?_⟩
    rw [← h0, ((k.matrix_action_on_polynomial s N _ F₀).2.2.2.2.2.1 _ _).2.2.1 I]
    have := hI.map (⊤ : ValuationSubring K).subtype
    rw [RingHom.map_det] at this
    exact this.ne_zero
  · unfold eval_eq_zero_of_mapped_theta_vanishing
    rw [gen_eq_adjoin_of_range_eq hs, (k.move N K (gen (exists_ratio_generators d F)) g).2.2.2.2.1, (k.move N K (gen (exists_ratio_generators d F)) g).2.2.2.1]

theorem quadratic_annihilator_unit_mul (k : RadicalModuleHypotheses) {s N n d a b : ℕ} {K : Type} [Field K] {F : matrix_coordinate_polynomial s N K} (h : cone_transform_condition n d a b F) (u : Kˣ) :
    cone_transform_condition n d a b (C (u : K) * F) ∧ eval_eq_zero_of_mapped_theta_vanishing d (C (u : K) * F) = eval_eq_zero_of_mapped_theta_vanishing d F := by
  have hs : Submodule.span K (Set.range (exists_ratio_generators d (C (u : K) * F))) = Submodule.span K (Set.range (exists_ratio_generators d F)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨β, rfl⟩
    · rw [ratio_generators_constant_mul k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    · have e : exists_ratio_generators d F β = (u : K)⁻¹ • exists_ratio_generators d (C (u : K) * F) β := by
        rw [ratio_generators_constant_mul k, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  refine ⟨⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (fun h0 => u.ne_zero (C_injective _ _ (h0.trans C_0.symm))) h.ne
  · rw [C_mul']
    exact support_smul.trans h.multiadditive_extension
  · intro π
    rw [map_mul, rename_C, h.alt, Units.smul_def, Units.smul_def, mul_smul_comm]
  · rw [hs]
    exact h.rank
  · refine (k.nice N n d a b K _ (exists_ratio_generators d F) h.nice).2 _ 1 ?_
    rw [hs]
    congr 2
    funext β
    exact ((k.subst N K _).1).symm
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    have e : weighted_partial_coeff_matrix I (C (u : K) * F) = (u : K) • weighted_partial_coeff_matrix I F := by
      ext q r
      simp only [weighted_partial_coeff_matrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pderiv_C_mul]
      rw [← coeff_C_mul, Finset.mul_sum]
      exact congrArg (fun f : matrix_coordinate_polynomial s N K => f.coeff (I q))
        (Finset.sum_congr rfl fun l _ => mul_left_comm (X (l, r.2) : matrix_coordinate_polynomial s N K) _ _)
    rw [e, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hI
  · unfold eval_eq_zero_of_mapped_theta_vanishing
    rw [gen_eq_adjoin_of_range_eq hs]

theorem cone_transform_map (k : RadicalModuleHypotheses) {s N n d a b : ℕ} {K L : Type} [Field K] [Field L] {F : matrix_coordinate_polynomial s N K} (h : cone_transform_condition n d a b F)
    (φ : K →+* L) : cone_transform_condition n d a b (map φ F) := by
  refine ⟨h.pos, ?_, ((k.matrix_action_on_polynomial s N K F).2.2.2.2.2.1 _ φ).2.2.2.2 d h.multiadditive_extension, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact h.ne (map_injective φ φ.injective (h0.trans (map_zero _).symm))
  · intro π
    rw [← map_rename, h.alt, Units.smul_def, Units.smul_def, map_zsmul]
  · rw [ratio_generators_map k]
    refine le_trans ?_ h.rank
    exact exists_rank_bound_of_valuation_le φ (map φ : is_polynomial_map N K →+* is_polynomial_map N L).toAddMonoidHom (fun a x => by
      show map φ (a • x) = φ a • map φ x
      rw [← C_mul', ← C_mul', map_mul, map_C]) (exists_ratio_generators d F)
  · rw [ratio_generators_map k]
    exact (k.nice N n d a b K _ (exists_ratio_generators d F) h.nice).1 L φ
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    rw [((k.matrix_action_on_polynomial s N K F).2.2.2.2.2.1 _ φ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map φ
    rw [φ.map_det] at this
    exact this.ne_zero

end number_field_dedekind_domain_condition_1

open number_field_dedekind_domain_condition_1 in
theorem finite_field_criterion_of_valuation : RadicalModuleHypotheses → iterated_derivative_bound_matrix_action → cone_transform_of_field_points → number_field_valuation_bound_1 := by
  intro k admissible_polynomial_family_estimate gg s N n d a b K _ _ F
  refine ⟨fun h => ⟨quadratic_annihilator_matrix_action k admissible_polynomial_family_estimate h, quadratic_annihilator_unit_mul k h, iterated_derivative_bound_of_cone k h⟩, fun L _ φ => ⟨fun h => ?_, fun h => cone_transform_map k h φ⟩⟩
  have hm : matrix_polynomial_degree_bound d F := by
    have := h.multiadditive_extension
    unfold matrix_polynomial_degree_bound at this ⊢
    rwa [support_map_of_injective F φ.injective] at this
  obtain ⟨u, hu, hφ⟩ := gg s N n d a b K K F hm
  have := hφ L φ (fun h0 => hu (φ.injective (h0.trans (map_zero φ).symm))) h
  have e : map (algebraMap K K) F = F := map_id F
  rwa [e] at this

end ProjectiveVarieties_1
