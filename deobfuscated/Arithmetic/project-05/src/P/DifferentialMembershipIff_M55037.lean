import P.FinsetConditionIffCompatiblePresentati_M08785
import P.IntegralElementEstimate_M20706
import P.ExistsPeriodRatioNormLtOne_M26511
import P.NumberFieldDegreeEstimate_M85104
import P.ExistsContinuousLinearReindexing_M86472
import P.DoubleSumBound_M78913
import P.IndependentGermFamilyBound_M12442
import P.IntegerRingCondition_M92473

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain NumberFieldEmbeddings_1 denominator_number_field_valuation_condition regular_derivation_fiberwise_tower_principle

namespace AbelianSetting_1

open ArithmeticLattices (exponent_threshold)

variable {K : Ground_1} {A B : AbelianVariety_1 K} {b n m g : ℕ}

abbrev AbelianVariety_1.to_abelian_variety_2 {F : Type} [Field F] (A : AbelianVariety_1 F) : AbelianVariety_2 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev to_abelian_variety_1 (A : AbelianVariety_2 K) : AbelianVariety_1 K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem height_one_iff_padic_embedding {w} : A.torsion_invariance_at_height_one_prime w ↔ padic_embedding_condition A.to_abelian_variety_2 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => integral_realization_type.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.point_morphism_1 E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [base_field_order_condition] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg integral_realization_type.point_morphism (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [padic_galois_compatibility] using hs⟩ n (.ofMul P) (by
        simpa [base_field_order_condition] using hn) hP)⟩

private theorem period_cover_representation [NumberField K] {w} : A.iterated_derivative_bound w ↔ padic_embedding_condition A.to_abelian_variety_2 w :=
  (algebraic_integral_condition_holds K A.to_abelian_variety_2 w).symm

private theorem double_mem_iff_local_condition [NumberField K] {δ : 𝓞 K} :
    A.ThetaValueCompatibility b δ ↔ NumberFieldEmbeddings_1.ThetaValueCompatibility b (δ : K) A.to_abelian_variety_2 :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => period_cover_representation.1 (h ((norm_eq_one_iff_not_mem_ideal E δ).1 u)),
    fun h u => period_cover_representation.2 fun s ⟨E, hs⟩ => h E ((norm_eq_one_iff_not_mem_ideal E δ).2 u) s ⟨E, hs⟩⟩)

private theorem box_cone_iff_affine_ratio_cover {o Z} : A.BoxCone o Z ↔ ∃ c : NumberFieldEmbeddings_1.AffineRatioCover A.X (Fin m),
    c.represents_in_ratio_cover (0 : faltings_model_data A.to_abelian_variety_2).point_morphism o ∧
      ∀ y, (∃ P : faltings_model_data A.to_abelian_variety_2, c.represents_in_ratio_cover P.point_morphism y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem exists_surjective_section_parametrization {σ Λ} : A.is_period_lattice σ Λ ↔
    ∃ (U : _) (t : Fin (faltings_bound A.to_abelian_variety_2) → _) (u : _ →+ integral_realization_type A.to_abelian_variety_2 σ),
      SurjectiveSectionParametrization (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem nonempty_group_iso_of_isomorphic (h : Isomorphic_1 A.to_abelian_variety_2 B.to_abelian_variety_2) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    hom_ext_of_points (S := Set.univ) (Set.image_univ ▸ finite_type_point_range
      (algebraMap K base_field) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg integral_realization_type.point_morphism_1 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem abelian_uniformization_lift {A : AbelianVariety_2 K} {σ U} {t : Fin g → _} {u : _ →+ integral_realization_type A σ}
    (h : SurjectiveSectionParametrization (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem matrix_height_bound_mono {M D D' E : ℕ} {L : faltings_data} [NumberField L]
    (z : AlgebraicPeriodData g M L)
    (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    theta_coordinate_height_bound ⟨z.Ω, z.exi_130⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.exists_theta_constant_height_bound M₀ h_loc_9582
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem polynomial_jet_compatibility_add {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, degree_height_bound g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → uniform_ideal_bound_condition g M d k (D' (g, d, k)) (E' (g, d, k))) :
    polynomial_jet_compatibility fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := exists_surjective_section_parametrization.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, h_loc_9582, h⟩ := h A.relative_dimension_eq_one
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.to_abelian_variety_2 S σ U t u le_rfl rfl (fun w hw => period_cover_representation.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.exi_130⟩, ⟨N, Q, abelian_uniformization_lift hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      matrix_height_bound_mono z M₀ h_loc_9582 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, h_loc_9582, h⟩ := h' A.relative_dimension_eq_one
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.to_abelian_variety_2 S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => period_cover_representation.1 (good w hw)) hu Ω.2 N₀ (fun v wed_100 => (h₁ v wed_100).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.exi_130⟩ = Ω := Subtype.ext e
    exact matrix_height_bound_mono z M₀ h_loc_9582 (by positivity) hL h₄ le_add_self

theorem exists_bounded_cover_list {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem exists_element_prime_support {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open ExplicitBounds_1.AbelianVariety_1.Complex in
theorem exists_nat_krull_dim {F : Type} [Field F] (A : AbelianVariety_1 F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := exists_affine_etale_chart ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((le_ring_krull_dim_of_point C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (AbelianVariety_1.Complex.underlying_spec_morphism C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', int_109⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val int_109, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.ring_krull_dim_open_chart_le θ y))

theorem box_cone_of_group_iso (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.BoxCone o Z) :
    A.BoxCone o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := box_cone_iff_affine_ratio_cover.1 h
  refine box_cone_iff_affine_ratio_cover.2 ⟨AffineRatioCover.exi_108 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AffineRatioCover.pullback_point_condition_iff c]
    have : (0 : faltings_model_data A.to_abelian_variety_2).point_morphism ≫ f.hom.left =
      (0 : faltings_model_data B.to_abelian_variety_2).point_morphism :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.point_morphism_1 ≫ f.hom), (AffineRatioCover.pullback_point_condition_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.point_morphism_1 ≫ f.inv), (AffineRatioCover.pullback_point_condition_iff c f _ y).2 ?_⟩
    have : P.point_morphism = ((P.point_morphism_1 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem abelian_variety_height_condition_holds [NumberField K] : abelian_variety_height_condition_1 A := by
  refine ⟨?_, fun _ => period_cover_representation.trans height_one_iff_padic_embedding.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => box_cone_of_group_iso f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := exists_nat_krull_dim A
    rw [AbelianVariety_1.relative_dimension_eq_one, h]
    rfl
  · obtain ⟨S, hS⟩ := (number_field_ideal_finset K A.to_abelian_variety_2).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (period_cover_representation.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := exists_additive_base_change A.to_abelian_variety_2 σ
    exact ⟨_, exists_surjective_section_parametrization.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := box_cone_iff_affine_ratio_cover.1 h
    obtain ⟨c', o₂, h'⟩ := box_cone_iff_affine_ratio_cover.1 h'
    exact nonempty_group_iso_of_isomorphic (affine_cover_comparison c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold AbelianVariety_1.relative_dimension_eq_one
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem theta_constant_ne_zero_1 (Ω : Siegel_1 g) : theta_constant Ω ≠ 0 := fun e => by
  have h : is_period_matrix Ω.1 := Ω.2
  refine normalized_point_ne_zero h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : w_arith.AbelianHeights_1.theta_value_at_level 8 Ω.1 c = theta_constant Ω c := by
    unfold theta_constant w_arith.AbelianHeights_1.theta_value_at_level w_arith.AbelianHeights_1.the_102
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [theta_value_eq_phase_mul h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [NumberFieldEmbeddings_1.period_coordinate_eval_eq h, stable_of_integral_pairing, zero_add, ← theta_coefficient, a, mul_zero,
    Pi.zero_apply]

theorem differential_membership_iff : CMFieldProperties_1 := by
  refine ⟨fun K _ => ⟨⟨?_, exists_element_prime_support⟩, fun _ => abelian_variety_height_condition_holds⟩, fun _ _ => exists_nat_krull_dim,
    fun g =>
    ⟨theta_constant_ne_zero_1, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := number_field_algebra_condition g n h; ⟨K, i, to_abelian_variety_1 A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_mem_2487, N₀, h⟩ := preimage_number_field_extension_condition g
    exact ⟨K, ‹_›, to_abelian_variety_1 A, d, σ, _, ⟨Ω, h_mem_2487⟩, exists_surjective_section_parametrization.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := number_field_specialization_holds_1 _ g.succ_ne_zero
    exact ⟨K, ‹_›, to_abelian_variety_1 A, d, w, mt period_cover_representation.1 h⟩

private theorem count_of_uniform_field_bound {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, uniform_field_bound g (min b n) n (H b n)) :
    Count_1 fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => exists_bounded_cover_list
    (r := fun A B : AbelianVariety_1 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.relative_dimension_eq_one = g ∧ A.ThetaValueCompatibility b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).to_abelian_variety_2) d D (fun i => (hf i).1) fun i w E lt =>
        period_cover_representation.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← sub_is_relative_derivation_iff E, base_field_order_condition,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, nonempty_group_iso_of_isomorphic k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem padic_polynomial_presentation {β : Basis (Fin n) ℚ K} {x : ExplicitConstantsForm_1 n} :
    CompatiblePolynomialPresentation (basis_coordinates_to_algebraic β) x A ↔ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A.to_abelian_variety_2 := by
  refine box_cone_iff_affine_ratio_cover.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem exists_integral_abelian_variety_output {Φ : effective_faltings_data} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : faltings_data) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, integral_structure_matrices β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : AbelianVariety_2 K, NumberFieldEmbeddings_1.ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧
        NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (ExplicitConstantsForm_1.relative_differential_annulus_bound β x) A) ∧
        ∀ A : AbelianVariety_2 K, NumberFieldEmbeddings_1.ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (ExplicitConstantsForm_1.relative_differential_annulus_bound β x) A) :
    is_valid_search_procedure Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic_1)) = basis_coordinates_to_algebraic β := funext fun v => by
    rw [basis_coordinates_to_algebraic, Basis.equivFun_symm_apply]
  have e₂ : basis_coordinates_to_algebraic β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, padic_polynomial_presentation, double_mem_iff_local_condition, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨to_abelian_variety_1 A, k⟩, fun A => q A.to_abelian_variety_2⟩

attribute [local irreducible] Computable denominator_number_field_valuation_condition.field_size_bound field_complexity_bound in
theorem integer_ring_of_bounds : integer_ring_condition := by
  refine ⟨differential_membership_iff, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (field_degree_condition_for_torsion_bound e C h g d).galois_matrix_factorization_bound F A.to_abelian_variety_2 hd hg,
    count_of_uniform_field_bound fun b n => (bounded_field_complexity_of_integrality_bound e C h b n _ le_rfl).classes,
      exists_integral_abelian_variety_output (exists_compatible_presentation_candidate e C h),
    exists_integral_abelian_variety_output fun K _ n β T t δ b o i => (integral_basis_estimate e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    exists_integral_abelian_variety_output fun K _ n β T t δ b o i => ⟨integral_element_estimate_1 e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨computable_finite_bound he hC, computable_torsion_bound he hC, ?_⟩⟩⟩
  · have h := polynomial_growth_of_coeff_bounds h
    exact polynomial_jet_compatibility_add
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.number_field_degree_estimate (h _).1 (h _).2.1 fun _ => le_sum_range_of_le _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.extended_degree_estimate (h g).1 (h g).2.1 hk fun _ => le_sum_range_of_le _⟩
  · have E := (computable_field_bound (computable_ring_bound he)
      (computable_finset_family he hC (computable_ring_bound he))).comp (.fst (α := ℕ) (β := ℕ))
    exact IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_pointwise_add_2 .fst (.const 1))
      (computable_uniform_field_bound .fst (computable_field_complexity_bound .fst E .snd) .snd)

end AbelianSetting_1
