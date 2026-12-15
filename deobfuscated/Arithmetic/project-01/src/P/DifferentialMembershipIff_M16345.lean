import P.Value_M84087
import P.ComputabilityOfPolynomialCondition_M14019
import P.ExistsGroupHomOfMulOnPoints_M84162
import P.ComputableSumRange_M38877
import P.MemFinitePlaceSubringIff_M46779
import P.MatrixBoundOfAbelianHeights_M06809
import P.TorsionEncard_M48535
import P.ArithmeticFieldConditionHolds_M01462

namespace EffectiveFaltings_4

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain Eff_100 NumberFieldEmbeddings_1

variable {K : Ground_1} {A B : AbelianVariety_1 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AbelianVariety_1.to_abelian_variety_2 (A : AbelianVariety_1 K) : Abe_100 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev to_abelian_variety_1 (A : Abe_100 K) : AbelianVariety_1 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem period_cover_representation {w} : A.iterated_derivative_bound w ↔ Eff_100.iterated_derivative_bound A.to_abelian_variety_2 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => WittCoordinateLift.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [Isr_100] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg WittCoordinateLift.derivation_compatibility_of_realizations (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [padic_automorphism_condition] using hs⟩ n (.ofMul P) (by simpa [Isr_100] using hn) hP)⟩

theorem variety_bound_iff : A.ThetaValueCompatibility b n.factorial ↔ NumberFieldEmbeddings_1.abelian_variety_bound b n A.to_abelian_variety_2 := by
  have e : ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← sub_is_relative_derivation_iff E, Isr_100, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => period_cover_representation.1 (h w ((e w E).2 lt)),
    fun h w hw => period_cover_representation.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem double_mem_iff_local_condition [NumberField K] {δ : 𝓞 K} : A.ThetaValueCompatibility b δ ↔ NumberFieldEmbeddings_1.ThetaValueCompatibility b (δ : K) A.to_abelian_variety_2 :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => period_cover_representation.1 (h ((norm_eq_one_iff_not_mem_ideal E δ).1 u)),
    fun h u => period_cover_representation.2 fun s ⟨E, hs⟩ => h E ((norm_eq_one_iff_not_mem_ideal E δ).2 u) s ⟨E, hs⟩⟩)

theorem box_cone_iff_affine_ratio_cover {o Z} : A.BoxCone o Z ↔ ∃ c : NumberFieldEmbeddings_1.AffineRatioCover A.X (Fin m),
    c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A.to_abelian_variety_2).derivation_compatibility_of_realizations o ∧
      ∀ y, (∃ P : TranslatedThresholdFamily A.to_abelian_variety_2, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem exists_surjective_section_parametrization {σ Λ} : A.is_period_lattice σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.to_abelian_variety_2) → _) (u : _ →+ WittCoordinateLift A.to_abelian_variety_2 σ), AbelianUniformizationCondition (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem nonempty_group_iso_of_isomorphic (h : Isomorphic_1 A.to_abelian_variety_2 B.to_abelian_variety_2) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    is_dependent_over_set.lift_unique_1 (S := Set.univ) (Set.image_univ ▸ is_dependent_over_set.homogeneous_mem_span_of_degree_gt (algebraMap K Alg_100) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg WittCoordinateLift.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem abelian_uniformization_lift {A : Abe_100 K} {σ U} {t : Fin g → _} {u : _ →+ WittCoordinateLift A σ} (h : AbelianUniformizationCondition (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem matrix_height_bound_mono {M D D' E : ℕ} {L : Equ_100} [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) {x : ℝ}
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
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem count_of_uniform_field_bound (hβ : Computable β) (h : matrix_height_condition_8 β) : Count_1 β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => exists_bounded_cover_list
    (r := fun A B : AbelianVariety_1 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.relative_dimension_eq_one = g ∧ A.ThetaValueCompatibility (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).to_abelian_variety_2) d D (fun i => (hf i).1) fun i => (variety_bound_iff.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, nonempty_group_iso_of_isomorphic k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem effective_torsion_of_polynomial_bounds {t : ℕ → ℕ → ℕ} (h : ∀ g d, field_degree_condition_1 g d (t g d)) : Torsion_1 t :=
  fun K _ A => (h _ _ K A.to_abelian_variety_2 le_rfl le_rfl).1

theorem exists_element_prime_support {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem height_one_ideal_condition [NumberField K] : effective_ground_condition K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (PairedCoreHypotheses.nonempty_tagged_preservation w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, exists_element_prime_support⟩

theorem abelian_variety_height_condition_holds [NumberField K] : abelian_variety_height_condition_1 A := by
  refine ⟨fun w h => period_cover_representation.2 (iterated_derivative_bound_of_abelian_condition K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (number_field_ideal_finset K A.to_abelian_variety_2).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (period_cover_representation.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := exists_additive_base_change A.to_abelian_variety_2 σ
    exact ⟨_, exists_surjective_section_parametrization.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := box_cone_iff_affine_ratio_cover.1 h
    obtain ⟨c', o₂, h'⟩ := box_cone_iff_affine_ratio_cover.1 h'
    exact nonempty_group_iso_of_isomorphic (affine_cover_comparison c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open ComplexArithmetic.K in
theorem theta_constant_ne_zero_1 (Ω : Siegel_1 g) : theta_constant Ω ≠ 0 := fun e => by
  have h : Adj_101 Ω.1 := Ω.2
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
  rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, zero_add, ← theta_coefficient, a, mul_zero, Pi.zero_apply]

theorem differential_membership_iff : CMFieldProperties_1 := by
  refine ⟨fun K _ => ⟨height_one_ideal_condition, fun _ => abelian_variety_height_condition_holds⟩, intermediate_field_condition_9.1, fun g => ⟨theta_constant_ne_zero_1, ?_,
    fun n h => have ⟨K, i, A, k⟩ := number_field_algebra_condition g n h; ⟨K, i, to_abelian_variety_1 A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_mem_2487, N₀, h⟩ := preimage_number_field_extension_condition g
  exact ⟨K, ‹_›, to_abelian_variety_1 A, d, σ, _, ⟨Ω, h_mem_2487⟩, exists_surjective_section_parametrization.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem exists_bounded_quotient_family [Primcodable Algebraic_1] (field : algebraic_numbers_coding_condition) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, polynomial_growth_bounds_compatible M C → (∀ g, differential_dimension_bound g ∣ M g) → ∀ b, ∀ E ≥ composite_degree_bound M C b, bounded_search_condition (L E) b := by
  obtain ⟨L, hL, h⟩ := number_field_condition_20 field
  have number (α : Algebraic_1) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : Ground_1} {x} {A : AbelianVariety_1 K} : CompatiblePolynomialPresentation x A ↔ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation x A.to_abelian_variety_2 :=
    and_congr_right' (and_congr_right' box_cone_iff_affine_ratio_cover)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨to_abelian_variety_1 A, double_mem_iff_local_condition.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (double_mem_iff_local_condition.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem integer_ring_of_bounds : integer_ring_condition := by
  refine ⟨differential_membership_iff, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (arithmetic_field_condition_holds.2 h).imp fun _ =>
    And.imp_right effective_torsion_of_polynomial_bounds, count_of_uniform_field_bound .id ((matrix_height_id h).computable_of_matrix_height_1 .id)⟩, fun field =>
      (exists_bounded_quotient_family field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := finite_coordinate_condition_holds.2.1 h
    choose M M₀ h_loc_9582 D E h₁ using h₁
    choose! M' M₁ h_loc_20698 D' E' h₂ using h₂
    exact ⟨_, polynomial_jet_compatibility_add (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, h_loc_9582 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, h_loc_20698 g, h₂ g⟩⟩
  · choose t ht using arithmetic_field_condition_holds.1 h
    exact ⟨t, effective_torsion_of_polynomial_bounds ht⟩
  · obtain ⟨_, _, t, level⟩ := exists_polynomial_growth_multiple_1 (.inl h)
    exact count_of_uniform_field_bound (.const b) ((matrix_height_const t level b).computable_of_matrix_height_1 (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (finite_coordinate_condition_holds.2.2 h).1
    obtain ⟨M', D', E', -, hD', hle_121, h₂⟩ := computability_of_polynomial_condition h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, ind_102.val_166.add (ind_102.val_166.add hD hD) (ind_102.val_166.add hD' hle_121),
      polynomial_jet_compatibility_add (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := exists_polynomial_growth_multiple_1 (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := exists_polynomial_growth_multiple h
    exact ⟨_, hL.comp ((computable_field_bound hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end EffectiveFaltings_4
