import P.Value_M80168
import P.ComputabilityOfPolynomialCondition_M14019
import P.CompatiblePolynomialPresentation_M16327
import P.FieldBoundOfComputable_M76701
import P.ExistsGroupHomOfMulOnPoints_M84162
import P.ComputableListOfMatrixBound_M39229
import P.MemFinitePlaceSubringIff_M46779

namespace shafarevich_finiteness_3

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix Eff_100 NumberFieldEmbeddings_1

variable {K : Ground_1} {A B : AbelianVariety_1 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AbelianVariety_1.to_abelian_variety_2 (A : AbelianVariety_1 K) : Abe_100 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev to_abelian_variety_1 (A : Abe_100 K) : AbelianVariety_1 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem period_cover_representation {w} : A.iterated_derivative_bound w ↔ Eff_100.iterated_derivative_bound A.to_abelian_variety_2 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => WittCoordinateLift.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [Isr_100] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg WittCoordinateLift.derivation_compatibility_of_realizations (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [padic_automorphism_condition] using hs⟩ n (.ofMul P) (by simpa [Isr_100] using hn) hP)⟩

theorem variety_bound_iff : A.abelian_variety_bound b n ↔ NumberFieldEmbeddings_1.abelian_variety_bound b n A.to_abelian_variety_2 := by
  have e : ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← sub_is_relative_derivation_iff E, Isr_100, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => period_cover_representation.1 (h w ((e w E).2 lt)),
    fun h w hw => period_cover_representation.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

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

theorem arithmetic_system_of_density (h : arithmetic_scheme_bound β) : arithmetic_system_condition β := by
  obtain ⟨H, L, hH, hL, h⟩ := h
  refine ⟨H, L, hH, hL, fun n K _ A ⟨d, D⟩ good => ?_⟩
  obtain ⟨m, hm, d, hd, c, o, F, h₁, h₂, h₃, h₄⟩ := h n K A.to_abelian_variety_2 (d.trans (min_le_left _ _)) good.1
    ⟨d.trans (min_le_right _ _), D⟩ (variety_bound_iff.1 good).2
  exact ⟨m, hm, d, hd, o, F, h₂, h₃, box_cone_iff_affine_ratio_cover.2 ⟨c, h₁, h₄⟩⟩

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
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ ⟨d, D⟩ => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => exists_bounded_cover_list
    (r := fun A B : AbelianVariety_1 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.relative_dimension_eq_one = g ∧ A.abelian_variety_bound (β n) n) fun f hf =>
      (h n g g.is_le K (fun i => (f i).to_abelian_variety_2) d D (fun i => (hf i).1) fun i => (variety_bound_iff.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, nonempty_group_iso_of_isomorphic k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem number_field_bound_of_matrix_data {H : ℕ → ℕ} {L : ℕ → _} (hH : Computable H)
    (h : ∀ n, subgroup_bound_condition (β n) n (bounded_lattice_relations (H n) (L n))) :
    effective_faltings_condition β := ⟨H, hH, fun n K _ A σ Λ ⟨d, D⟩ good hΛ => by
  obtain ⟨U, t, u, hu, rfl⟩ := exists_surjective_section_parametrization.1 hΛ
  obtain ⟨Ω, N, h_mem_2487, N₀, h₁, h₂, ⟨L, _, i, y, κ, e, hL, hy⟩, -⟩ := h n K A.to_abelian_variety_2 σ U t u (d.trans (min_le_left _ _))
    good.1 ⟨d.trans (min_le_right _ _), D⟩ (variety_bound_iff.1 good).2 hu
  exact ⟨⟨Ω, h_mem_2487⟩, ⟨N, N₀, h₁, h₂⟩, L, ‹_›, i, y, κ, e, hL, (Real.log_le_self (mulHeight_pos y).le).trans hy⟩⟩

theorem differential_membership_iff : CMFieldProperties_1 := by
  refine ⟨fun K _ A => ⟨fun w h => period_cover_representation.2 (iterated_derivative_bound_of_abelian_condition K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩,
    fun g => ?_⟩
  · obtain ⟨S, hS⟩ := (number_field_ideal_finset K A.to_abelian_variety_2).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (period_cover_representation.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := exists_additive_base_change A.to_abelian_variety_2 σ
    exact ⟨_, exists_surjective_section_parametrization.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := box_cone_iff_affine_ratio_cover.1 h
    obtain ⟨c', o₂, h'⟩ := box_cone_iff_affine_ratio_cover.1 h'
    exact nonempty_group_iso_of_isomorphic (affine_cover_comparison c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_mem_2487, N₀, h⟩ := preimage_number_field_extension_condition g
    exact ⟨K, ‹_›, to_abelian_variety_1 A, d, σ, _, ⟨Ω, h_mem_2487⟩, exists_surjective_section_parametrization.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem integer_ring_of_bounds : integer_ring_condition := by
  refine ⟨differential_membership_iff, fun h => ⟨?_, fun b => ?_⟩, fun h => ⟨?_, arithmetic_system_of_density (number_field_geometric_computability.2.1 h),
    count_of_uniform_field_bound .id ((matrix_height_id h).computable_of_matrix_height_1 .id), ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := finite_coordinate_condition_holds.2.1 h
    choose M M₀ h_loc_9582 D E h₁ using h₁
    choose! M' M₁ h_loc_20698 D' E' h₂ using h₂
    exact ⟨_, polynomial_jet_compatibility_add (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, h_loc_9582 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, h_loc_20698 g, h₂ g⟩⟩
  · obtain ⟨_, _, t, level⟩ := exists_polynomial_growth_multiple_1 (.inl h)
    obtain ⟨H, L, hH, -, k⟩ := (computable_bounds_of_arithmetic (.inl h)).1 b
    exact ⟨arithmetic_system_of_density (number_field_geometric_computability.1 h b),
      count_of_uniform_field_bound (.const b) ((matrix_height_const t level b).computable_of_matrix_height_1 (.const b)), number_field_bound_of_matrix_data hH k⟩
  · obtain ⟨M, D, -, hD, h₁⟩ := (finite_coordinate_condition_holds.2.2 h).1
    obtain ⟨M', D', E', -, hD', hle_121, h₂⟩ := computability_of_polynomial_condition h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, ind_102.val_166.add (ind_102.val_166.add hD hD) (ind_102.val_166.add hD' hle_121),
      polynomial_jet_compatibility_add (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨H, L, hH, -, k⟩ := (matrix_computability_1 h).1
    exact number_field_bound_of_matrix_data hH fun n K _ A σ U t u _ d small => k n K A σ U t u small d

theorem computable_of_sound_and_complete [Primcodable Alg_100] (h : NumberFieldEmbeddings_1.bounded_search_condition β) : bounded_search_condition β :=
  have e {K : Ground_1} {x} {A : AbelianVariety_1 K} : CompatiblePolynomialPresentation x A ↔ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation x A.to_abelian_variety_2 :=
    and_congr_right' (and_congr_right' box_cone_iff_affine_ratio_cover)
  h.imp fun _ h => ⟨h.1, fun α n _ hn ⟨d, D⟩ => (h.2 α n hn d D).imp
    (fun k x hx => (k x hx).elim fun A k => ⟨to_abelian_variety_1 A, variety_bound_iff.2 k.1, e.2 k.2⟩)
    fun k _ good => (k _ (variety_bound_iff.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem embedding_condition_transfer (h : NumberFieldEmbeddings_1.subfield_effectivity_condition) : subfield_effectivity_condition :=
  ⟨h.1, fun c => (h.2 c).imp (fun k G b => computable_of_sound_and_complete (k G b)) fun k G => computable_of_sound_and_complete (k G)⟩

end shafarevich_finiteness_3
