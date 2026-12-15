import P.DifferentialMembershipIff_M16345
import P.Value_M32958
import P.ExistsPeriodRatioNormLtOne_M68793
import P.ComputableIntegralBound_M84434
import P.ExistsPosNatNormNeOneAndLogEq_M69150
import P.CardLePowOfBinaryMapHeightBound_M41485
import P.NumberFieldDegreeEstimate_M00298
import P.IntegralThetaFamily_M09421
import P.ComputableTorsionBound_M99055
import P.DoubleSumBound_M46532
import P.IndependentGermFamilyBound_M10796

namespace ArithmeticLattices

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix Eff_100 NumberFieldEmbeddings_1
  denominator_number_field_valuation_condition regular_derivation_fiberwise_tower_principle

def exponent_threshold (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * denominator_number_field_valuation_condition.field_size_bound b n (field_complexity_bound b n (recursive_integrality_bound e C b))

def integer_ring_condition : Prop := CMFieldProperties_1 ∧ ∀ e C, (NumberFieldPolynomials_2.degree_coefficient_bounds e C → polynomial_jet_compatibility (triple_growth_bound e C) ∧
  Torsion_1 (torsionBound_1 e C) ∧ Count_1 (exponent_threshold e C) ∧ is_valid_search_procedure fun T => compute_explicit_constants T e C) ∧
    (Computable e → Computable₂ C →
      Computable (triple_growth_bound e C) ∧ Computable₂ (torsionBound_1 e C) ∧ Computable₂ (exponent_threshold e C))

variable {K : Ground_1} {A B : AbelianVariety_1 K} {b n m g : ℕ}

abbrev AbelianVariety_1.to_abelian_variety_2 {F : Type} [Field F] (A : AbelianVariety_1 F) : Abe_100 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev to_abelian_variety_1 (A : Abe_100 K) : AbelianVariety_1 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem period_cover_representation {w} : A.iterated_derivative_bound w ↔ Eff_100.iterated_derivative_bound A.to_abelian_variety_2 w :=
  EffectiveFaltings_4.period_cover_representation (A := EffectiveFaltings_4.to_abelian_variety_1 A.to_abelian_variety_2)

theorem double_mem_iff_local_condition [NumberField K] {δ : 𝓞 K} : A.ThetaValueCompatibility b δ ↔ NumberFieldEmbeddings_1.ThetaValueCompatibility b (δ : K) A.to_abelian_variety_2 :=
  EffectiveFaltings_4.double_mem_iff_local_condition (A := EffectiveFaltings_4.to_abelian_variety_1 A.to_abelian_variety_2)

theorem box_cone_iff_affine_ratio_cover {o Z} : A.BoxCone o Z ↔ ∃ c : NumberFieldEmbeddings_1.AffineRatioCover A.X (Fin m),
    c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A.to_abelian_variety_2).derivation_compatibility_of_realizations o ∧
      ∀ y, (∃ P : TranslatedThresholdFamily A.to_abelian_variety_2, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem nonempty_group_iso_of_isomorphic (h : Isomorphic_1 A.to_abelian_variety_2 B.to_abelian_variety_2) : Nonempty (A.toGrp ≅ B.toGrp) :=
  EffectiveFaltings_4.nonempty_group_iso_of_isomorphic (A := EffectiveFaltings_4.to_abelian_variety_1 A.to_abelian_variety_2) (B := EffectiveFaltings_4.to_abelian_variety_1 B.to_abelian_variety_2) h

theorem isomorphic_of_box_cone {o} {Z : Set (Fin m → _)} (h : A.BoxCone o Z) (h' : B.BoxCone o Z) :
    Isomorphic_1 A.to_abelian_variety_2 B.to_abelian_variety_2 :=
  have ⟨c, o₁, h⟩ := box_cone_iff_affine_ratio_cover.1 h
  have ⟨c', o₂, h'⟩ := box_cone_iff_affine_ratio_cover.1 h'
  affine_cover_comparison c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem relative_dimension_eq_of_iso (f : A.toGrp ≅ B.toGrp) : A.relative_dimension_eq_one = B.relative_dimension_eq_one := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold AbelianVariety_1.relative_dimension_eq_one
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem derivative_bound_of_iso (f : A.toGrp ≅ B.toGrp) {w} (h : A.iterated_derivative_bound w) : B.iterated_derivative_bound w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem CompatiblePolynomialPresentation.compatible_presentation_of_map {X : Type} {v : X → Algebraic_1} {x : Sea_100 X}
    (h : NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (x.1.map v, x.2.map (·.map (Prod.map v id))) A.to_abelian_variety_2) : CompatiblePolynomialPresentation v x A :=
  box_cone_iff_affine_ratio_cover.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem exists_theta_compatible_abelian_variety [NumberField K] {X : Type} {v : X → Algebraic_1} {l : Sea_100 X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : Abe_100 K, NumberFieldEmbeddings_1.ThetaValueCompatibility b (δ : K) A ∧ CompatiblePolynomialPresentation v x (to_abelian_variety_1 A))
    (complete : ∀ A : Abe_100 K, NumberFieldEmbeddings_1.ThetaValueCompatibility b (δ : K) A → ∃ x, l x ∧ CompatiblePolynomialPresentation v x (to_abelian_variety_1 A)) :
    (∀ x, l x → ∃ A : AbelianVariety_1 K, CompatiblePolynomialPresentation v x A) ∧
      ∀ A : AbelianVariety_1 K, A.ThetaValueCompatibility b δ ↔ ∃ x, l x ∧ CompatiblePolynomialPresentation v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (double_mem_iff_local_condition.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := nonempty_group_iso_of_isomorphic (isomorphic_of_box_cone q p)
  replace k := (double_mem_iff_local_condition (A := to_abelian_variety_1 B)).2 k
  exact ⟨relative_dimension_eq_of_iso f ▸ k.1, fun w hw => derivative_bound_of_iso f (k.2 w hw)⟩

theorem differential_membership_iff : CMFieldProperties_1 := by
  obtain ⟨h₁, -, h₂⟩ := EffectiveFaltings_4.differential_membership_iff
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (EffectiveFaltings_4.to_abelian_variety_1 A.to_abelian_variety_2)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => nonempty_group_iso_of_isomorphic (isomorphic_of_box_cone h h'),
      fun b δ f k => ⟨relative_dimension_eq_of_iso f ▸ k.1, fun w hw => derivative_bound_of_iso f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, to_abelian_variety_1 A.to_abelian_variety_2, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := number_field_specialization_holds_1 _ g.succ_ne_zero
    exact ⟨K, ‹_›, to_abelian_variety_1 A, d, w, mt period_cover_representation.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, to_abelian_variety_1 A.to_abelian_variety_2, h⟩

theorem exists_integral_abelian_variety_output {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (ExplicitConstantsForm_1 n))} (h : ∀ (K : Equ_100) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, integral_structure_matrices β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : Abe_100 K, NumberFieldEmbeddings_1.ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
        ∀ A : Abe_100 K, NumberFieldEmbeddings_1.ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ out, NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) :
    is_valid_search_procedure Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic_1)) = basis_coordinates_to_algebraic β := funext fun v => by
    rw [basis_coordinates_to_algebraic, Basis.equivFun_symm_apply]
  have e₂ : basis_coordinates_to_algebraic β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, exists_theta_compatible_abelian_variety (fun x hx => (sound x hx).imp fun _ => And.imp_right .compatible_presentation_of_map)
    fun A k => (complete A k).imp fun _ => And.imp_right .compatible_presentation_of_map⟩

attribute [local irreducible] Computable denominator_number_field_valuation_condition.field_size_bound field_complexity_bound in
theorem integer_ring_of_bounds : integer_ring_condition := by
  refine ⟨differential_membership_iff, fun e C => ⟨fun h => ⟨fun K _ A => jet_compatibility_of_coefficient_bounds h K (shafarevich_finiteness_3.to_abelian_variety_1 A.to_abelian_variety_2),
    fun g d F _ _ A hg hd => (field_degree_condition_for_torsion_bound e C h g d).galois_matrix_factorization_bound F A.to_abelian_variety_2 hd hg, fun b n K _ d D => ?_,
    exists_integral_abelian_variety_output (integral_number_field_estimate e C h)⟩,
    fun he hC => ⟨computable_finite_bound he hC, computable_torsion_bound he hC, ?_⟩⟩⟩
  · have h := (bounded_field_complexity_of_integrality_bound e C h b n _ le_rfl).classes
    unfold exponent_threshold
    generalize denominator_number_field_valuation_condition.field_size_bound _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => EffectiveFaltings_4.exists_bounded_cover_list
      (r := fun A B : AbelianVariety_1 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.relative_dimension_eq_one = g ∧ A.ThetaValueCompatibility b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).to_abelian_variety_2) d D (fun i => (hf i).1) fun i => ((EffectiveFaltings_4.variety_bound_iff
          (A := EffectiveFaltings_4.to_abelian_variety_1 (f i).to_abelian_variety_2)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, nonempty_group_iso_of_isomorphic k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (computable_field_bound (computable_ring_bound he)
      (computable_finset_family he hC (computable_ring_bound he))).comp (.fst (α := ℕ) (β := ℕ))
    exact ind_102.val_166.mul (ind_102.val_166.add .fst (.const 1)) (computable_uniform_field_bound .fst (computable_field_complexity_bound .fst E .snd) .snd)

theorem ideal_condition_of_not_dvd {r : ℕ} (h : arithmetic_geometric_condition_1 (¬ · ∣ r)) : effective_faltings_condition_2 r := fun K _ A w hw good =>
  (PairedCoreHypotheses.nonempty_tagged_preservation w).elim fun E => (h K A.to_abelian_variety_2 w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [Isr_100] using (sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ r).2 d)) (period_cover_representation.1 good)).imp fun _ => and_assoc.2

theorem field_condition_of_integral_1 {L b} (h : bounded_field_list_1 L b) : bounded_algebraic_encoding L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : Abe_100 ℚ⟮α⟯} (k : NumberFieldEmbeddings_1.CompatiblePolynomialPresentation x A) : CompatiblePolynomialPresentation id x (to_abelian_variety_1 A) := .compatible_presentation_of_map (by simpa using k)
  refine and_assoc.1 ⟨exists_theta_compatible_abelian_variety (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.to_abelian_variety_2 B' (p'.the_101 (isomorphic_of_box_cone p (code p'))) q' (isomorphic_of_box_cone q (code q'))

end ArithmeticLattices
