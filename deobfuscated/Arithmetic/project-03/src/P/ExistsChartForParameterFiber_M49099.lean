import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace has_valuation_center

open CategoryTheory Limits AlgebraicGeometry

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def polynomial_direction_condition_1 (R : Subalgebra O K) (S : Subalgebra F K) : Prop :=
  R ≤ S.restrictScalars O ∧ ∀ x ∈ S, ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ R

def exists_adjoin_lift {R : Subalgebra O K} {S : Subalgebra F K} (h : polynomial_direction_condition_1 R S) : R →+* S :=
  (Subalgebra.inclusion h.1).toRingHom

theorem is_localization_of_adjoin_lift {R : Subalgebra O K} {S : Subalgebra F K} (h : polynomial_direction_condition_1 R S) :
    @IsLocalization R _ (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S _
      (exists_adjoin_lift h).toAlgebra := by
  let _ : Algebra R S := (exists_adjoin_lift h).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, c, hc, rfl⟩
    have hc0 : (c : F) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0)
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K (c : F)⁻¹, S.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change algebraMap O K c * algebraMap F K (c : F)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply O F K, ← map_mul]
    change algebraMap F K ((c : F) * (c : F)⁻¹) = 1
    rw [mul_inv_cancel₀ hc0, map_one]
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2 z z.2
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : K) * algebraMap O K c = algebraMap O K c * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : S => (z : K)) hxy
    rw [Subtype.ext this]

theorem tower_1 {R : Subalgebra O K} {S : Subalgebra F K} (h : polynomial_direction_condition_1 R S) :
    @IsScalarTower R S K (exists_adjoin_lift h).toAlgebra.toSMul _ _ :=
  let _ : Algebra R S := (exists_adjoin_lift h).toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem spec_lift_square {R : Subalgebra O K} {S : Subalgebra F K} (h : polynomial_direction_condition_1 R S) :
    IsPullback (spec (exists_adjoin_lift h)) (spec (algebraMap F S)) (spec (algebraMap O R))
      (spec O.subtype) := by
  let _ : Algebra R S := (exists_adjoin_lift h).toAlgebra
  have : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := is_localization_of_adjoin_lift h
  have : Algebra.IsPushout O R F S :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors O) F R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O R F S)



theorem polynomial_direction_adjoin (ψ : K) : polynomial_direction_condition_1 (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := by
  refine ⟨Algebra.adjoin_le (by
    rw [Set.singleton_subset_iff, Subalgebra.coe_restrictScalars]
    exact Algebra.subset_adjoin (Set.mem_singleton ψ)), ?_⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap f =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) f
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    have : algebraMap O K b * algebraMap F K f = algebraMap O K a := by
      rw [IsScalarTower.algebraMap_apply O F K, IsScalarTower.algebraMap_apply O F K a, ← map_mul,
        mul_comm, hab]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x + y) =
        algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ d) hcx)
      (mul_mem (Subalgebra.algebraMap_mem _ c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x * y) = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem algebraic_over_adjoin {R : Type} [CommRing R] [Algebra R K] (ψ x : K) :
    x ∈ exists_seq_lift_with_algebraic_extension R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) x := by
  rw [exists_seq_lift_with_algebraic_extension, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem spec_field_generation (ψ : K) : polynomial_direction_condition_1 (exists_seq_lift_with_algebraic_extension O ψ) (exists_seq_lift_with_algebraic_extension F ψ) := by
  have hs := polynomial_direction_adjoin (O := O) ψ
  let _ : Algebra (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := (exists_adjoin_lift hs).toAlgebra
  have := tower_1 hs
  have := is_localization_of_adjoin_lift hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [algebraic_over_adjoin] at hx
    change x ∈ exists_seq_lift_with_algebraic_extension F ψ
    rw [algebraic_over_adjoin]
    exact hx.tower_top
  · rw [algebraic_over_adjoin] at hx
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Algebra.algebraMapSubmonoid (Algebra.adjoin O {ψ}) (nonZeroDivisors O)) x hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    rw [algebraic_over_adjoin, IsScalarTower.algebraMap_apply O (Algebra.adjoin O {ψ}) K]
    exact hm

theorem adjoin_inverse_sup_condition (hA : polynomial_aux_type) (φ : K) (hφ : φ ≠ 0) :
    polynomial_direction_condition_1 (exists_seq_lift_with_algebraic_extension O φ ⊔ exists_seq_lift_with_algebraic_extension O φ⁻¹) (exists_seq_lift_with_algebraic_extension F φ ⊔ exists_seq_lift_with_algebraic_extension F φ⁻¹) := by
  have hO := (hA O K φ hφ).1
  have hF := (hA F K φ hφ).1
  have hs := spec_field_generation (O := O) φ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hO x).1 hx
    exact (hF x).2 ⟨n, hs.1 hn⟩
  · obtain ⟨n, hn⟩ := (hF x).1 hx
    obtain ⟨c, hc, hcx⟩ := hs.2 _ hn
    refine ⟨c, hc, (hO _).2 ⟨n, ?_⟩⟩
    rwa [mul_left_comm]



theorem spec_map_comp_assoc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, CommRingCat.ofHom_comp]

theorem spec_sup_inclusion {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₁) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [spec_map_comp_assoc]; rfl

theorem spec_sup_right_inclusion {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₂) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [spec_map_comp_assoc]; rfl

theorem spec_sup_inclusion_left {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₁ : polynomial_direction_condition_1 R₁ S₁)
    (hW : polynomial_direction_condition_1 (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫ spec (exists_adjoin_lift h₁) =
      spec (exists_adjoin_lift hW) ≫
        spec (Subalgebra.inclusion (le_sup_left (a := R₁) (b := R₂))).toRingHom := by
  rw [spec_map_comp_assoc, spec_map_comp_assoc]; rfl

theorem spec_sup_inclusion_right {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₂ : polynomial_direction_condition_1 R₂ S₂)
    (hW : polynomial_direction_condition_1 (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫ spec (exists_adjoin_lift h₂) =
      spec (exists_adjoin_lift hW) ≫
        spec (Subalgebra.inclusion (le_sup_right (a := R₁) (b := R₂))).toRingHom := by
  rw [spec_map_comp_assoc, spec_map_comp_assoc]; rfl

theorem exists_chart_for_parameter_fiber {X : Scheme.{0}} (t : X ⟶ Spec (.of O)) {R : Subalgebra O K} {S : Subalgebra F K}
    (h : polynomial_direction_condition_1 R S) (c : Spec (.of R) ⟶ X) (hc : c ≫ t = spec (algebraMap O R)) :
    ∃ c' : Spec (.of S) ⟶ pullback t (spec O.subtype),
      IsPullback c' (spec (exists_adjoin_lift h)) (pullback.fst _ _) c ∧
        c' ≫ pullback.snd _ _ = spec (algebraMap F S) := by
  have hp := spec_lift_square h
  refine ⟨pullback.lift (spec (exists_adjoin_lift h) ≫ c) (spec (algebraMap F S))
    (by rw [Category.assoc, hc]; exact hp.w), ?_, pullback.lift_snd _ _ _⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := t) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback t _).flip
  rw [pullback.lift_snd, hc]
  exact hp.flip

theorem prime_specialization_of_uniformizer (hA : polynomial_aux_type) (φ : K) (G : ReciprocalAffineCharts O φ) (hφ : φ ≠ 0) :
    ∃ (G' : ReciprocalAffineCharts F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype) := by
  have coordinate_row_pairing := spec_field_generation (O := O) φ
  have bilinear_mem_shifted_stage := spec_field_generation (O := O) φ⁻¹
  have sigma_mem_subring := adjoin_inverse_sup_condition (O := O) hA φ hφ
  obtain ⟨a', ha, ha'⟩ := exists_chart_for_parameter_fiber G.t coordinate_row_pairing G.a G.reduced_period_matrix_estimate
  obtain ⟨b', hb, hb'⟩ := exists_chart_for_parameter_fiber G.t bilinear_mem_shifted_stage G.b G.inr_desc_1
  have ad_mul_vec_decomposition := spec_lift_square sigma_mem_subring
  have h_loc_7210 := IsPullback.of_right (h₁₂ := spec (algebraMap F (exists_seq_lift_with_algebraic_extension F φ)))
    (h₂₂ := spec (algebraMap O (exists_seq_lift_with_algebraic_extension O φ)))
    (by rw [spec_sup_inclusion, spec_sup_inclusion]; exact ad_mul_vec_decomposition.flip) (spec_sup_inclusion_left coordinate_row_pairing sigma_mem_subring) (spec_lift_square coordinate_row_pairing).flip
  have mem_of_coordinate_extension := h_loc_7210.paste_vert G.meet
  have hw : spec (Subalgebra.inclusion
        (le_sup_right (a := exists_seq_lift_with_algebraic_extension F φ) (b := exists_seq_lift_with_algebraic_extension F φ⁻¹))).toRingHom ≫ b' =
      spec (Subalgebra.inclusion
        (le_sup_left (a := exists_seq_lift_with_algebraic_extension F φ) (b := exists_seq_lift_with_algebraic_extension F φ⁻¹))).toRingHom ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, ha.w, ← Category.assoc, ← Category.assoc,
        spec_sup_inclusion_left coordinate_row_pairing sigma_mem_subring, spec_sup_inclusion_right bilinear_mem_shifted_stage sigma_mem_subring, Category.assoc, Category.assoc, G.meet.w]
    · rw [Category.assoc, Category.assoc, hb', ha', spec_sup_inclusion, spec_sup_right_inclusion]
  have top := IsPullback.of_right (h₁₂ := spec (exists_adjoin_lift bilinear_mem_shifted_stage)) (h₂₂ := pullback.fst G.t (spec O.subtype))
    (by rw [spec_sup_inclusion_right bilinear_mem_shifted_stage sigma_mem_subring, ha.w]; exact mem_of_coordinate_extension.flip) hw hb.flip
  refine ⟨⟨pullback G.t (spec O.subtype), pullback.snd _ _, a', b',
    MorphismProperty.of_isPullback ha.flip G.first_chart_condition,
    MorphismProperty.of_isPullback hb.flip G.second_chart_condition,
    ?_, ha', hb', top.flip⟩, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : pullback.fst G.t (spec O.subtype) x ∈ Set.range G.a ∪ Set.range G.b := by
    rw [G.cover]; trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback ha x y hy.symm
    exact Or.inl ⟨p, hp⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hb x y hy.symm
    exact Or.inr ⟨p, hp⟩

end has_valuation_center

theorem scheme_valuation_property : field_descent_condition_1 := by
  intro hA F K _ _ _ O φ G hφ
  exact has_valuation_center.prime_specialization_of_uniformizer hA φ G hφ

end w_arith.SmoothCurve_1
