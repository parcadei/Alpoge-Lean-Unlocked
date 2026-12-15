import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace intermediate_field_integer_property_3

section
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def exists_factor_cyclic_quotient (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem derivation_ratio_eq_shift (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    exists_factor_cyclic_quotient (K := K) d b s = exists_factor_cyclic_quotient d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold exists_factor_cyclic_quotient
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def ext (d : Derivation O B B) (x : K) : K :=
  exists_factor_cyclic_quotient d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem derivation_extension_div (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = exists_factor_cyclic_quotient d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact derivation_ratio_eq_shift d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem exists_valuation_extension_adjoin (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem ext_add (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := exists_valuation_extension_adjoin (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := exists_valuation_extension_adjoin (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, derivation_extension_div d _ _ (mul_ne_zero hs ht), derivation_extension_div d _ _ hs, derivation_extension_div d _ _ ht]
  unfold exists_factor_cyclic_quotient
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem ext_mul (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := exists_valuation_extension_adjoin (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := exists_valuation_extension_adjoin (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, derivation_extension_div d _ _ (mul_ne_zero hs ht), derivation_extension_div d _ _ hs, derivation_extension_div d _ _ ht]
  unfold exists_factor_cyclic_quotient
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem extension_of_matrix_hypotheses (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := derivation_extension_div (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold exists_factor_cyclic_quotient; simp

end

end intermediate_field_integer_property_3

namespace intermediate_field_integer_property_3

theorem deriv_mem_of_unit_mul {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have is_term_sum : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem is_term_sum (sub_mem h2 (mul_mem hf h1))

theorem scale_bound_cancel {L N : Type} [Field L] [AddCommGroup N] [Module L N] (DomainScaleBound : L → N)
    (hD : ∀ x y, DomainScaleBound (x * y) = x • DomainScaleBound y + y • DomainScaleBound x) (ω : N) (s f derivative_transformed_section transfer_definable_iff_from_distinguished_model h_arg_9781 : L) (hs : s ≠ 0)
    (h1 : DomainScaleBound (s * f) = h_arg_9781 • ω) (h2 : DomainScaleBound s = derivative_transformed_section • ω) (h3 : h_arg_9781 = s * transfer_definable_iff_from_distinguished_model + f * derivative_transformed_section) :
    DomainScaleBound f = transfer_definable_iff_from_distinguished_model • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem ext_algebra_map (M : ProjectiveImageCriterion) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have tan_101 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have h_loc_18040 : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact tan_101 ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, derivation_extension_div d _ _ h_loc_18040]; unfold exists_factor_cyclic_quotient; simp

def extend_derivation_fraction_field (M : ProjectiveImageCriterion) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := ext_add d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, ext_mul, ext_algebra_map]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := ext_algebra_map M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [ext_mul]; rfl

theorem ideal_height_bound_of_extension (M : ProjectiveImageCriterion) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (h_le_5717 : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ extend_derivation_fraction_field M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with h_arg_6372
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [h_arg_6372, ← map_inv₀]; exact hP _
  have submodule_independence : extend_derivation_fraction_field M B d (a • x) ∈ P := by
    have h : extend_derivation_fraction_field M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := extension_of_matrix_hypotheses d ⟨_, hx⟩
    rw [h]; exact h_le_5717 (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (h_le_5717 hx)
  · have e2 : extend_derivation_fraction_field M B d x = u⁻¹ * extend_derivation_fraction_field M B d (a • x) := by
      have h_le_4667 : extend_derivation_fraction_field M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_le_4667, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui submodule_independence

end intermediate_field_integer_property_3

theorem intermediate_field_integer_property_3 : ideal_bound_predicate := by
  intro h_iff_29 hCF hComp hCA h_loc_8050 M Γ z c hc h_mem_256 hz
  obtain ⟨h_loc_19293, h_loc_14058, het⟩ := M.atlas.exists_chart_for_parameter_fiber c hc
  have := h_loc_19293
  obtain ⟨d, exists_normalized_moment_derivative, h_loc_20489⟩ := hCF M.O c.1 ⟨c.2, h_loc_14058⟩ het
  set δ := intermediate_field_integer_property_3.extend_derivation_fraction_field M c.1 d with h_arg_13908
  have h_loc_22406 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    intermediate_field_integer_property_3.extension_of_matrix_hypotheses d ⟨x, hx⟩
  have h_mem_2537 : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [h_loc_22406 x hx]; exact (d _).2
  have h_loc_873 : δ z.1 = 1 := by rw [hz, h_loc_22406 _ h_loc_14058, exists_normalized_moment_derivative]; rfl
  have h_mem_1405 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have h_le_6544 : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (h_loc_20489 b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [h_loc_22406 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := intermediate_field_integer_property_3.exists_valuation_extension_adjoin (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine intermediate_field_integer_property_3.scale_bound_cancel (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (h_le_6544 s) ?_
    · rw [e]; exact h_le_6544 b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP h_le_5717 f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := h_iff_29 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.is_dedekind_domain
      hA.fraction
    have h_loc_6647 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (intermediate_field_integer_property_3.ideal_height_bound_of_extension M c.1 d P hP h_le_5717 x a ha hax).1
    obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := (hW P h_loc_6647).1 f hf
    obtain ⟨a, ha, is_unit_of_invertible_change⟩ := (hmem s).1 hs
    obtain ⟨a', ha', h_arg_13351⟩ := (hmem (s * f)).1 finite_place_sum_of_projective_image
    exact intermediate_field_integer_property_3.deriv_mem_of_unit_mul δ P f s hf wed_100 (intermediate_field_integer_property_3.ideal_height_bound_of_extension M c.1 d P hP h_le_5717 s a ha is_unit_of_invertible_change).2
      (intermediate_field_integer_property_3.ideal_height_bound_of_extension M c.1 d P hP h_le_5717 _ a' ha' h_arg_13351).2
  have hco_100 := ((h_loc_8050 M Γ).2.2.2.2 c hc h_mem_256).1
  have h_le_4700 : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := hco_100 f hf
    exact intermediate_field_integer_property_3.deriv_mem_of_unit_mul δ Γ.V f s hf wed_100 (h_mem_256 (h_mem_2537 s hs)) (h_mem_256 (h_mem_2537 _ finite_place_sum_of_projective_image))
  have h_lt_505 := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.exists_theta_mem_mul_with_smul_identity).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (h_loc_8050 M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (h_le_4700 _ hg))) hx1
  let h_loc_12823 : Γ.V → Γ.V := fun f => ⟨δ f.1, h_le_4700 f.1 f.2⟩
  have h_loc_18223 : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (h_loc_12823 f) = Γ.ρ (h_loc_12823 g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : h_loc_12823 f - h_loc_12823 g = ⟨δ (f - g).1, h_le_4700 _ (f - g).2⟩ := Subtype.ext (by simp [h_loc_12823, map_sub])
    rw [e, h_lt_505]; exact hlt _ (f - g).2 ((h_lt_505 _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (h_loc_12823 (Function.surjInv Γ.exists_theta_mem_mul_with_smul_identity y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (h_loc_12823 f) := fun f => h_loc_18223 _ _ (Function.surjInv_eq Γ.exists_theta_mem_mul_with_smul_identity _)
  have h_loc_14072 : ∀ f g, h_loc_12823 (f + g) = h_loc_12823 f + h_loc_12823 g := fun f g => Subtype.ext (by simp [h_loc_12823])
  have h_loc_9603 : ∀ f g, h_loc_12823 (f * g) = f * h_loc_12823 g + g * h_loc_12823 f := fun f g =>
    Subtype.ext (by simp [h_loc_12823, Derivation.leibniz])
  have h_loc_9552 : h_loc_12823 1 = 0 := Subtype.ext (by simp [h_loc_12823])
  have h_loc_12879 : ∀ a : M.O, h_loc_12823 ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [h_loc_12823, h_mem_1405])
  let inst_normalized_inverse_data_linear : Derivation M.extended_coordinate_values Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity x
        obtain ⟨g, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity y
        rw [← map_add, hr, hr, hr, h_loc_14072, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, h_loc_9603, h_loc_12879, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, h_loc_9552, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity x
        obtain ⟨g, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, h_loc_9603, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, h_mem_256 h_loc_14058⟩ := Subtype.ext hz
  have h_loc_23443 : inst_normalized_inverse_data_linear (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : h_loc_12823 z = 1 := Subtype.ext (by simp [h_loc_12823, h_loc_873])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := inst_normalized_inverse_data_linear.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, h_loc_23443] at e
    exact one_ne_zero e.symm
  have h_loc_12512 : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ ⟨x, h_mem_256 hx⟩) =
      Γ.ρ (h_loc_12823 ⟨x, h_mem_256 hx⟩) • KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, h_mem_256 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.extended_coordinate_values Γ.L).comp (algebraMap M.O M.extended_coordinate_values)).toAlgebra
    have : IsScalarTower M.O M.extended_coordinate_values Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.extended_coordinate_values c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.extended_coordinate_values c.1 Γ.L) (h_loc_20489 ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (h_loc_12823 ⟨x, h_mem_256 hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (h_loc_22406 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨h_loc_12823 f, rfl, ?_⟩
    obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := hco_100 f.1 f.2
    have hS : Γ.ρ ⟨s, h_mem_256 hs⟩ ≠ 0 := by rw [Ne, h_lt_505]; simp [wed_100]
    refine intermediate_field_integer_property_3.scale_bound_cancel (KaehlerDifferential.D M.extended_coordinate_values Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, h_mem_256 hs⟩) (Γ.ρ f) (Γ.ρ (h_loc_12823 ⟨s, h_mem_256 hs⟩))
      (Γ.ρ (h_loc_12823 f)) (Γ.ρ (h_loc_12823 ⟨s * f.1, h_mem_256 finite_place_sum_of_projective_image⟩)) hS ?_ (h_loc_12512 s hs) ?_
    · rw [← map_mul]; exact h_loc_12512 _ finite_place_sum_of_projective_image
    · rw [← map_mul, ← map_mul, ← map_add, ← h_loc_9603]; rfl
  exact ⟨δ, h_loc_873, hK, h3, h4, h5⟩

end w_arith.SmoothCurve_1
