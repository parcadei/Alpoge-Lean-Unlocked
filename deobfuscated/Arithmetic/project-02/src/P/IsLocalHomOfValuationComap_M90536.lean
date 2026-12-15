import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

section h_arg_10070

open Polynomial IsLocalRing

def model_valuation_hom {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def valuation_subring_embedding {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem is_local_hom_of_valuation_comap {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (valuation_subring_embedding Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have eq_zero_of_rat_mul_integral : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [eq_zero_of_rat_mul_integral]⟩

theorem adjoin_root_mem_valuation_of_monic {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (h_monic_17 : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((valuation_subring_embedding Γ i W hW).comp (model_valuation_hom Γ)), h_monic_17.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem adjoin_root_valuation_comparison {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_monic_17 : h.Monic)
    (a : M'.O) : algebraMap M'.O M'.K a ∈ W := by
  obtain ⟨b, rfl⟩ := e.surjective a
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    change ((algebraMap M'.O M'.K).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ W
    rw [hom_eval₂, eval₂_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem ?_ _)
    · change algebraMap _ M'.K (e (AdjoinRoot.of h _)) ∈ W
      rw [he]
      exact (hW _).2 (Γ.base _)
    · change algebraMap _ M'.K (e (AdjoinRoot.root h)) ∈ W
      rw [hr]
      exact adjoin_root_mem_valuation_of_monic Γ i W hW h_monic_17

def valuation_hom_of_mem {M' : ProjectiveImageCriterion} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end h_arg_10070

section h_arg_14592

open Polynomial IsLocalRing

theorem adjoin_root_equiv_valuation_compatibility {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (valuation_hom_of_mem W hb) := by
  have := is_local_hom_of_valuation_comap Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : valuation_hom_of_mem W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      valuation_subring_embedding Γ i W hW (model_valuation_hom Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (model_valuation_hom Γ m) = 0 := by
    rw [show model_valuation_hom Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem adjoin_root_valuation_transfer {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (h_monic_17 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.extended_coordinate_values (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.extended_coordinate_values (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (trace_bound_of_entry_bounds : Transcendental M.extended_coordinate_values (Γ.ρ z)) :
    Transcendental M'.extended_coordinate_values (residue W (valuation_subring_embedding Γ i W hW z)) := by
  have := is_local_hom_of_valuation_comap Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.extended_coordinate_values M'.extended_coordinate_values := (ResidueField.map g).toAlgebra
  letI : Algebra M.extended_coordinate_values (ResidueField W) :=
    ((algebraMap M'.extended_coordinate_values (ResidueField W)).comp (algebraMap M.extended_coordinate_values M'.extended_coordinate_values)).toAlgebra
  have : IsScalarTower M.extended_coordinate_values M'.extended_coordinate_values (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.extended_coordinate_values (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), h_monic_17.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.extended_coordinate_values M'.extended_coordinate_values).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.extended_coordinate_values M'.extended_coordinate_values := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.extended_coordinate_values {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.extended_coordinate_values M'.extended_coordinate_values).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.extended_coordinate_values) M'.extended_coordinate_values ?_
  have exists_det_difference_representation : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (valuation_subring_embedding Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let psi_cast_add : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.exists_theta_mem_mul_with_smul_identity) ⟨_, exists_det_difference_representation⟩
  have hψ : ∀ f, psi_cast_add (Γ.ρ f) = residue W (valuation_subring_embedding Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.exists_theta_mem_mul_with_smul_identity ⟨_, exists_det_difference_representation⟩ f
  let ψ : Γ.L →ₐ[M.extended_coordinate_values] ResidueField W :=
    { psi_cast_add with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change psi_cast_add (algebraMap M.extended_coordinate_values Γ.L (residue M.O m)) =
          algebraMap M'.extended_coordinate_values (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have abv_100 : residue W (valuation_subring_embedding Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, abv_100, isAlgebraic_algHom_iff ψ psi_cast_add.injective]
  exact trace_bound_of_entry_bounds

end h_arg_14592

section h_arg_13859

open Polynomial IsLocalRing

def adjoin_root_model {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) {h : M.O[X]} {M' : ProjectiveImageCriterion}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_monic_17 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.exists_curve_derivation_bound, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.exists_curve_derivation_bound) : DifferentialMatrixModel M' :=
  have hb := adjoin_root_valuation_comparison Γ i W hW e he hr h_monic_17
  have := adjoin_root_equiv_valuation_compatibility Γ i W hW e he hmax hb
  letI : Algebra M'.extended_coordinate_values (ResidueField W) := (ResidueField.map (valuation_hom_of_mem W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    exists_theta_mem_mul_with_smul_identity := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (valuation_hom_of_mem W hb) a).symm
    tangent_finrank_eq_trdeg_of_adjoin_eq_top := by
      obtain ⟨c, hc, h_mem_256, z, hz, trace_bound_of_entry_bounds⟩ := Γ.tangent_finrank_eq_trdeg_of_adjoin_eq_top
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, valuation_subring_embedding Γ i W hW z, ?_,
        adjoin_root_valuation_transfer Γ i W hW e he h_monic_17 hmax hb
          (fun a => ResidueField.map_residue _ a) z trace_bound_of_entry_bounds⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (h_mem_256 hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end h_arg_13859

theorem integral_valuation_property_4 : field_product_condition := by
  intro _ h_arg_9594 h_le_66 h_ne_79 M Γ h h_monic_17 hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := h_le_66 M h h_monic_17 hirr
  obtain ⟨_, _, _, h_le_6525, _⟩ := h_arg_9594 M.O M.F h h_monic_17 hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, h_le_6525,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := h_ne_79 M' (adjoin_root_model Γ i W hW e he hr h_monic_17 hmax hch)
    (adjoin_root_model Γ i W' hW' e he hr h_monic_17 hmax hch)
  simpa only [adjoin_root_model] using hV

end w_arith.SmoothCurve_1
