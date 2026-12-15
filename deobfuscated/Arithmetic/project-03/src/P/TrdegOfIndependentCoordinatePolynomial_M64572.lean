import P.MapAevalEqZeroOfKerLe_M94108
import P.ExistsMapOfAevalEqZeroIff_M18824

namespace int_106.GeometricLimits

open CategoryTheory AlgebraicGeometry MonObj EffectiveFaltings_1 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev scheme_over_field : Over (Spec (.of F)) := Over.mk (map_aeval_eq_zero_of_ker_le (algebraMap F R))

noncomputable def trdeg_of_independent_coordinate_polynomials (φ : R →ₐ[F] S) : scheme_over_field F S ⟶ scheme_over_field F R :=
  Over.homMk (map_aeval_eq_zero_of_ker_le φ.toRingHom) ((chart_comp _ _).symm.trans (congrArg map_aeval_eq_zero_of_ker_le φ.comp_algebraMap))

theorem computable_valuation_bound (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : trdeg_of_independent_coordinate_polynomials (ψ.comp φ) = trdeg_of_independent_coordinate_polynomials ψ ≫ trdeg_of_independent_coordinate_polynomials φ :=
  Over.OverMorphism.ext (chart_comp φ.toRingHom ψ.toRingHom)

noncomputable abbrev affine_lie_morphism_of_torsion_fixed (h : scheme_over_field F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_residue_field_algebra (θ : scheme_over_field F R ⟶ X) {P : scheme_over_field F S ⟶ X} {z : R →+* S} (h : affine_lie_morphism_of_torsion_fixed P = map_aeval_eq_zero_of_ker_le z ≫ affine_lie_morphism_of_torsion_fixed θ) :
    ∃ w : R →ₐ[F] S, P = trdeg_of_independent_coordinate_polynomials w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : affine_lie_morphism_of_torsion_fixed θ ≫ X.hom = map_aeval_eq_zero_of_ker_le (algebraMap F R) := Over.w θ
  have h1 : map_aeval_eq_zero_of_ker_le (z.comp (algebraMap F R)) = map_aeval_eq_zero_of_ker_le (algebraMap F S) := by
    rw [chart_comp, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (linearized_chart_injective h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem exists_valuation_factorization {Ω : Type} [Field Ω] [Algebra F Ω] (P : scheme_over_field F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : scheme_over_field F R ⟶ X) (_ : IsOpenImmersion (affine_lie_morphism_of_torsion_fixed θ))
      (w : R →ₐ[F] Ω), P = trdeg_of_independent_coordinate_polynomials w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := affine_lie_morphism_of_torsion_fixed P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := exists_bounded_germ_functional (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := evaluation_chart_integrability (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_residue_field_algebra (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem exists_column_choice_for_det_product (θ : scheme_over_field F R ⟶ X) [IsOpenImmersion (affine_lie_morphism_of_torsion_fixed θ)] (h : scheme_over_field F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : map_aeval_eq_zero_of_ker_le z₀ ≫ affine_lie_morphism_of_torsion_fixed h = map_aeval_eq_zero_of_ker_le w₀ ≫ affine_lie_morphism_of_torsion_fixed θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, trdeg_of_independent_coordinate_polynomials z ≫ h = trdeg_of_independent_coordinate_polynomials w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := exists_basic_open_subset_2 ((affine_lie_morphism_of_torsion_fixed θ).isOpenEmbedding.isOpen_range.preimage (affine_lie_morphism_of_torsion_fixed h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := localization_relation_of_weighted_sum_eq_zero (affine_lie_morphism_of_torsion_fixed θ) (affine_lie_morphism_of_torsion_fixed h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [linearized_chart_injective_1 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, abv_100, h7⟩ := exists_residue_field_algebra θ (P := trdeg_of_independent_coordinate_polynomials z ≫ h) h4
    exact ⟨u, abv_100, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (scheme_over_field F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : scheme_over_field F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => trdeg_of_independent_coordinate_polynomials w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem continuous_scheme_point_map (h : scheme_over_field F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => trdeg_of_independent_coordinate_polynomials w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem continuous_of_continuous_comap {Z : Type} [TopologicalSpace Z] {c : (scheme_over_field F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : scheme_over_field F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (trdeg_of_independent_coordinate_polynomials w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem continuous_postcomp_scheme_morphism (φ : X ⟶ Y) : Continuous fun P : scheme_over_field F ℂ ⟶ X => P ≫ φ :=
  continuous_of_continuous_comap fun _ _ _ h => by simpa only [Category.assoc] using continuous_scheme_point_map (h ≫ φ)

theorem open_embedding_of_complex_points (θ : scheme_over_field F R ⟶ X) [IsOpenImmersion (affine_lie_morphism_of_torsion_fixed θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => trdeg_of_independent_coordinate_polynomials w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => trdeg_of_independent_coordinate_polynomials w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (linearized_chart_injective_1 (affine_lie_morphism_of_torsion_fixed θ) (congrArg affine_lie_morphism_of_torsion_fixed e))
  refine .of_continuous_injective_isOpenMap (continuous_scheme_point_map θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := exists_column_choice_for_det_product θ h (congrArg affine_lie_morphism_of_torsion_fixed e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (continuous_algebra_hom_eval f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff_rel_sum_tendsto_zero.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((continuous_algebra_hom_eval (g a)).tendsto z₀).div (((continuous_algebra_hom_eval f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z abv_100 h7
  exact ⟨W z, h7, (h2 z abv_100).symm⟩

theorem tensor_product_point_formula [MonObj X] (θ : scheme_over_field F R ⟶ X) (κ : scheme_over_field F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (trdeg_of_independent_coordinate_polynomials u ≫ θ) * (trdeg_of_independent_coordinate_polynomials w ≫ κ) =
      trdeg_of_independent_coordinate_polynomials (productMap u w) ≫ ((trdeg_of_independent_coordinate_polynomials includeLeft ≫ θ) * (trdeg_of_independent_coordinate_polynomials includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← computable_valuation_bound, ← computable_valuation_bound,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem continuous_product_map_1 : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  exists_map_of_aeval_eq_zero_iff.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((continuous_algebra_hom_eval a).comp continuous_fst).mul ((continuous_algebra_hom_eval b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (scheme_over_field F ℂ ⟶ X) where
  continuous_inv := continuous_postcomp_scheme_morphism _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := exists_valuation_factorization P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := exists_valuation_factorization Q
    refine (((open_embedding_of_complex_points θ).prodMap (open_embedding_of_complex_points κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((continuous_scheme_point_map _).comp continuous_product_map_1).congr fun x => (tensor_product_point_formula θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def exists_congruent_lift_of_small_coordinates : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def norm_sq_mul_pow_le_sum_of_squares : ValuationSubring E where
  carrier := {x | ∃ a C, x = exists_congruent_lift_of_small_coordinates 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, exists_congruent_lift_of_small_coordinates 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem exists_endomorphism_eventually_congruent (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_iff_rel_sum_tendsto_zero.2 ho⟩

end

theorem exists_finite_valuation_cover [IsProper X.hom] : CompactSpace (scheme_over_field F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := exists_affine_ratio_cover X.hom
  let θ : ∀ j, scheme_over_field F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (affine_lie_morphism_of_torsion_fixed (θ j)) := fun j => (C j).scalar_eq_zero_of_tangent_relation
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = trdeg_of_independent_coordinate_polynomials w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (affine_lie_morphism_of_torsion_fixed P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := evaluation_chart_integrability _ _ hj
      exact ⟨j, (exists_residue_field_algebra (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : scheme_over_field F ℂ ⟶ X) (h : ∃ w, P = trdeg_of_independent_coordinate_polynomials w ≫ θ j) => h
  let z := (exists_congruent_lift_of_small_coordinates 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = exists_congruent_lift_of_small_coordinates 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := exists_common_number_field X.hom (norm_sq_mul_pow_le_sum_of_squares 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (map_aeval_eq_zero_of_ker_le z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← chart_comp]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (norm_sq_mul_pow_le_sum_of_squares 𝒰)))
  obtain ⟨u, rfl⟩ := evaluation_chart_integrability _ _ hk
  rw [← Category.assoc, ← chart_comp] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := exists_column_choice_for_det_product (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := exists_endomorphism_eventually_congruent 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : exists_congruent_lift_of_small_coordinates 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 projection_eq_of_bracket_eq_zero
    rwa [v2 _ p1, ← projection_eq_of_bracket_eq_zero, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((continuous_scheme_point_map (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end int_106.GeometricLimits
