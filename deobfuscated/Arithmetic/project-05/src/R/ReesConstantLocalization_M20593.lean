import Mathlib
import R.ReesDegreeOneMem_M25636

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

universe u

variable {R : Type u} [CommRing R]

private theorem rees_degree_one_coe (I : Ideal R) (a : ↥I) :
    ((rees_degree_one I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [coe_rees_degree_one, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem localization_mk_eq_zero {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def ideal_scheme (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (rees_graded_piece I)

theorem blowup_eq_proj_rees (I : Ideal R) :
    ideal_scheme I = AlgebraicGeometry.Proj (rees_graded_piece I) := rfl

namespace SchemeBlowup

noncomputable def ideal_scheme_morphism (I : Ideal R) :
    ideal_scheme I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (rees_graded_piece I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((rees_degree_zero_equiv I : R ≃+* ↥(rees_graded_piece I 0)) : R →+* ↥(rees_graded_piece I 0)))

theorem blowup_morphism_eq_proj_comp (I : Ideal R) :
    ideal_scheme_morphism I =
      AlgebraicGeometry.Proj.toSpecZero (rees_graded_piece I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((rees_degree_zero_equiv I : R ≃+* ↥(rees_graded_piece I 0)) : R →+* ↥(rees_graded_piece I 0))) := rfl

end SchemeBlowup

noncomputable def blowup_chart_morphism (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a))) ⟶
      ideal_scheme I :=
  AlgebraicGeometry.Proj.awayι (rees_graded_piece I) (rees_degree_one I a) (rees_degree_one_mem I a)
    Nat.one_pos

theorem blowup_chart_eq_away (I : Ideal R) (a : ↥I) :
    blowup_chart_morphism I a =
      AlgebraicGeometry.Proj.awayι (rees_graded_piece I) (rees_degree_one I a) (rees_degree_one_mem I a)
        Nat.one_pos := rfl

instance is_open_immersion_blowup_chart (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (blowup_chart_morphism I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (rees_graded_piece I) (rees_degree_one I a) (rees_degree_one_mem I a)
      Nat.one_pos))

theorem blowup_chart_opens_range (I : Ideal R) (a : ↥I) :
    (blowup_chart_morphism I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (rees_graded_piece I) (rees_degree_one I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem rees_basic_opens_cover (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (rees_graded_piece I) (rees_degree_one I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact rees_irrelevant_le_span_degree_one I

private theorem exists_blowup_chart (I : Ideal R) (x : ↥(ideal_scheme I)) :
    ∃ a : ↥I, x ∈ Set.range (blowup_chart_morphism I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (rees_graded_piece I) (rees_degree_one I a) :
          (AlgebraicGeometry.Proj (rees_graded_piece I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (rees_graded_piece I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, rees_basic_opens_cover]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (rees_graded_piece I) (rees_degree_one I a) :
          (AlgebraicGeometry.Proj (rees_graded_piece I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (rees_graded_piece I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (blowup_chart_morphism I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (rees_graded_piece I) (rees_degree_one I a) :
          (AlgebraicGeometry.Proj (rees_graded_piece I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (rees_graded_piece I))) :=
    congrArg (fun U : (ideal_scheme I).Opens => (U : Set ↥(ideal_scheme I)))
      (blowup_chart_opens_range I a)
  rw [hs]
  exact ha

noncomputable def blowup_affine_open_cover (I : Ideal R) : (ideal_scheme I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a))
  f a := blowup_chart_morphism I a
  idx x := (exists_blowup_chart I x).choose
  covers x := (exists_blowup_chart I x).choose_spec
  map_prop a := is_open_immersion_blowup_chart I a

noncomputable def blowup_chart_map (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a) :=
  (HomogeneousLocalization.fromZeroRingHom (rees_graded_piece I)
      (Submonoid.powers (rees_degree_one I a))).comp
    ((rees_degree_zero_equiv I : R ≃+* ↥(rees_graded_piece I 0)) : R →+* ↥(rees_graded_piece I 0))

theorem rees_localization_membership (I : Ideal R) (a : ↥I) (r : R) :
    blowup_chart_map I a r =
      HomogeneousLocalization.fromZeroRingHom (rees_graded_piece I) (Submonoid.powers (rees_degree_one I a))
        (rees_degree_zero_equiv I r) := rfl

private theorem rees_constant_localization (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (blowup_chart_map I a r) =
      Localization.mk ((rees_degree_zero_equiv I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (rees_degree_one I a))) := rfl

noncomputable instance SchemeBlowup.algebra_rees_chart (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :=
  RingHom.toAlgebra (blowup_chart_map I a)

theorem blowup_chart_algebra_map (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
        (SchemeBlowup.algebra_rees_chart I a) =
      blowup_chart_map I a := rfl

theorem chart_algebra_map_apply (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
        (SchemeBlowup.algebra_rees_chart I a) r =
      blowup_chart_map I a r := rfl

theorem rees_chart_localization (I : Ideal R) (a : ↥I) :
    blowup_chart_morphism I a ≫ SchemeBlowup.ideal_scheme_morphism I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
            (SchemeBlowup.algebra_rees_chart I a))) := by
  show AlgebraicGeometry.Proj.awayι (rees_graded_piece I) (rees_degree_one I a) (rees_degree_one_mem I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (rees_graded_piece I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((rees_degree_zero_equiv I : R ≃+* ↥(rees_graded_piece I 0)) : R →+* ↥(rees_graded_piece I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
            (SchemeBlowup.algebra_rees_chart I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem rees_generator_mem_degree_one (I : Ideal R) (a : ↥I) :
    rees_degree_one I a ^ 1 ∈ rees_graded_piece I 1 := by
  rw [pow_one]
  exact rees_degree_one_mem I a

private theorem rees_generator_mem_powers (I : Ideal R) (a : ↥I) :
    rees_degree_one I a ^ 1 ∈ Submonoid.powers (rees_degree_one I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def homogeneous_fraction (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨rees_degree_one I b, rees_degree_one_mem I b⟩
      den := ⟨rees_degree_one I a ^ 1, rees_generator_mem_degree_one I a⟩
      den_mem := rees_generator_mem_powers I a }

theorem homogeneous_fraction_eq_mk (I : Ideal R) (a b : ↥I) :
    homogeneous_fraction I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨rees_degree_one I b, rees_degree_one_mem I b⟩
          den := ⟨rees_degree_one I a ^ 1, rees_generator_mem_degree_one I a⟩
          den_mem := rees_generator_mem_powers I a } := rfl

theorem blowup_chart_map_eq_fraction_mul (I : Ideal R) (a b : ↥I) :
    blowup_chart_map I a (b : R) = homogeneous_fraction I a b * blowup_chart_map I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    rees_constant_localization, rees_constant_localization, homogeneous_fraction_eq_mk, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [rees_degree_one_coe, coe_rees_constant]
  ring

theorem chart_map_eq_algebra_map (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
        (SchemeBlowup.algebra_rees_chart I a) (b : R) =
      homogeneous_fraction I a b *
        @algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
          (SchemeBlowup.algebra_rees_chart I a) (a : R) :=
  blowup_chart_map_eq_fraction_mul I a b

theorem map_ideal_eq_span_chart_generator (I : Ideal R) (a : ↥I) :
    Ideal.map (blowup_chart_map I a) I = Ideal.span {blowup_chart_map I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨homogeneous_fraction I a ⟨x, hx⟩, (blowup_chart_map_eq_fraction_mul I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem map_ideal_chart_eq_span (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
          (SchemeBlowup.algebra_rees_chart I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
          (SchemeBlowup.algebra_rees_chart I a) (a : R)} :=
  map_ideal_eq_span_chart_generator I a

theorem blowup_chart_generator_regular (I : Ideal R) (a : ↥I) :
    blowup_chart_map I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a),
      blowup_chart_map I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (blowup_chart_map I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, rees_constant_localization,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      localization_mk_eq_zero] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, rees_degree_one I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : rees_degree_one I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [rees_degree_one_coe, coe_rees_constant] at h1
      push_cast [rees_degree_one_coe]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, localization_mk_eq_zero]
    exact ⟨⟨rees_degree_one I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (blowup_chart_map I a (a : R)) z).trans hz)⟩

theorem chart_generator_non_zero_divisor (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
        (SchemeBlowup.algebra_rees_chart I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :=
  blowup_chart_generator_regular I a

end SchemeGeometry_7
