import Mathlib
import R.CoordinateImageEqAlgebraMap_M14291
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.LocalizedDerivationApply_M49492
import R.HolomorphicSubalgebraIsDomain_M17710
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

namespace SchemeGeometry_7

noncomputable def selected_coordinate_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] (J : Finset (Fin m)) : Ideal S :=
  Ideal.span (coordinate_image_1 k m S '' (J : Set (Fin m)))

theorem coordinate_ideal_eq_span_1 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] (J : Finset (Fin m)) :
    selected_coordinate_ideal k m S J = Ideal.span (coordinate_image_1 k m S '' (J : Set (Fin m))) :=
  rfl

theorem coordinate_mem_coordinate_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] (J : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ J) : coordinate_image_1 k m S j ∈ selected_coordinate_ideal k m S J :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

theorem coordinate_ideal_le (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] (J : Finset (Fin m)) (I : Ideal S)
    (hI : ∀ j ∈ J, coordinate_image_1 k m S j ∈ I) : selected_coordinate_ideal k m S J ≤ I := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨j, hj, rfl⟩
  exact hI j (Finset.mem_coe.mp hj)

theorem map_coordinate_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] (J : Finset (Fin m)) :
    Ideal.map (algebraMap (polynomial_space_1 k m) S) (coordinate_ideal_of_finset k m J) =
      selected_coordinate_ideal k m S J := by
  rw [coordinate_ideal_eq_span_1, coordinate_ideal_eq_span, Ideal.map_span, Set.image_image]
  rfl

@[reducible] noncomputable def coordinate_quotient_algebra (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S] (J : Finset (Fin m)) :
    Algebra (MvPolynomial (ULift.{u} (Fin (m - J.card))) k) (S ⧸ selected_coordinate_ideal k m S J) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (selected_coordinate_ideal k m S J)).comp
      (algebraMap (polynomial_space_1 k m) S)).comp (remaining_coordinate_inclusion k m J).toRingHom)

private theorem etale_algebra_map (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S] :
    (algebraMap (polynomial_space_1 k m) S).Etale := by
  have hiff : (algebraMap (polynomial_space_1 k m) S).toAlgebra
      = (inferInstance : Algebra (polynomial_space_1 k m) S) :=
    Algebra.algebra_ext _ _ fun r => rfl
  show @Algebra.Etale _ _ _ _ (algebraMap (polynomial_space_1 k m) S).toAlgebra
  rw [hiff]
  infer_instance

theorem localized_coordinate_subset (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (blo_104 : ∀ j ∈ J, coordinate_image_1 k m S j ∈ q) :
    IsRegularLocalRing
      (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J)) := by
  classical
  have hIq : selected_coordinate_ideal k m S J ≤ q := coordinate_ideal_le k m S J q blo_104
  have hq' : (Ideal.map (Ideal.Quotient.mk (selected_coordinate_ideal k m S J)) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIq)
  let h_loc_19065 : Algebra (polynomial_space_1 k (m - J.card)) (S ⧸ selected_coordinate_ideal k m S J) :=
    coordinate_quotient_algebra k m S J
  have : Algebra.Etale (polynomial_space_1 k (m - J.card)) (S ⧸ selected_coordinate_ideal k m S J) :=
    coordinate_ideal_quotient_map k m J (algebraMap (polynomial_space_1 k m) S)
      (etale_algebra_map k m S) (selected_coordinate_ideal k m S J)
      (map_coordinate_ideal k m S J).symm
  have h2 : Submonoid.map (Ideal.Quotient.mk (selected_coordinate_ideal k m S J)) q.primeCompl
      = (Ideal.map (Ideal.Quotient.mk (selected_coordinate_ideal k m S J)) q).primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩ hcon
      refine hb ((Ideal.mem_quotient_iff_mem hIq).mp ?_)
      rw [hba]
      exact hcon
    · intro ha
      exact ⟨a, fun hq => ha ((Ideal.mem_quotient_iff_mem hIq).mpr hq), rfl⟩
  have hloc : IsLocalization
      (Submonoid.map (Ideal.Quotient.mk (selected_coordinate_ideal k m S J)) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J)) :=
    inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (S ⧸ selected_coordinate_ideal k m S J) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J)))
  have : IsLocalization (Ideal.map (Ideal.Quotient.mk (selected_coordinate_ideal k m S J)) q).primeCompl
      (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J)) := h2 ▸ hloc
  exact localization_is_regular k (m - J.card)
    (S ⧸ selected_coordinate_ideal k m S J)
    (Ideal.map (Ideal.Quotient.mk (selected_coordinate_ideal k m S J)) q)
    (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J))

private theorem etale_localization_at_prime (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J' : Finset (Fin m))
    (hJ' : ∀ i ∈ J', coordinate_image_1 k m S i ∈ q) (j : Fin m) (hj : j ∉ J') :
    algebraMap S A (coordinate_image_1 k m S j) ∉
      IsLocalRing.maximalIdeal A ^ 2 ⊔ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J') := by
  classical
  let h_loc_10571 : Algebra k S := ((algebraMap (polynomial_space_1 k m) S).comp
    (algebraMap k (polynomial_space_1 k m))).toAlgebra
  have : IsScalarTower k (polynomial_space_1 k m) S := IsScalarTower.of_algebraMap_eq' rfl
  let h_loc_13891 : Algebra k A := ((algebraMap S A).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation k S S :=
    PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  let ana_102 : Derivation k A A := D.localize_derivation q.primeCompl
  have hDA : ∀ s : S, ana_102 (algebraMap S A s) = algebraMap S A (D s) :=
    Derivation.localized_derivation_apply D q.primeCompl
  have hne_103 : D (coordinate_image_1 k m S j) = 1 :=
    PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  have h_loc_14352 : ∀ i : Fin m, i ≠ j → D (coordinate_image_1 k m S i) = 0 := by
    intro i eva_108
    have height_linear_forms_le : (ULift.up.{u} j) ≠ ULift.up.{u} i := fun h => eva_108 (congrArg ULift.down h).symm
    exact PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin m)) S
      (ULift.up.{u} j) (ULift.up.{u} i) height_linear_forms_le
  have h_loc_22978 : Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J')
      = Ideal.span ((fun i : Fin m => algebraMap S A (coordinate_image_1 k m S i)) ''
        (J' : Set (Fin m))) := by
    rw [coordinate_ideal_eq_span_1, Ideal.map_span, Set.image_image]
  have h_loc_15497 : Ideal.span ((fun i : Fin m => algebraMap S A (coordinate_image_1 k m S i)) ''
      (J' : Set (Fin m))) ≤ IsLocalRing.maximalIdeal A := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, hi, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (coordinate_image_1 k m S i)
      inferInstance).mpr (hJ' i (Finset.mem_coe.mp hi))
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hsq : IsLocalRing.maximalIdeal A ^ 2
      = IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := sq _
  rw [hsq] at ha
  have h_loc_21159 : ana_102 a ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro p hp r hr
      rw [ana_102.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hr)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  rw [h_loc_22978] at hb
  have h_loc_20842 : ana_102 b ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro z ⟨i, hi, rfl⟩
      rw [hDA, h_loc_14352 i (by rintro rfl; exact hj (Finset.mem_coe.mp hi)), map_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy base_bound_of_witness filtered_coefficient_height_estimate
      rw [map_add]
      exact add_mem base_bound_of_witness filtered_coefficient_height_estimate
    · intro c x hx base_bound_of_witness
      have hxm : x ∈ IsLocalRing.maximalIdeal A := h_loc_15497 hx
      rw [smul_eq_mul, ana_102.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ base_bound_of_witness) (Ideal.mul_mem_right _ _ hxm)
  have bounded_field_representation_one : ana_102 (algebraMap S A (coordinate_image_1 k m S j)) = 1 := by
    rw [hDA, hne_103, map_one]
  rw [← hab, map_add] at bounded_field_representation_one
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← bounded_field_representation_one]
    exact add_mem h_loc_21159 h_loc_20842
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem localized_coordinate_ideal_1 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (blo_104 : ∀ j ∈ J, coordinate_image_1 k m S j ∈ q) :
    ringKrullDim (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J)) +
        (J.card : WithBot ℕ∞) = ringKrullDim A := by
  classical
  have : IsRegularLocalRing A := localization_is_regular k m S q A
  revert blo_104
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have h0 : Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S (∅ : Finset (Fin m))) = ⊥ := by
        rw [coordinate_ideal_eq_span_1]
        simp
      have exists_det_difference_representation : (⊥ : Ideal A) = RingHom.ker (RingHom.id A) := by
        ext a
        simp [RingHom.mem_ker]
      have e : (A ⧸ (⊥ : Ideal A)) ≃+* A :=
        (Ideal.quotEquivOfEq exists_det_difference_representation).trans
          (RingHom.quotientKerEquivOfSurjective
            (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩))
      rw [h0, ringKrullDim_eq_of_ringEquiv e]
      simp
  | @insert j J' h_mem_362 ih =>
      intro blo_104
      have hJ' : ∀ i ∈ J', coordinate_image_1 k m S i ∈ q := fun i hi =>
        blo_104 i (Finset.mem_insert_of_mem hi)
      have h_mem_1544 : coordinate_image_1 k m S j ∈ q := blo_104 j (Finset.mem_insert_self _ _)
      set I' := Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J') with hI'
      have hR : IsRegularLocalRing (A ⧸ I') :=
        localized_coordinate_subset k m S q A J' hJ'
      set y : A := algebraMap S A (coordinate_image_1 k m S j) with hy
      have h_mem_1598 : Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S (insert j J'))
          = I' ⊔ Ideal.span {y} := by
        rw [hI', hy, coordinate_ideal_eq_span_1, coordinate_ideal_eq_span_1, Finset.coe_insert,
          Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
          Set.image_singleton]
        exact sup_comm _ _
      have hlo_136 : Ideal.map (Ideal.Quotient.mk I') (Ideal.span {y})
          = Ideal.span {Ideal.Quotient.mk I' y} := by
        rw [Ideal.map_span, Set.image_singleton]
      have e := (Ideal.quotEquivOfEq hlo_136.symm).trans
        (DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span {y}))
      have h_le_6682 : ringKrullDim
          (A ⧸ Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S (insert j J')))
          = ringKrullDim ((A ⧸ I') ⧸ Ideal.span {Ideal.Quotient.mk I' y}) := by
        rw [h_mem_1598]
        exact (ringKrullDim_eq_of_ringEquiv e).symm
      have h_loc_2335 : IsLocalRing.maximalIdeal (A ⧸ I')
          = Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A) :=
        (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I')
          Ideal.Quotient.mk_surjective).symm
      have hy1 : Ideal.Quotient.mk I' y ∈ IsLocalRing.maximalIdeal (A ⧸ I') := by
        rw [h_loc_2335, hy]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q (coordinate_image_1 k m S j)
            inferInstance).mpr h_mem_1544)
      have hy2 : Ideal.Quotient.mk I' y ∉ IsLocalRing.maximalIdeal (A ⧸ I') ^ 2 := by
        rw [h_loc_2335, ← Ideal.map_pow]
        intro hcon
        have h_mem_1556 : y ∈ Ideal.comap (Ideal.Quotient.mk I')
            (Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A ^ 2)) := hcon
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h_mem_1556
        rw [hy, hI'] at h_mem_1556
        exact etale_localization_at_prime k m S q A J' hJ' j h_mem_362 h_mem_1556
      have exists_square_parameter_configuration :=
        IsRegularLocalRing.krull_dim_quotient_parameter_add_one hy1 hy2
      rw [h_le_6682, Finset.card_insert_of_notMem h_mem_362]
      have hcard : (((J'.card + 1 : ℕ)) : WithBot ℕ∞) = 1 + (J'.card : WithBot ℕ∞) := by
        push_cast
        ring
      rw [hcard, ← add_assoc, exists_square_parameter_configuration]
      exact ih hJ'

private theorem projective_ideal_of_chart_generators (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] :
    ∃ (n : ℕ) (z : Fin n → Q), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal Q ∧
      (n : WithBot ℕ∞) = ringKrullDim Q := by
  classical
  have : IsLocalRing Q := inferInstance
  have : IsNoetherianRing Q := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) :=
    inferInstance
  have h_surj_13 : Function.Surjective (algebraMap Q (IsLocalRing.ResidueField Q)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, rfl⟩
  set b := Module.finBasis (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) with hb
  have hsurj : Function.Surjective (IsLocalRing.maximalIdeal Q).toCotangent :=
    Ideal.toCotangent_surjective _
  choose w hw using fun i => hsurj (b i)
  have h_loc_8334 : Submodule.span Q (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (IsLocalRing.ResidueField Q) (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span hy
    · exact zero_mem _
    · intro y z _ _ hy hz
      exact add_mem hy hz
    · intro c y _ hy
      obtain ⟨c', rfl⟩ := h_surj_13 c
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hy
  have h_loc_2541 : ⇑(IsLocalRing.maximalIdeal Q).toCotangent '' (Set.range w) = Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hw)
  have h_ne_4 : Submodule.span Q (Set.range w) = ⊤ := by
    refine IsLocalRing.CotangentSpace.map_eq_top_iff.mp ?_
    rw [Submodule.map_span, h_loc_2541]
    exact h_loc_8334
  refine ⟨Module.finrank (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q),
    fun i => ((w i : Q)), ?_, ?_⟩
  · have h1 : Submodule.map (IsLocalRing.maximalIdeal Q).subtype
        (Submodule.span Q (Set.range w)) = Ideal.span (Set.range fun i => ((w i : Q))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, h_ne_4, Submodule.map_subtype_top]
  · exact (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp ‹_›

theorem localized_coordinate_criterion (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, coordinate_image_1 k m S j ∈ q) :
    ∃ (d : ℕ) (x : Fin d → S),
      (∀ i, x i ∈ q) ∧
      (∀ j ∈ J₀, ∃ i, x i = coordinate_image_1 k m S j) ∧
      Ideal.span (Set.range fun i => algebraMap S A (x i)) = IsLocalRing.maximalIdeal A ∧
      (d : WithBot ℕ∞) = ringKrullDim A := by
  classical
  set I := Ideal.map (algebraMap S A) (selected_coordinate_ideal k m S J₀) with h_arg_6165
  have hreg : IsRegularLocalRing (A ⧸ I) :=
    localized_coordinate_subset k m S q A J₀ hJ₀
  have : IsLocalRing (A ⧸ I) := inferInstance
  obtain ⟨n, z, h_mem_2410, h_arg_10563⟩ := projective_ideal_of_chart_generators (A ⧸ I)
  have h_le_4670 : I ≤ IsLocalRing.maximalIdeal A := by
    rw [h_arg_6165]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro s hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q s inferInstance).mpr
      (coordinate_ideal_le k m S J₀ q hJ₀ hs)
  have h_loc_1510 : IsLocalRing.maximalIdeal (A ⧸ I)
      = Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).symm
  choose a ha using fun i : Fin n => Ideal.Quotient.mk_surjective (z i)
  have h_loc_16329 : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine (Ideal.mem_quotient_iff_mem h_le_4670).mp ?_
    rw [← h_loc_1510, ha i, ← h_mem_2410]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose definable_coordinate_bounds exists_log_height_bound_of_monic using fun i : Fin n => IsLocalization.surj (M := q.primeCompl) (a i)
  have hsq : ∀ i : Fin n, (definable_coordinate_bounds i).1 ∈ q := by
    intro i
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (definable_coordinate_bounds i).1 inferInstance).mp ?_
    rw [← exists_log_height_bound_of_monic i]
    exact Ideal.mul_mem_right _ _ (h_loc_16329 i)
  refine ⟨J₀.card + n,
    Fin.append
      (fun i : Fin J₀.card => coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
      (fun i : Fin n => (definable_coordinate_bounds i).1), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hJ₀ _ (J₀.equivFin.symm i).2
    · rw [Fin.append_right]
      exact hsq i
  · intro j hj
    refine ⟨Fin.castAdd n (J₀.equivFin ⟨j, hj⟩), ?_⟩
    rw [Fin.append_left, Equiv.symm_apply_apply]
  · have hxq : ∀ i : Fin (J₀.card + n),
        Fin.append
          (fun i : Fin J₀.card =>
            coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (definable_coordinate_bounds i).1) i ∈ q := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hJ₀ _ (J₀.equivFin.symm i).2
      · rw [Fin.append_right]
        exact hsq i
    have h_le_3913 : Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (definable_coordinate_bounds i).1) i)) ≤ IsLocalRing.maximalIdeal A := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _ inferInstance).mpr (hxq i)
    have h_le_1328 : I ≤ Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (definable_coordinate_bounds i).1) i)) := by
      rw [h_arg_6165, coordinate_ideal_eq_span_1, Ideal.map_span, Set.image_image]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd n (J₀.equivFin ⟨j, Finset.mem_coe.mp hj⟩), ?_⟩
      refine congrArg (algebraMap S A) ?_
      rw [Fin.append_left, Equiv.symm_apply_apply]
    refine le_antisymm h_le_3913 ?_
    intro y hy
    refine (Ideal.mem_quotient_iff_mem h_le_1328).mp ?_
    have hz : ∀ i : Fin n, z i ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (definable_coordinate_bounds i).1) i))) := by
      intro i
      have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S A ((definable_coordinate_bounds i).2 : S))) :=
        (IsLocalization.map_units A ((definable_coordinate_bounds i).2)).map (Ideal.Quotient.mk I)
      obtain ⟨v, wed_100⟩ := isUnit_iff_exists_inv.mp hunit
      have hmem : Ideal.Quotient.mk I (algebraMap S A ((definable_coordinate_bounds i).1))
          ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
            algebraMap S A (Fin.append
              (fun i : Fin J₀.card =>
                coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
              (fun i : Fin n => (definable_coordinate_bounds i).1) i))) := by
        refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.natAdd J₀.card i, ?_⟩)
        exact congrArg (algebraMap S A) (Fin.append_right _ _ i)
      have heq : Ideal.Quotient.mk I (algebraMap S A ((definable_coordinate_bounds i).1))
          = z i * Ideal.Quotient.mk I (algebraMap S A ((definable_coordinate_bounds i).2 : S)) := by
        rw [← exists_log_height_bound_of_monic i, map_mul, ha i]
      have hzi : z i = Ideal.Quotient.mk I (algebraMap S A ((definable_coordinate_bounds i).1)) * v := by
        rw [heq, mul_assoc, wed_100, mul_one]
      rw [hzi]
      exact Ideal.mul_mem_right _ _ hmem
    have parabolic_lie_automorphism_iff_real : IsLocalRing.maximalIdeal (A ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span (Set.range fun i =>
          algebraMap S A (Fin.append
            (fun i : Fin J₀.card =>
              coordinate_image_1 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
            (fun i : Fin n => (definable_coordinate_bounds i).1) i))) := by
      rw [← h_mem_2410]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hz i
    refine parabolic_lie_automorphism_iff_real ?_
    rw [h_loc_1510]
    exact Ideal.mem_map_of_mem _ hy
  · have h2 := localized_coordinate_ideal_1 k m S q A J₀ hJ₀
    rw [← h_arg_6165] at h2
    rw [← h2, ← h_arg_10563, Nat.cast_add]
    exact add_comm _ _

end SchemeGeometry_7
