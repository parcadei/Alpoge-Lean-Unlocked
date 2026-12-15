import Mathlib
import R.ProjectiveIdealOfChartGenerators_M36248
import R.CoordinateImageEqAlgebraMap_M14291
import R.HolomorphicSubalgebraIsDomain_M17710
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

namespace SchemeGeometry_7

private theorem injective_algebra_map_of_etale (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    [Nontrivial S] : Function.Injective (algebraMap (polynomial_space_1 k m) S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : (1 : S) = 0 := by
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [smul_zero, Algebra.smul_def, ha, zero_mul]
  exact one_ne_zero h1

private theorem radical_span_of_localizations {S : Type u} [CommRing S] (a : S)
    (h : ∀ (Q : Ideal S) [Q.IsPrime],
      (Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S))).IsRadical) :
    (Ideal.span ({a} : Set S)).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  by_contra hxI
  obtain ⟨K, h_iff_23⟩ : ∃ K : Ideal S, ∀ b : S, b ∈ K ↔ b * x ∈ Ideal.span ({a} : Set S) :=
    ⟨{ carrier := {s : S | s * x ∈ Ideal.span ({a} : Set S)}
       zero_mem' := by
         show (0 : S) * x ∈ Ideal.span ({a} : Set S)
         rw [zero_mul]
         exact Ideal.zero_mem _
       add_mem' := by
         intro b c hb hc
         show (b + c) * x ∈ Ideal.span ({a} : Set S)
         rw [add_mul]
         exact Ideal.add_mem _ hb hc
       smul_mem' := by
         intro c b hb
         show (c • b) * x ∈ Ideal.span ({a} : Set S)
         rw [smul_eq_mul, mul_assoc]
         exact Ideal.mul_mem_left _ c hb },
     fun b => Iff.rfl⟩
  have h_loc_1715 : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ K := by rw [htop]; exact Submodule.mem_top
    have h2 := (h_iff_23 1).mp h1
    rw [one_mul] at h2
    exact hxI h2
  obtain ⟨Q, h_loc_17785, h_le_4909⟩ := Ideal.exists_le_maximal K h_loc_1715
  have hQp : Q.IsPrime := h_loc_17785.isPrime
  have h_loc_1568 := h Q
  have ten_101 : (algebraMap S (Localization.AtPrime Q) x) ^ n ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hn
  have h_loc_23743 : algebraMap S (Localization.AtPrime Q) x ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) :=
    h_loc_1568 (Ideal.mem_radical_iff.mpr ⟨n, ten_101⟩)
  rw [Ideal.map_span, Set.image_singleton] at h_loc_23743
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_loc_23743
  obtain ⟨⟨y, s⟩, uniform_points_of_torsion_orbit_sum⟩ := IsLocalization.surj (M := Q.primeCompl) c
  have key : algebraMap S (Localization.AtPrime Q) (x * (s : S)) =
      algebraMap S (Localization.AtPrime Q) (a * y) := by
    have h1 : algebraMap S (Localization.AtPrime Q) (x * (s : S))
        = (c * algebraMap S (Localization.AtPrime Q) (s : S)) *
            algebraMap S (Localization.AtPrime Q) a := by
      rw [map_mul, ← hc]; ring
    rw [h1, uniform_points_of_torsion_orbit_sum, map_mul]; ring
  obtain ⟨exists_continuous_polynomial_divided_difference, hd⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp key
  have h_mem_2540 : ((exists_continuous_polynomial_divided_difference : S) * (s : S)) * x ∈ Ideal.span ({a} : Set S) := by
    have heq : ((exists_continuous_polynomial_divided_difference : S) * (s : S)) * x = (exists_continuous_polynomial_divided_difference : S) * (x * (s : S)) := by ring
    rw [heq, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
  have hmem : ((exists_continuous_polynomial_divided_difference : S) * (s : S)) ∈ K := (h_iff_23 _).mpr h_mem_2540
  have h_loc_25165 : ((exists_continuous_polynomial_divided_difference : S) * (s : S)) ∈ Q := h_le_4909 hmem
  rcases hQp.mem_or_mem h_loc_25165 with h_mem_2233 | h_mem_2233
  · exact exists_continuous_polynomial_divided_difference.2 h_mem_2233
  · exact s.2 h_mem_2233

theorem coordinate_image_injective (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    [Nontrivial S] : Function.Injective (coordinate_image_1 k m S) := by
  have hinj := injective_algebra_map_of_etale k m S
  intro i j hij
  have h : (MvPolynomial.X (ULift.up i) : polynomial_space_1 k m)
      = MvPolynomial.X (ULift.up j) := by
    apply hinj
    rw [← coordinate_image_eq_algebra_map, ← coordinate_image_eq_algebra_map]
    exact hij
  exact congrArg ULift.down (MvPolynomial.X_injective h)

theorem etale_localization_property (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (blo_104 : ∀ j ∈ J, coordinate_image_1 k m S j ∈ q)
    (hme_112 : ∀ j ∈ J, algebraMap S A (coordinate_image_1 k m S j) ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j : { x : Fin m // x ∈ J } =>
          (IsLocalRing.maximalIdeal A).toCotangent
            ⟨algebraMap S A (coordinate_image_1 k m S (j : Fin m)), hme_112 (j : Fin m) j.2⟩ :
        { x : Fin m // x ∈ J } → IsLocalRing.CotangentSpace A) := by
  classical
  have hreg : IsRegularLocalRing A := localization_is_regular k m S q A
  have hnt : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · exfalso
      have := hs
      have hlo_156 : (1 : S) = (0 : S) := Subsingleton.elim _ _
      have hA : (1 : A) = 0 := by
        calc (1 : A) = algebraMap S A 1 := (map_one _).symm
          _ = algebraMap S A 0 := by rw [hlo_156]
          _ = 0 := map_zero _
      exact one_ne_zero hA
    · exact hs
  obtain ⟨d, w, hwq, h_le_8654, hlo_136, hdim⟩ :=
    localized_coordinate_criterion k m S q A J blo_104
  have h_lt_729 : ∀ i, algebraMap S A (w i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← hlo_136]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin d → IsLocalRing.CotangentSpace A,
      ∀ i, y i = (IsLocalRing.maximalIdeal A).toCotangent ⟨algebraMap S A (w i), h_lt_729 i⟩ :=
    ⟨_, fun i => rfl⟩
  have key : ∀ (b : A), b ∈ Ideal.span (Set.range fun i => algebraMap S A (w i)) →
      ∀ (hb : b ∈ IsLocalRing.maximalIdeal A),
        (IsLocalRing.maximalIdeal A).toCotangent ⟨b, hb⟩ ∈
          Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro b analytic_polynomial_condition_of_special_linear
    have hb' : b ∈ Submodule.span A (Set.range fun i => algebraMap S A (w i)) := analytic_polynomial_condition_of_special_linear
    clear analytic_polynomial_condition_of_special_linear
    induction hb' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro hz'
        exact Submodule.subset_span ⟨i, by rw [hy i]⟩
    | zero =>
        intro hz'
        have h0 : (⟨(0 : A), hz'⟩ : IsLocalRing.maximalIdeal A) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add z z' hz hz' ihz h_arg_11560 =>
        intro h_ne_zero_1195
        have h_le_1494 : z ∈ IsLocalRing.maximalIdeal A := by rw [← hlo_136]; exact hz
        have h_mem_160 : z' ∈ IsLocalRing.maximalIdeal A := by rw [← hlo_136]; exact hz'
        have hsum : (⟨z + z', h_ne_zero_1195⟩ : IsLocalRing.maximalIdeal A) = ⟨z, h_le_1494⟩ + ⟨z', h_mem_160⟩ := rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihz h_le_1494) (h_arg_11560 h_mem_160)
    | smul c z hz ih =>
        intro h_ne_zero_1195
        have h_le_1494 : z ∈ IsLocalRing.maximalIdeal A := by rw [← hlo_136]; exact hz
        have eval2_smul_of_is_homogeneous : (⟨c • z, h_ne_zero_1195⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z, h_le_1494⟩ := rfl
        rw [eval2_smul_of_is_homogeneous, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A) c]
        exact Submodule.smul_mem _ _ (ih h_le_1494)
  have h_le_1833 : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro v _
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal A) v
    exact key b (by rw [hlo_136]; exact hb) hb
  have hcard0 : ((d : ℕ) : WithBot ℕ∞) =
      ((Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) : ℕ) :
        WithBot ℕ∞) :=
    hdim.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›).symm
  have hcard : Fintype.card (Fin d) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
    rw [Fintype.card_fin]
    exact_mod_cast hcard0
  have h_linIndep_49 : LinearIndependent (IsLocalRing.ResidueField A) y :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_le_1833 hcard
  have h_loc_19714 : ∀ j : { x : Fin m // x ∈ J },
      ∃ i : Fin d, w i = coordinate_image_1 k m S (j : Fin m) := fun j => h_le_8654 (j : Fin m) j.2
  choose f hf using h_loc_19714
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h_loc_15441
    have h1 : coordinate_image_1 k m S (j₁ : Fin m) = coordinate_image_1 k m S (j₂ : Fin m) := by
      rw [← hf j₁, ← hf j₂, h_loc_15441]
    exact Subtype.ext (coordinate_image_injective k m S h1)
  have hcomp := h_linIndep_49.comp f hfinj
  have heq : y ∘ f = fun j : { x : Fin m // x ∈ J } =>
      (IsLocalRing.maximalIdeal A).toCotangent
        ⟨algebraMap S A (coordinate_image_1 k m S (j : Fin m)), hme_112 (j : Fin m) j.2⟩ := by
    funext j
    have h1 : (⟨algebraMap S A (w (f j)), h_lt_729 (f j)⟩ : IsLocalRing.maximalIdeal A)
        = ⟨algebraMap S A (coordinate_image_1 k m S (j : Fin m)), hme_112 (j : Fin m) j.2⟩ :=
      Subtype.ext (congrArg (algebraMap S A) (hf j))
    show y (f j) = _
    rw [hy (f j)]
    exact congrArg _ h1
  rw [← heq]
  exact hcomp

theorem etale_localization_coordinate_condition (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (blo_104 : ∀ j ∈ J, coordinate_image_1 k m S j ∈ q) :
    (Ideal.span ({∏ j ∈ J, algebraMap S A (coordinate_image_1 k m S j)} : Set A)).IsRadical := by
  classical
  have hreg : IsRegularLocalRing A := localization_is_regular k m S q A
  have hme_112 : ∀ j ∈ J, algebraMap S A (coordinate_image_1 k m S j) ∈ IsLocalRing.maximalIdeal A := by
    intro j hj
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q
      (coordinate_image_1 k m S j)).mpr (blo_104 j hj)
  have hli := etale_localization_property k m S q A J blo_104 hme_112
  have h_loc_3471 := _root_.IsRegularLocalRing.parameters_of_cotangent_independence
    (fun j : { x : Fin m // x ∈ J } => algebraMap S A (coordinate_image_1 k m S (j : Fin m)))
    (fun j => hme_112 (j : Fin m) j.2) hli
  rw [← Finset.prod_coe_sort J (fun j => algebraMap S A (coordinate_image_1 k m S j))]
  exact h_loc_3471

theorem etale_localization_principal_ideal (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (T : Finset (Fin m)) :
    (Ideal.map (algebraMap S A)
      (Ideal.span ({∏ j ∈ T, coordinate_image_1 k m S j} : Set S))).IsRadical := by
  classical
  obtain ⟨J, h_loc_2352⟩ : ∃ J : Finset (Fin m),
      J = T.filter (fun j => coordinate_image_1 k m S j ∈ q) := ⟨_, rfl⟩
  have h_subset_3 : J ⊆ T := by rw [h_loc_2352]; exact Finset.filter_subset _ _
  have blo_104 : ∀ j ∈ J, coordinate_image_1 k m S j ∈ q := by
    intro j hj
    rw [h_loc_2352] at hj
    exact (Finset.mem_filter.mp hj).2
  have hunit : IsUnit (∏ j ∈ T \ J, algebraMap S A (coordinate_image_1 k m S j)) := by
    refine Finset.prod_induction _ _ (fun u v hu wed_100 => hu.mul wed_100) isUnit_one ?_
    intro j hj
    have h1 := Finset.mem_sdiff.mp hj
    have hj' : coordinate_image_1 k m S j ∉ q := by
      intro hmem
      exact h1.2 (by rw [h_loc_2352]; exact Finset.mem_filter.mpr ⟨h1.1, hmem⟩)
    exact IsLocalization.map_units A (⟨coordinate_image_1 k m S j, hj'⟩ : q.primeCompl)
  have hsplit : ∏ j ∈ T, algebraMap S A (coordinate_image_1 k m S j)
      = (∏ j ∈ T \ J, algebraMap S A (coordinate_image_1 k m S j)) *
        ∏ j ∈ J, algebraMap S A (coordinate_image_1 k m S j) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h_subset_3]
  rw [Ideal.map_span, Set.image_singleton, map_prod, hsplit,
    Ideal.span_singleton_mul_left_unit hunit _]
  exact etale_localization_coordinate_condition k m S q A J blo_104

theorem squarefree_coordinate_product_radical (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (T : Finset (Fin m)) :
    (Ideal.span ({∏ j ∈ T, coordinate_image_1 k m S j} : Set S)).IsRadical := by
  refine radical_span_of_localizations (∏ j ∈ T, coordinate_image_1 k m S j) ?_
  intro Q hQ
  have : Q.IsPrime := hQ
  exact etale_localization_principal_ideal k m S Q (Localization.AtPrime Q) T

theorem reduced_quotient_coordinate_product (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (T : Finset (Fin m)) :
    IsReduced (S ⧸ Ideal.span ({∏ j ∈ T, coordinate_image_1 k m S j} : Set S)) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (squarefree_coordinate_product_radical k m S T)

end SchemeGeometry_7
