import Mathlib
import R.ReesConstantLocalization_M20593
import R.AlgebraMapReesEval_M29529
import R.BlowupChartMapApply_M92275
import R.ReesDegreeOneMem_M25636

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

universe u v

def coordinate_stratum_ideal_1 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem coordinate_stratum_ideal_eq_span (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    coordinate_stratum_ideal_1 R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem variable_mem_stratum_ideal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ coordinate_stratum_ideal_1 R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def restricted_variable (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(coordinate_stratum_ideal_1 R S) :=
  ⟨MvPolynomial.X i, variable_mem_stratum_ideal R S hi⟩

@[simp] theorem coe_restricted_variable (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((restricted_variable R S i hi : ↥(coordinate_stratum_ideal_1 R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem rees_degree_one_mem_of_span {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, rees_degree_one (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : rees_degree_one (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : rees_degree_one (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [coe_rees_degree_one]
      show rees_degree_one (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : rees_degree_one (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = rees_degree_one (Ideal.span s) ⟨x, hx⟩ + rees_degree_one (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [coe_rees_degree_one]
      show rees_degree_one (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : rees_degree_one (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • rees_degree_one (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [coe_rees_degree_one, Polynomial.smul_monomial, smul_eq_mul]
      show rees_degree_one (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem rees_generator_mem_of_span {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (rees_graded_piece (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, rees_degree_one (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : rees_degree_one (Ideal.span s) a ∈ P :=
  rees_degree_one_mem_of_span s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem stratum_basic_opens_cover (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (blowup_chart_morphism (coordinate_stratum_ideal_1 R S) (restricted_variable R S i.1 i.2)))
      = (⊤ : (ideal_scheme (coordinate_stratum_ideal_1 R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have h_ne_58 : x ∈ (⨆ a : ↥(coordinate_stratum_ideal_1 R S),
      Proj.basicOpen (rees_graded_piece (coordinate_stratum_ideal_1 R S)) (rees_degree_one (coordinate_stratum_ideal_1 R S) a)) := by
    rw [rees_basic_opens_cover]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h_ne_58
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine rees_generator_mem_of_span
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [blowup_chart_opens_range]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem variable_mem_non_zero_divisors (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def variable_substitution (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem chart_substitution_variable (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    variable_substitution R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem chart_substitution_of_mem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (eva_108 : i ≠ s) :
    variable_substitution R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [chart_substitution_variable, if_pos ⟨hi, eva_108⟩]

@[simp] theorem substitution_distinguished_variable (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    variable_substitution R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [chart_substitution_variable, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem chart_substitution_of_not_mem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    variable_substitution R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [chart_substitution_variable, if_neg h]

theorem variable_substitution_constant (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    variable_substitution R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (variable_substitution R S s).commutes r

theorem map_coordinate_stratum_ideal (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (variable_substitution R S s).toRingHom (coordinate_stratum_ideal_1 R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [coordinate_stratum_ideal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (variable_substitution R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (variable_substitution R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        chart_substitution_of_mem R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have h_loc_23211 : i = s := by
        by_contra eva_108
        exact h ⟨Finset.mem_coe.mp hi, eva_108⟩
      rw [show (variable_substitution R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from chart_substitution_of_not_mem R S s h, h_loc_23211]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ coordinate_stratum_ideal_1 R S := variable_mem_stratum_ideal R S hs
    have h2 := Ideal.mem_map_of_mem ((variable_substitution R S s).toRingHom) h1
    rw [show (variable_substitution R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from substitution_distinguished_variable R S s] at h2
    exact h2

private theorem rees_constant_eq_algebra_map {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((rees_degree_zero_equiv I r : ↥(rees_graded_piece I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [coe_rees_constant]
  simp [Polynomial.C_eq_algebraMap]

private def coordinate_rees_map (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (coordinate_stratum_ideal_1 R S)) →+* MvPolynomial σ R :=
  rees_specialization (coordinate_stratum_ideal_1 R S) (variable_substitution R S s).toRingHom (MvPolynomial.X s)
    (map_coordinate_stratum_ideal R S s hs) (variable_mem_non_zero_divisors R s)

private theorem chart_map_eq_variable_substitution (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    coordinate_rees_map R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (coordinate_stratum_ideal_1 R S)) r)
      = variable_substitution R S s r :=
  rees_eval_algebra_map (coordinate_stratum_ideal_1 R S) (variable_substitution R S s).toRingHom (MvPolynomial.X s)
    (map_coordinate_stratum_ideal R S s hs) (variable_mem_non_zero_divisors R s) r

private theorem chart_restricted_variable_eq_one (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    coordinate_rees_map R S s hs (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) = 1 :=
  rees_eval_generator (coordinate_stratum_ideal_1 R S) (variable_substitution R S s).toRingHom (MvPolynomial.X s)
    (map_coordinate_stratum_ideal R S s hs) (variable_mem_non_zero_divisors R s)
    (restricted_variable R S s hs) (by rw [coe_restricted_variable]; exact substitution_distinguished_variable R S s)

private theorem rees_chart_element_mem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs))),
      IsUnit (coordinate_rees_map R S s hs (y : ↥(reesAlgebra (coordinate_stratum_ideal_1 R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (coordinate_rees_map R S s hs
    ((rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) ^ n))
  rw [map_pow, chart_restricted_variable_eq_one, one_pow]
  exact isUnit_one

private def rees_chart_localization_map {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a) →+*
      Localization (Submonoid.powers (rees_degree_one I a)) :=
  algebraMap (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a))
    (Localization (Submonoid.powers (rees_degree_one I a)))

private theorem localization_map_eq_val {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :
    rees_chart_localization_map I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def blowup_chart_coordinate_1 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
        (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (rees_chart_element_mem R S s hs)).comp
    (rees_chart_localization_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs))

private theorem blowup_coordinate_apply (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
      (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs))) :
    blowup_chart_coordinate_1 R S s hs z =
      IsLocalization.lift (rees_chart_element_mem R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (rees_chart_element_mem R S s hs)
      (rees_chart_localization_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) z) = _
  rw [localization_map_eq_val]

private theorem blowup_chart_coordinate_apply (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    blowup_chart_coordinate_1 R S s hs (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) r)
      = variable_substitution R S s r := by
  have com_102 : HomogeneousLocalization.val (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) r)
      = Localization.mk
          ((rees_degree_zero_equiv (coordinate_stratum_ideal_1 R S) r : ↥(reesAlgebra (coordinate_stratum_ideal_1 R S)))) 1 := rfl
  rw [blowup_coordinate_apply, com_102, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, rees_constant_eq_algebra_map, chart_map_eq_variable_substitution]

private def coordinate_blowup_chart (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
      (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        homogeneous_fraction (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (restricted_variable R S i h.1)
      else blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X i))

private theorem chart_substitution_constant (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    coordinate_blowup_chart R S s hs (MvPolynomial.C r)
      = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem restricted_variable_relation (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    coordinate_blowup_chart R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          homogeneous_fraction (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (restricted_variable R S i h.1)
        else blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem chart_substitution_pivot (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    coordinate_blowup_chart R S s hs (MvPolynomial.X s)
      = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X s) := by
  rw [restricted_variable_relation, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem chart_substitution_comp (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    coordinate_blowup_chart R S s hs (variable_substitution R S s f)
      = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) f := by
  have key : (coordinate_blowup_chart R S s hs).comp ((variable_substitution R S s).toRingHom)
      = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show coordinate_blowup_chart R S s hs (variable_substitution R S s (MvPolynomial.C r)) = _
      rw [variable_substitution_constant, chart_substitution_constant]
    · intro i
      show coordinate_blowup_chart R S s hs (variable_substitution R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [chart_substitution_of_mem R S s h.1 h.2, map_mul, restricted_variable_relation, dif_pos h, chart_substitution_pivot]
        have hb := blowup_chart_map_eq_fraction_mul (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
          (restricted_variable R S i h.1)
        rw [coe_restricted_variable, coe_restricted_variable] at hb
        exact hb.symm
      · rw [chart_substitution_of_not_mem R S s h, restricted_variable_relation, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem blowup_coordinate_map (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    blowup_chart_coordinate_1 R S s hs (coordinate_blowup_chart R S s hs f) = f := by
  have key : (blowup_chart_coordinate_1 R S s hs).comp (coordinate_blowup_chart R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show blowup_chart_coordinate_1 R S s hs (coordinate_blowup_chart R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [chart_substitution_constant, blowup_chart_coordinate_apply, variable_substitution_constant]
    · intro i
      show blowup_chart_coordinate_1 R S s hs (coordinate_blowup_chart R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [restricted_variable_relation, dif_pos h]
        have hb := blowup_chart_map_eq_fraction_mul (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
          (restricted_variable R S i h.1)
        rw [coe_restricted_variable, coe_restricted_variable] at hb
        have h2 := congrArg (blowup_chart_coordinate_1 R S s hs) hb
        rw [blowup_chart_coordinate_apply, map_mul, blowup_chart_coordinate_apply,
          chart_substitution_of_mem R S s h.1 h.2, substitution_distinguished_variable] at h2
        have hnzd := variable_mem_non_zero_divisors R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [restricted_variable_relation, dif_neg h, blowup_chart_coordinate_apply, chart_substitution_of_not_mem R S s h]
  exact DFunLike.congr_fun key f

private theorem chart_map_surjective (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (coordinate_blowup_chart R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := exists_chart_denominator (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) z
  have hLc : blowup_chart_coordinate_1 R S s hs
      (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
        ((restricted_variable R S s hs : ↥(coordinate_stratum_ideal_1 R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [blowup_chart_coordinate_apply, coe_restricted_variable, substitution_distinguished_variable]
  have hpL : blowup_chart_coordinate_1 R S s hs
      (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
        ((restricted_variable R S s hs : ↥(coordinate_stratum_ideal_1 R S)) : MvPolynomial σ R) ^ n)
      = blowup_chart_coordinate_1 R S s hs
        (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
          ((restricted_variable R S s hs : ↥(coordinate_stratum_ideal_1 R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (blowup_chart_coordinate_1 R S s hs)
      (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
        ((restricted_variable R S s hs : ↥(coordinate_stratum_ideal_1 R S)) : MvPolynomial σ R)) n
  have h2 : blowup_chart_coordinate_1 R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = variable_substitution R S s r := by
    have hcg := congrArg (blowup_chart_coordinate_1 R S s hs) hr
    rw [map_mul, hpL, hLc, blowup_chart_coordinate_apply] at hcg
    exact hcg
  have h_loc_17082 : coordinate_blowup_chart R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = coordinate_blowup_chart R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (coordinate_blowup_chart R S s hs) (MvPolynomial.X s) n
  have h3 : coordinate_blowup_chart R S s hs (blowup_chart_coordinate_1 R S s hs z) *
      blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X s) ^ n
      = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) r := by
    have hcg := congrArg (coordinate_blowup_chart R S s hs) h2
    rw [map_mul, h_loc_17082, chart_substitution_pivot, chart_substitution_comp] at hcg
    exact hcg
  have h_mem_2188 : blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
        (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs))) :=
    blowup_chart_generator_regular (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)
  have hnzd : blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
        (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs))) :=
    pow_mem h_mem_2188 n
  refine ⟨blowup_chart_coordinate_1 R S s hs z, ?_⟩
  have h : coordinate_blowup_chart R S s hs (blowup_chart_coordinate_1 R S s hs z) *
      blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X s) ^ n
      = z * blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem exists_blowup_chart_ring_equiv (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
        (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (variable_substitution R S s).toRingHom
        = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) := by
  have hL : Function.LeftInverse (blowup_chart_coordinate_1 R S s hs) (coordinate_blowup_chart R S s hs) :=
    fun f => blowup_coordinate_map R S s hs f
  refine ⟨(RingEquiv.ofBijective (coordinate_blowup_chart R S s hs)
      ⟨hL.injective, chart_map_surjective R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact chart_substitution_comp R S s hs f

def homogeneous_chart_equiv_mv_polynomial (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
        (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) ≃+* MvPolynomial σ R :=
  (exists_blowup_chart_ring_equiv R S s hs).choose

theorem chart_ring_hom_eq (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (homogeneous_chart_equiv_mv_polynomial R S s hs).symm.toRingHom.comp (variable_substitution R S s).toRingHom
      = blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) :=
  (exists_blowup_chart_ring_equiv R S s hs).choose_spec

theorem chart_map_eq_variable_substitution_1 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    homogeneous_chart_equiv_mv_polynomial R S s hs (blowup_chart_map (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs) f)
      = variable_substitution R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal_1 R S))
        (rees_degree_one (coordinate_stratum_ideal_1 R S) (restricted_variable R S s hs)) => g f)
    (chart_ring_hom_eq R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (homogeneous_chart_equiv_mv_polynomial R S s hs).apply_symm_apply _

end SchemeGeometry_7
