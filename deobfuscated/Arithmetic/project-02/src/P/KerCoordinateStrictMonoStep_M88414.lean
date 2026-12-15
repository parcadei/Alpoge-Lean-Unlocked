module
public import Mathlib
public import P.ProjectiveImageCriterion_M60333

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open MvPolynomial

namespace DifferentialExactness

variable {k : Type*} [Field k] {n : ℕ}

def coordinate_endomorphism_2 (k : Type*) [Field k] (n j : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => if (i : ℕ) < j then 0 else X i

theorem coordinate_endomorphism_comp (j : ℕ) :
    (coordinate_endomorphism_2 k n (j + 1)).comp (coordinate_endomorphism_2 k n j) = coordinate_endomorphism_2 k n (j + 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : (i : ℕ) < j
  · simp [coordinate_endomorphism_2, h, lt_asymm h]
  · simp [coordinate_endomorphism_2, h]

instance inst_is_prime_coordinate_ker (j : ℕ) : (RingHom.ker (coordinate_endomorphism_2 k n j)).IsPrime :=
  RingHom.ker_isPrime _

theorem ker_coordinate_strict_mono_step (j : ℕ) (hj : j < n) :
    RingHom.ker (coordinate_endomorphism_2 k n j) < RingHom.ker (coordinate_endomorphism_2 k n (j + 1)) := by
  refine lt_of_le_of_ne (fun p hp => ?_) (fun h => ?_)
  · rw [RingHom.mem_ker] at hp ⊢
    rw [← coordinate_endomorphism_comp, AlgHom.comp_apply, hp, map_zero]
  · have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin n) k) ∈ RingHom.ker (coordinate_endomorphism_2 k n (j + 1)) := by
      simp [RingHom.mem_ker, coordinate_endomorphism_2]
    rw [← h, RingHom.mem_ker] at h1
    simp [coordinate_endomorphism_2] at h1

theorem three_le_height (hn : 3 ≤ n) (m : Ideal (MvPolynomial (Fin n) k)) [m.IsPrime]
    (hm : RingHom.ker (coordinate_endomorphism_2 k n 3) ≤ m) : 3 ≤ m.height := by
  have hei_103 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_coordinate_strict_mono_step (k := k) (n := n) 0 (by omega)))
  have h12 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_coordinate_strict_mono_step (k := k) (n := n) 1 (by omega)))
  have h23 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_coordinate_strict_mono_step (k := k) (n := n) 2 (by omega)))
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (coordinate_endomorphism_2 k        n 0)).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (RingHom.ker (coordinate_endomorphism_2 k        n 1)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (coordinate_endomorphism_2 k        n 2)).height + 1 := by gcongr
    _ ≤ (RingHom.ker (coordinate_endomorphism_2 k        n 3)).height := h23
    _ ≤ m.height := Ideal.height_mono hm

theorem exists_nonzero_common_root (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] (hn : 3 ≤ n)
    (A B : MvPolynomial (Fin n) k) (hA : aeval (0 : Fin n → L) A = 0)
    (hB : aeval (0 : Fin n → L) B = 0) :
    ∃ x : Fin n → L, x ≠ 0 ∧ aeval x A = 0 ∧ aeval x B = 0 := by
  by_contra! h
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {A, B}
  let m : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (aeval (R := k) (0 : Fin n → L))
  have hmp : m.IsPrime := RingHom.ker_isPrime _
  have hIm : I ≤ m := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact hA
    · exact hB
  have h_loc_1568 : I.radical = m := by
    apply le_antisymm
    · exact (Ideal.radical_mono hIm).trans hmp.radical.le
    · rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hxA := hx A (Ideal.subset_span (by simp))
      have hxB := hx B (Ideal.subset_span (by simp))
      by_cases hx0 : x = 0
      · subst hx0
        exact hp
      · exact absurd hxB (h x hx0 hxA)
  have stable_subspace_of_commuting_span : m ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, h_loc_1568, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hle := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I m stable_subspace_of_commuting_span
  have hcard : Cardinal.mk ({A, B} : Set (MvPolynomial (Fin n) k)) ≤ 2 :=
    Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton]; norm_num)
  have hlo_136 : Cardinal.toENat (Submodule.spanRank I) ≤ 2 := by
    have := Cardinal.toENat.monotone' ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin n) k) _).trans hcard)
    simpa using this
  have h3 : 3 ≤ m.height := three_le_height hn m fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    have hcomp : (aeval (R := k) (0 : Fin n → L)).comp (coordinate_endomorphism_2 k n 3) = aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : (i : ℕ) < 3 <;> simp [coordinate_endomorphism_2, hi]
    rw [← hcomp, AlgHom.comp_apply, hp, map_zero]
  have := h3.trans (hle.trans hlo_136)
  norm_num at this

theorem top_component_mul (a b : MvPolynomial (Fin n) k) :
    homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
  have h_loc_5629 : ∀ i j, homogeneousComponent (a.totalDegree + b.totalDegree)
      (homogeneousComponent i a * homogeneousComponent j b) =
        if a.totalDegree + b.totalDegree = i + j then
          homogeneousComponent i a * homogeneousComponent j b else 0 := fun i j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      ((homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)))
  rw [show a * b = ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
      homogeneousComponent i a * homogeneousComponent j b by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]]
  simp_rw [map_sum, h_loc_5629]
  rw [Finset.sum_eq_single a.totalDegree]
  · rw [Finset.sum_eq_single b.totalDegree]
    · simp
    · intro j hj eva_108
      rw [Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr fun _ => by omega
    · intro hj
      simp at hj
  · intro i hi eva_108
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right_iff.mpr fun _ => by omega
  · intro hi
    simp at hi

theorem total_degree_pos_of_nonzero_nonunit {p : MvPolynomial (Fin n) k} (hp : p ≠ 0) (hu : ¬IsUnit p) :
    0 < p.totalDegree := by
  by_contra h0
  have h_loc_23187 : p.totalDegree = 0 := by omega
  obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp h_loc_23187⟩
  refine hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨c, isUnit_iff_ne_zero.mpr fun hc0 => hp ?_, hc⟩)
  rw [hc, hc0, map_zero]

theorem aeval_zero_homogeneous_component_of_pos (L : Type*) [Field L] [Algebra k L] (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hd : 0 < d) : aeval (0 : Fin n → L) (homogeneousComponent d p) = 0 := by
  rw [MvPolynomial.aeval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [hd.ne]

end DifferentialExactness

open DifferentialExactness

theorem prime_of_homogeneous_gradient_zero_locus : arithmetic_relation_condition_3 := by
  intro K _ _ n N F hn hN hF h_loc_13305
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h0 := h_loc_13305 (Pi.single ⟨0, by omega⟩ 1) (fun i => by simp)
    simpa using congrFun h0 ⟨0, by omega⟩
  have h_le_5286 : F.totalDegree = N := hF.totalDegree hF0
  have h_loc_2610 : ¬IsUnit F := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hr, totalDegree_C] at h_le_5286
    omega
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_iff.mpr ⟨h_loc_2610, fun a b hab => ?_⟩)
  by_contra! eva_108
  obtain ⟨ha, hb⟩ := eva_108
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hF0 (by simpa using hab)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    exact hF0 (by simpa using hab)
  have hAB : F = homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
    have h1 := top_component_mul a b
    rw [← totalDegree_mul_of_isDomain ha0 analytic_polynomial_condition_of_special_linear, ← hab, h_le_5286,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hF), ite_eq_left rfl] at h1
    exact h1
  obtain ⟨x, hx0, hxA, hxB⟩ := exists_nonzero_common_root (AlgebraicClosure K) hn _ _
    (aeval_zero_homogeneous_component_of_pos _ a (total_degree_pos_of_nonzero_nonunit ha0 ha))
    (aeval_zero_homogeneous_component_of_pos _ b (total_degree_pos_of_nonzero_nonunit analytic_polynomial_condition_of_special_linear hb))
  refine hx0 (h_loc_13305 x fun i => ?_)
  rw [hAB, Derivation.leibniz]
  simp [hxA, hxB]

end w_arith.V.AffineRatioCover
