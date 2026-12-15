import Mathlib
import P.CoordinateEqConstantOutsideSupport_M76825
import P.BetaMemCompatiblePoints_M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.E.IntegralMatrices_1

open EllipticFunctionArithmetic

noncomputable section

theorem elliptic_matrix_condition_of_det {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : EllipticFunctionArithmetic.H.is_congruence_matrix g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have dif_105 : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [dif_105] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem compose_bounded_algebraic_correspondences (blo_104 : EllipticFunctionArithmetic.J.polynomial_matrix_bound_1) {n : ℕ} (P : FinitePadicDifferentialData n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : Bou_100 N (complex_coordinate_transform_1 (P.β u)) i k) (hr' : Bou_100 N' (complex_coordinate_transform_1 (P.β u)) i' k') :
    u ∈ EllipticFunctionArithmetic.H.coordinate_comparison_set P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ matrix_point_compatibility := fun m => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P (subset_matrix_point_compatibility hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := blo_104 N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', h_loc_7396, h_le_2360⟩ := blo_104 N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, h_le_2360, fun h => elliptic_matrix_condition_of_det hg hgd (hr.2 h),
    fun h => elliptic_matrix_condition_of_det hg' h_loc_7396 (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [h_loc_7396]; push_cast; exact hN'

theorem elliptic_pair_bound_symm {n : ℕ} (C : FixedPairDecomposition n) (i k i' k' : Fin n) (X : ℝ) :
    pair_constraint_set C i k i' k' X = pair_constraint_set C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem evaluation_pair_relation_symm {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    EllipticFunctionArithmetic.H.evaluation_pair_mem_relation S i k i' k' = EllipticFunctionArithmetic.H.evaluation_pair_mem_relation S i' k' i k := by
  unfold EllipticFunctionArithmetic.H.evaluation_pair_mem_relation
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem independent_of_over (h_loc_11658 : EllipticFunctionArithmetic.P.exists_embedding_of_dvd_discr) (blo_104 : EllipticFunctionArithmetic.J.polynomial_matrix_bound_1) (h_le_2766 : EllipticFunctionArithmetic.H.polynomial_derivative_bound) {n : ℕ} (C : FixedPairDecomposition n)
    (i k i' k' v1 v2 : Fin n)
    (h_loc_10636 : ∀ P : FinitePadicDifferentialData n, Over P C → Indep P (EllipticFunctionArithmetic.H.evaluation_pair_mem_relation C.S i k i' k'))
    (h_arg_5344 : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (h_arg_8906 : v1 ≠ i') (h_arg_7546 : v1 ≠ k')
    (h_arg_6182 : v2 ∈ C.S) (polynomial_span_condition_holds : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (pair_constraint_set C i k i' k' X).Finite ∧ ((pair_constraint_set C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, h_finite_41, h_arg_403, vanish_of_mul_vec_eq_zero, hV0, hcov⟩ := h_loc_11658 n C ⟨v1, h_arg_5344⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).Finite ∧
        ((EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    h_le_2766 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((h_arg_403 β hβ).2.1 k₀ hk₀).2)
      (h_loc_10636 β (h_arg_403 β hβ)) h_arg_5344 hv1 h_arg_8906 h_arg_7546 h_arg_6182 polynomial_span_condition_holds ε hε
  choose! Cb h_loc_3918 using hH
  set s : Finset (FinitePadicDifferentialData n) := h_finite_41.toFinset with hs
  refine ⟨(vanish_of_mul_vec_eq_zero.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    vanish_of_mul_vec_eq_zero ∪ ⋃ β ∈ s, (fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X with hW
  have hsub : pair_constraint_set C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (h_finite_41.mem_toFinset.2 hβ) ⟨u, compose_bounded_algebraic_correspondences blo_104 β i k i' k' X hu hN hN' hr hr', rfl⟩
  have h_mem_826 : ∀ β ∈ s, ((fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).Finite :=
    fun β hβ => ((h_loc_3918 β (h_finite_41.mem_toFinset.1 hβ) X hX).1).image _
  have h_mem_1007 : (⋃ β ∈ s, (fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => h_mem_826 β hβ
  have h_finite_114 : W.Finite := hV0.union h_mem_1007
  refine ⟨h_finite_114.subset hsub, ?_⟩
  have h1 : (pair_constraint_set C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub h_finite_114
  have h2 : W.ncard ≤ vanish_of_mul_vec_eq_zero.ncard +
      (⋃ β ∈ s, (fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := h_loc_3918 β (h_finite_41.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard ≤
        (EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard : ℝ)
        ≤ (EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((pair_constraint_set C i k i' k' X).ncard : ℝ) ≤ (vanish_of_mul_vec_eq_zero.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((pair_constraint_set C i k i' k' X).ncard : ℝ)
      ≤ (vanish_of_mul_vec_eq_zero.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => complex_coordinate_transform_1 (β.β u)) '' EllipticFunctionArithmetic.H.coordinate_comparison_set β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (vanish_of_mul_vec_eq_zero.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((vanish_of_mul_vec_eq_zero.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem no_polynomial_relation_off_exceptional_set (h_arg_13094 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) {n : ℕ} (C : FixedPairDecomposition n) (T : Fin n → Prop)
    (h_loc_15807 : ∀ a, T a → a ∉ C.S → ¬ IsCM_1 (C.c a))
    (h_loc_3178 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complex_polynomial_relation N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (h_le_3715 : b ∉ C.S) {M : ℕ} (hr : Bou_100 M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b h_le_3715 x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact h_loc_15807 a ha haS ((h_arg_13094 _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact h_loc_3178 a b ha hb haS h_le_3715 hab M hm

theorem exists_quartic_duplication_matrix (h_mem_999 : EllipticFunctionArithmetic.J.polynomial_symmetry_root_and_matrix_conditions) (h_arg_13094 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) {n : ℕ} (C : FixedPairDecomposition n) (T : Fin n → Prop)
    (h_loc_15807 : ∀ a, T a → a ∉ C.S → ¬ IsCM_1 (C.c a))
    (h_loc_3178 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complex_polynomial_relation N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (h_mem_1604 : T k) (h_loc_16010 : T i') (h_loc_22612 : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : Bou_100 N x i k) (hr' : Bou_100 N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (harnack_imaginary_part : a ≠ i') (polynomial_differentiation : a ≠ k') (haS : a ∉ C.S)
    (h_mem_1658 : v ∈ C.S) (wed_100 : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (hlo_120 : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have h_le_4924 : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ h_mem_1658)
  have hva : complex_polynomial_relation N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases wed_100 with rfl | rfl
    · exact absurd rfl hav
    · exact h_mem_999.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', h_loc_13830, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ complex_polynomial_relation N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, h_mem_999.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have h_loc_10628 : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases h_loc_23247 : v = a'
  · have commute_adjoin_of_commute_pow : IsCM_1 (x v) := (h_arg_13094 _).2 ⟨N', hrefl h_loc_23247, by rw [h_loc_23247] at h_loc_13830 ⊢; exact h_loc_13830⟩
    have h_loc_21824 : IsCM_1 (x a) := (h_mem_999.2.2 _ _ _ hva).1 commute_adjoin_of_commute_pow
    rw [hxa] at h_loc_21824
    exact h_loc_15807 a h_le_4924 haS h_loc_21824
  · have h_le_4858 : a' ∉ C.S := by
      intro h
      have h1 := hlo_120 a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact harnack_imaginary_part h
      · exact polynomial_differentiation h
    have h_le_8769 : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact harnack_imaginary_part h
      · exact polynomial_differentiation h
    obtain ⟨K, hK⟩ := h_mem_999.2.1 _ _ _ _ _ (h_mem_999.1 _ _ _ hva) h_loc_13830
    have h_loc_8140 : x a' = C.c a' := C.const a' h_le_4858 x hx
    rw [hxa, h_loc_8140] at hK
    exact h_loc_3178 a a' h_le_4924 h_loc_10628 haS h_le_4858 h_le_8769 K hK

theorem elliptic_correspondence_of_non_cm (h_mem_999 : EllipticFunctionArithmetic.J.polynomial_symmetry_root_and_matrix_conditions) (h_arg_13094 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) {n : ℕ} (C : FixedPairDecomposition n) (T : Fin n → Prop)
    (h_loc_15807 : ∀ a, T a → a ∉ C.S → ¬ IsCM_1 (C.c a))
    (h_loc_3178 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complex_polynomial_relation N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (h_mem_1604 : T k) (h_loc_16010 : T i') (h_loc_22612 : T k')
    (eva_108 : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : Bou_100 N x i k) (hr' : Bou_100 N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact no_polynomial_relation_off_exceptional_set h_arg_13094 C T h_loc_15807 h_loc_3178 hx hTi h_mem_1604 hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact no_polynomial_relation_off_exceptional_set h_arg_13094 C T h_loc_15807 h_loc_3178 hx h_loc_16010 h_loc_22612 hi hk hr'
  obtain ⟨v, h_mem_1658, wed_100⟩ := hA
  obtain ⟨w, h_loc_23872, hw⟩ := hB
  have h_mem_847 : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_loc_23872, hw⟩
  have h_mem_491 : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_mem_1658, wed_100⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply eva_108
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases curve_point_vanishing_of_fiber_hypotheses : i' = i ∨ i' = k
      · by_cases integer_ring_criterion_of_saturation : k' = i ∨ k' = k
        · exact four ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩
        · replace integer_ring_criterion_of_saturation := not_or.1 integer_ring_criterion_of_saturation
          have hS : k' ∉ C.S := fun h => by
            rcases h_mem_491 k' h (Or.inr rfl) with h' | h'
            · exact integer_ring_criterion_of_saturation.1 h'
            · exact integer_ring_criterion_of_saturation.2 h'
          exact exists_quartic_duplication_matrix h_mem_999 h_arg_13094 C T h_loc_15807 h_loc_3178 i' k' i k h_loc_16010 h_loc_22612 hTi h_mem_1604 hx hr' hr k' w
            (Or.inr rfl) integer_ring_criterion_of_saturation.1 integer_ring_criterion_of_saturation.2 hS h_loc_23872 hw (h_mem_491 w h_loc_23872 hw) h_mem_847
      · replace curve_point_vanishing_of_fiber_hypotheses := not_or.1 curve_point_vanishing_of_fiber_hypotheses
        have hS : i' ∉ C.S := fun h => by
          rcases h_mem_491 i' h (Or.inl rfl) with h' | h'
          · exact curve_point_vanishing_of_fiber_hypotheses.1 h'
          · exact curve_point_vanishing_of_fiber_hypotheses.2 h'
        exact exists_quartic_duplication_matrix h_mem_999 h_arg_13094 C T h_loc_15807 h_loc_3178 i' k' i k h_loc_16010 h_loc_22612 hTi h_mem_1604 hx hr' hr i' w
          (Or.inl rfl) curve_point_vanishing_of_fiber_hypotheses.1 curve_point_vanishing_of_fiber_hypotheses.2 hS h_loc_23872 hw (h_mem_491 w h_loc_23872 hw) h_mem_847
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases h_mem_847 k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact exists_quartic_duplication_matrix h_mem_999 h_arg_13094 C T h_loc_15807 h_loc_3178 i k i' k' hTi h_mem_1604 h_loc_16010 h_loc_22612 hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS h_mem_1658 wed_100 (h_mem_847 v h_mem_1658 wed_100) h_mem_491
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases h_mem_847 i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact exists_quartic_duplication_matrix h_mem_999 h_arg_13094 C T h_loc_15807 h_loc_3178 i k i' k' hTi h_mem_1604 h_loc_16010 h_loc_22612 hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS h_mem_1658 wed_100 (h_mem_847 v h_mem_1658 wed_100) h_mem_491

end

end EllipticFunctionArithmetic.E.IntegralMatrices_1

namespace EllipticFunctionArithmetic.E

open EllipticFunctionArithmetic

theorem elliptic_polynomial_relation_1 : polynomial_relation_condition_74 := by
  intro h_loc_11658 h_arg_11705 h_arg_14251 h_arg_7502 h_le_2766 n C i k i' k' eva_108 h_loc_10636 h_loc_15807 h_loc_3178 ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have h_loc_22111 : ∀ a, T a → a ∉ C.S → ¬ IsCM_1 (C.c a) := fun a ha haS => h_loc_15807 a (hT a ha) haS
  have h_ne_124 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ complex_polynomial_relation N (C.c a) (C.c b) := fun a b ha hb haS h_le_3715 hab =>
    h_loc_3178 a (hT a ha) b (hT b hb) haS h_le_3715 hab
  have hTi : T i := Or.inl rfl
  have h_mem_1604 : T k := Or.inr (Or.inl rfl)
  have h_loc_16010 : T i' := Or.inr (Or.inr (Or.inl rfl))
  have h_loc_22612 : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h1
    exact IntegralMatrices_1.independent_of_over h_loc_11658 h_arg_11705.2 h_le_2766 C i k i' k' v1 v2 h_loc_10636 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h2
    have h_loc_13232 : ∀ P : FinitePadicDifferentialData n, Over P C → Indep P (EllipticFunctionArithmetic.H.evaluation_pair_mem_relation C.S i' k' i k) := fun P hP => by
      rw [← IntegralMatrices_1.evaluation_pair_relation_symm]
      exact h_loc_10636 P hP
    obtain ⟨C0, analytic_geometry⟩ :=
      IntegralMatrices_1.independent_of_over h_loc_11658 h_arg_11705.2 h_le_2766 C i' k' i k v1 v2 h_loc_13232 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [IntegralMatrices_1.elliptic_pair_bound_symm]
    exact analytic_geometry X hX
  have hempty : ∀ X : ℝ, pair_constraint_set C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact IntegralMatrices_1.elliptic_correspondence_of_non_cm h_arg_14251 h_arg_7502.2.1 C T h_loc_22111 h_ne_124 i k i' k' hTi h_mem_1604 h_loc_16010 h_loc_22612 eva_108 h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end EllipticFunctionArithmetic.E
