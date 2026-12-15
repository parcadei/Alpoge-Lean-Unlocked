import Mathlib
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.IdealOrderAtSmoothComap_M55916
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SmoothCenterHypotheses_M37205
import R.BddAboveOfOrderBound_M63285
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.BoundaryConditionOfIntersectionBounds_M41112
import R.BoundaryIdealFactorization_M28420
import R.NormalizedGapOfFactorization_M44066
import R.IntegralLieBracketBasis_M20838
import R.MonomialIdealFactorization_M04777
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

section local_section_analytic_derivative_condition

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def IdealBoundarySequence.controlled_transform_iterate (t : IdealBoundarySequence p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.extend_by_product i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      semilinear_degree_transfer ((IdealBoundarySequence.controlled_transform_iterate t N c i).comap (t.transition_map i)) (t.exists_nonzero_poly_vanishing_on_exceptional i) c

@[simp]
theorem IdealBoundarySequence.controlled_transform_iterate_zero (t : IdealBoundarySequence p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : IdealBoundarySequence.controlled_transform_iterate t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem IdealBoundarySequence.iterated_transform_succ (t : IdealBoundarySequence p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    IdealBoundarySequence.controlled_transform_iterate t N c (i + 1) =
      semilinear_degree_transfer ((IdealBoundarySequence.controlled_transform_iterate t N c i).comap (t.transition_map i)) (t.exists_nonzero_poly_vanishing_on_exceptional i) c :=
  rfl

def IdealBoundarySequence.tower_exceptional_transform (t : IdealBoundarySequence p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.extend_by_product i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      semilinear_degree_transfer ((IdealBoundarySequence.tower_exceptional_transform t M a c i).comap (t.transition_map i) * t.exists_nonzero_poly_vanishing_on_exceptional i ^ c)
        (t.exists_nonzero_poly_vanishing_on_exceptional i) a

@[simp]
theorem IdealBoundarySequence.iterated_transform_zero (t : IdealBoundarySequence p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : IdealBoundarySequence.tower_exceptional_transform t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem IdealBoundarySequence.exceptional_power_transform (t : IdealBoundarySequence p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    IdealBoundarySequence.tower_exceptional_transform t M a c (i + 1) =
      semilinear_degree_transfer ((IdealBoundarySequence.tower_exceptional_transform t M a c i).comap (t.transition_map i) * t.exists_nonzero_poly_vanishing_on_exceptional i ^ c)
        (t.exists_nonzero_poly_vanishing_on_exceptional i) a :=
  rfl

end local_section_analytic_derivative_condition

section h_arg_1461

theorem normalized_gap_basis_sup_pow {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (h_loc_11950 : ∀ x ∈ order_at_least_locus T.ideal T.mult, ideal_order_at N x ≤ (s : ℕ∞)) :
    (T.normalized_gap_of_factorization (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).theta_value_entry_nonvanishing ∧
      ∀ x : ↥T.scheme, ideal_order_at (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      ideal_order_at (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    order_sup_pow_le T.base T.structure_morphism_to_spec N T.ideal T.mult s h_loc_11950 x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : ideal_order_at T.ideal x = 0 := (ideal_order_zero_iff_not_mem_support T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ ideal_order_at (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (one_le_ideal_order_iff_mem_support (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [weighted_sum_order T.base T.structure_morphism_to_spec N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * ideal_order_at T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : is_admissible_center (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [admissible_center_iff]
    intro Z int_109 h_subset_17
    exact (admissible_center_iff T.ideal).1 hT.sheaf_membership_identity Z int_109 (h_subset_17.trans hsub)
  have h_loc_2456 : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           membership_eq := hT.membership_eq
           sheaf_membership_identity := hnz
           one_le_mult := h_loc_2456
           quasi_compact := hT.quasi_compact
           smooth := hT.smooth
           scheme_compatibility := hT.scheme_compatibility }, hle⟩

theorem reduction_of_residual_order_bound (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {M N : T.scheme.IdealSheafData} (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_loc_11950 : ∀ x ∈ order_at_least_locus T.ideal T.mult, ideal_order_at N x ≤ (s : ℕ∞))
    (t : IdealBoundarySequence T.structure_morphism_to_spec (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        IdealBoundarySequence.controlled_transform_iterate t N s i ^ T.mult ⊔
          IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i ^ s ∧
      MonomialIdealFactorization (t.boundary i) (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i)
        (IdealBoundarySequence.tower_exceptional_transform t M T.mult s i) (IdealBoundarySequence.controlled_transform_iterate t N s i) ∧
      ∀ x ∈ order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) T.mult,
        ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have h_loc_11145 : scheme_resolution_hypothesis.{u} := scheme_ideal_principle
  have h_loc_24468 : ideal_order_comap_off_support.{u} :=
    boundary_condition_of_intersection_bounds hG.scheme_data_4
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (normalized_gap_basis_sup_pow hT hs h_loc_11950).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = IdealBoundarySequence.controlled_transform_iterate t N s j ^ T.mult ⊔
          IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult j ^ s ∧
        MonomialIdealFactorization (t.boundary j) (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult j)
          (IdealBoundarySequence.tower_exceptional_transform t M T.mult s j) (IdealBoundarySequence.controlled_transform_iterate t N s j) ∧
        ∀ x ∈ order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult j) T.mult,
          ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.eq_zero_of_pderiv_closed, IdealBoundarySequence.controlled_transform_iterate_zero, IdealBoundarySequence.controlled_transform_zero,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
            Scheme.IdealSheafData.comap_pow]
        · rw [t.boundary_zero, IdealBoundarySequence.controlled_transform_zero, IdealBoundarySequence.iterated_transform_zero,
            IdealBoundarySequence.controlled_transform_iterate_zero]
          exact hsplit.boundary_condition_comap_iso t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ ideal_order_at (T.ideal.comap t.isoZero.hom) x :=
            (mem_order_at_least_locus _ _ _).1 hx
          rw [order_comap_eq] at h1
          have h2 := h_loc_11950 _ ((mem_order_at_least_locus _ _ _).2 h1)
          show ideal_order_at (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [order_comap_eq]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : ideal_morphism_condition (t.transition_map n) (t.center n) := t.transition_is_blowup n hn'
        have h_loc_16384 : pullback_ideal_sheaf (t.transition_map n) (t.center n) = t.exists_nonzero_poly_vanishing_on_exceptional n := by
          rw [IdealBoundarySequence.exceptional_ideal_eq_comap, ideal_sheaf_pullback_eq_comap]
        have h_loc_2457 : ideal_sheaf_condition_3 (t.exists_nonzero_poly_vanishing_on_exceptional n) := by
          rw [← h_loc_16384]
          exact pullback_ideal_sheaf_condition hbl
        have h_loc_13634 := SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate h_loc_11145 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (IdealBoundarySequence.boundary_structure_morphism t n) :=
          IdealBoundarySequence.smooth_boundary_morphism h_loc_11145 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (IdealBoundarySequence.boundary_structure_morphism t (n + 1)) :=
          IdealBoundarySequence.smooth_boundary_morphism h_loc_11145 hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.extend_by_product (n + 1)) :=
          IdealBoundarySequence.is_noetherian_extend_by_product h_loc_11145 hT' t (n + 1) hn
        have h_loc_14736 : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ IdealBoundarySequence.boundary_structure_morphism t n) := by
          rw [IdealBoundarySequence.boundary_structure_map_eq]
          exact t.smooth_boundary_strata n hn'
        have h_loc_21481 : boundary_resolution_condition (IdealBoundarySequence.boundary_structure_morphism t n) (t.center n) (t.boundary n) := by
          rw [IdealBoundarySequence.boundary_structure_map_eq]
          exact t.boundary_open_subscheme_property n hn'
        have hcos : order_at_least_locus (t.ideal n) (T.mult * s)
            = order_at_least_locus (IdealBoundarySequence.controlled_transform_iterate t N s n) s ∩
              order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact order_locus_sup_pow T.base (IdealBoundarySequence.boundary_structure_morphism t n) _ _ hm hs
        have h_mem_405 : ∀ x ∈ (t.center n).support,
            ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.invariant_boundary_lt_eq n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((mem_order_at_least_locus _ _ _).1 hx1.1)
        have h_loc_8148 : (↑(t.center n).support : Set ↥(t.extend_by_product n))
            ⊆ order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.invariant_boundary_lt_eq n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have hle_118 : IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          ideal_boundary_of_smooth_center (IdealBoundarySequence.boundary_structure_morphism t n) (t.center n) _ (t.boundary n)
            h_loc_21481 T.mult h_loc_8148
        have h_loc_241 : IdealBoundarySequence.controlled_transform_iterate t N s n ≤ t.center n ^ s := by
          refine ideal_boundary_of_smooth_center (IdealBoundarySequence.boundary_structure_morphism t n) (t.center n) _
            (t.boundary n) h_loc_21481 s ?_
          intro x hx
          exact (mem_order_at_least_locus _ _ _).2 (le_of_eq (h_mem_405 x hx).symm)
        have h_exists_8 : ∃ B : (t.extend_by_product (n + 1)).IdealSheafData, t.exists_nonzero_poly_vanishing_on_exceptional n ^ T.mult * B
            = (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n).comap (t.transition_map n) := by
          refine (h_loc_2457.pow T.mult).exists_adjoin_denominator ?_
          rw [← h_loc_16384]
          exact comap_le_pullback_pow (t.transition_map n) hle_118
        have h_exists_65 : ∃ B : (t.extend_by_product (n + 1)).IdealSheafData, t.exists_nonzero_poly_vanishing_on_exceptional n ^ s * B
            = (IdealBoundarySequence.controlled_transform_iterate t N s n).comap (t.transition_map n) := by
          refine (h_loc_2457.pow s).exists_adjoin_denominator ?_
          rw [← h_loc_16384]
          exact comap_le_pullback_pow (t.transition_map n) h_loc_241
        have h_loc_11256 : t.exists_nonzero_poly_vanishing_on_exceptional n ^ T.mult *
            IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult (n + 1)
            = (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n).comap (t.transition_map n) := by
          rw [IdealBoundarySequence.tower_transition_ideal_transform]
          exact pow_mul_quotient _ _ _ h_exists_8
        have h_loc_14305 : t.exists_nonzero_poly_vanishing_on_exceptional n ^ s * IdealBoundarySequence.controlled_transform_iterate t N s (n + 1)
            = (IdealBoundarySequence.controlled_transform_iterate t N s n).comap (t.transition_map n) := by
          rw [IdealBoundarySequence.iterated_transform_succ]
          exact pow_mul_quotient _ _ _ h_exists_65
        have h_loc_8972 : pullback_ideal_sheaf (t.transition_map n) (t.center n) ^ T.mult *
            IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult (n + 1)
            = (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n).comap (t.transition_map n) := by
          rw [h_loc_16384]
          exact h_loc_11256
        have h_loc_10007 : pullback_ideal_sheaf (t.transition_map n) (t.center n) ^ s *
            IdealBoundarySequence.controlled_transform_iterate t N s (n + 1)
            = (IdealBoundarySequence.controlled_transform_iterate t N s n).comap (t.transition_map n) := by
          rw [h_loc_16384]
          exact h_loc_14305
        have h_exists_210 : ∃ has_scaled_derivative_denominators : (t.extend_by_product (n + 1)).IdealSheafData,
            pullback_ideal_sheaf (t.transition_map n) (t.center n) ^ T.mult * has_scaled_derivative_denominators
              = (IdealBoundarySequence.tower_exceptional_transform t M T.mult s n).comap (t.transition_map n) *
                pullback_ideal_sheaf (t.transition_map n) (t.center n) ^ s :=
          resolution_condition_pullback hG _ h_loc_13634 (t.center n) h_loc_14736 h_loc_21481 _
            (t.transition_map n) hbl _ _ _ T.mult s ih2 h_loc_8148 h_mem_405 _ h_loc_8972 _ h_loc_10007
        have h_loc_12794 : t.exists_nonzero_poly_vanishing_on_exceptional n ^ T.mult * IdealBoundarySequence.tower_exceptional_transform t M T.mult s (n + 1)
            = (IdealBoundarySequence.tower_exceptional_transform t M T.mult s n).comap (t.transition_map n) *
              t.exists_nonzero_poly_vanishing_on_exceptional n ^ s := by
          rw [IdealBoundarySequence.exceptional_power_transform]
          refine pow_mul_quotient _ _ _ ?_
          obtain ⟨has_scaled_derivative_denominators, h_loc_4856⟩ := h_exists_210
          refine ⟨has_scaled_derivative_denominators, ?_⟩
          rw [← h_loc_16384]
          exact h_loc_4856
        have h_loc_17963 : pullback_ideal_sheaf (t.transition_map n) (t.center n) ^ T.mult *
            IdealBoundarySequence.tower_exceptional_transform t M T.mult s (n + 1)
            = (IdealBoundarySequence.tower_exceptional_transform t M T.mult s n).comap (t.transition_map n) *
              pullback_ideal_sheaf (t.transition_map n) (t.center n) ^ s := by
          rw [h_loc_16384]
          exact h_loc_12794
        refine ⟨?_, ?_, ?_⟩
        · have h_loc_19475 : t.exists_nonzero_poly_vanishing_on_exceptional n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.transition_map n) := by
            rw [← h_loc_16384]
            exact t.boundary_index_lt_1 n hn'
          have h_loc_16477 : t.exists_nonzero_poly_vanishing_on_exceptional n ^ (T.mult * s) * t.ideal (n + 1)
              = t.exists_nonzero_poly_vanishing_on_exceptional n ^ (T.mult * s) *
                (IdealBoundarySequence.controlled_transform_iterate t N s (n + 1) ^ T.mult ⊔
                  IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult (n + 1) ^ s) := by
            rw [h_loc_19475, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
              Scheme.IdealSheafData.comap_pow, ← h_loc_14305, ← h_loc_11256, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (h_loc_2457.pow (T.mult * s)).laurent_coefficient_bound h_loc_16477
        · rw [t.local_index_lt n hn']
          exact boundary_resolution_step_1 hG _ h_loc_13634 (t.center n) h_loc_14736 h_loc_21481 _
            (t.transition_map n) hbl _ _ _ T.mult s ih2 h_loc_8148 h_mem_405 _ h_loc_8972 _ h_loc_10007 _ h_loc_17963
        · intro x hx
          by_cases hxE : x ∈ (pullback_ideal_sheaf (t.transition_map n) (t.center n)).support
          · exact hG.normalized_gap_basis_bound_2 _ h_loc_13634 (t.center n) h_loc_14736 h_loc_21481 _
              (t.transition_map n) hbl _ s h_mem_405 _ h_loc_10007 x hxE
          · have hcs : order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.transition_map n) ⁻¹'
                  order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n) T.mult :=
              center_support_order_bound h_loc_24468 _ h_loc_13634 (t.center n) _ (t.transition_map n)
                hbl _ T.mult h_loc_8148 _ h_loc_8972 T.mult le_rfl
            have hxP : (t.transition_map n) x ∈
                order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult n) T.mult := hcs hx
            have h_loc_9346 := ih3 _ hxP
            have hoff := hG.scheme_data_4.local_construction_eq _ h_loc_13634 _
              (t.transition_map n) (t.center n) hbl x hxE (IdealBoundarySequence.controlled_transform_iterate t N s n)
            have h_loc_8203 : ideal_order_at ((IdealBoundarySequence.controlled_transform_iterate t N s n).comap (t.transition_map n)) x
                = ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s n) ((t.transition_map n) x) := hoff
            have hx0 : ideal_order_at (t.exists_nonzero_poly_vanishing_on_exceptional n) x = 0 := by
              rw [← h_loc_16384]
              exact (ideal_order_zero_iff_not_mem_support _ _).2 hxE
            have h_loc_1516 :
                ideal_order_at ((IdealBoundarySequence.controlled_transform_iterate t N s n).comap (t.transition_map n)) x
                  = ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s (n + 1)) x := by
              rw [← h_loc_14305, ideal_order_mul T.base (IdealBoundarySequence.boundary_structure_morphism t (n + 1)),
                ideal_order_pow T.base (IdealBoundarySequence.boundary_structure_morphism t (n + 1)), hx0, mul_zero, zero_add]
            rw [← h_loc_1516, h_loc_8203]
            exact h_loc_9346
  exact key i hi

theorem controlled_order_bound (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {M N : T.scheme.IdealSheafData} (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_loc_11950 : ∀ x ∈ order_at_least_locus T.ideal T.mult, ideal_order_at N x ≤ (s : ℕ∞))
    (t : IdealBoundarySequence T.structure_morphism_to_spec (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.extend_by_product i)) ⊆
        order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.extend_by_product (i + 1)).IdealSheafData,
        t.exists_nonzero_poly_vanishing_on_exceptional i ^ T.mult * A =
          (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i).comap (t.transition_map i)) ∧
      (∃ B : (t.extend_by_product (i + 1)).IdealSheafData,
        t.exists_nonzero_poly_vanishing_on_exceptional i ^ s * B =
          (IdealBoundarySequence.controlled_transform_iterate t N s i).comap (t.transition_map i)) ∧
      (∃ C : (t.extend_by_product (i + 1)).IdealSheafData,
        t.exists_nonzero_poly_vanishing_on_exceptional i ^ T.mult * C =
          (IdealBoundarySequence.tower_exceptional_transform t M T.mult s i).comap (t.transition_map i) *
            t.exists_nonzero_poly_vanishing_on_exceptional i ^ s) := by
  classical
  have h_loc_11145 : scheme_resolution_hypothesis.{u} := scheme_ideal_principle
  have h_le_5949 : (T.normalized_gap_of_factorization (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).theta_value_entry_nonvanishing :=
    (normalized_gap_basis_sup_pow hT hs h_loc_11950).1
  have h_loc_13319 : ((T.normalized_gap_of_factorization (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).hom_congruence_of_trace_nondegenerate t i).theta_value_entry_nonvanishing :=
    SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate h_loc_11145 h_le_5949 t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.boundary_structure_morphism i) :=
    IdealBoundarySequence.smooth_boundary_morphism h_loc_11145 h_le_5949 t i (le_of_lt hi)
  have h_loc_7548 : AlgebraicGeometry.IsNoetherian (t.extend_by_product (i + 1)) :=
    IdealBoundarySequence.is_noetherian_extend_by_product h_loc_11145 h_le_5949 t (i + 1) hi
  obtain ⟨h_arg_1464, h_arg_1358, h_arg_7109⟩ :=
    reduction_of_residual_order_bound hG hT hsplit hs h_loc_11950 t i (le_of_lt hi)
  have h_loc_16384 : t.exists_nonzero_poly_vanishing_on_exceptional i = pullback_ideal_sheaf (t.transition_map i) (t.center i) := by
    rw [IdealBoundarySequence.exceptional_ideal_eq_comap, ideal_sheaf_pullback_eq_comap]
  have hbl : ideal_morphism_condition (t.transition_map i) (t.center i) := t.transition_is_blowup i hi
  have h_loc_22575 : boundary_resolution_condition (t.boundary_structure_morphism i) (t.center i) (t.boundary i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact t.boundary_open_subscheme_property i hi
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.boundary_structure_morphism i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact t.smooth_boundary_strata i hi
  have key : ∀ x ∈ (t.center i).support,
      ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ ideal_order_at (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ ideal_order_at (t.ideal i) x :=
      (mem_order_at_least_locus _ _ _).1 (t.invariant_boundary_lt_eq i hi hx)
    rw [h_arg_1464, weighted_sum_order T.base (t.boundary_structure_morphism i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have h_loc_21736 : (s : ℕ∞) ≤ ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s i) x :=
      (enat_mul_le_mul_iff hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ ideal_order_at (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) x := by
      refine (enat_mul_le_mul_iff hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (h_arg_7109 x ((mem_order_at_least_locus _ _ _).2 h2')) h_loc_21736, h2'⟩
  have h_loc_8148 : (↑(t.center i).support : Set ↥(t.extend_by_product i)) ⊆
      order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (mem_order_at_least_locus _ _ _).2 (key x hx).2
  have h_mem_405 : (↑(t.center i).support : Set ↥(t.extend_by_product i)) ⊆
      order_at_least_locus (IdealBoundarySequence.controlled_transform_iterate t N s i) s := by
    intro x hx
    exact (mem_order_at_least_locus _ _ _).2 (le_of_eq (key x hx).1.symm)
  have hle_118 : IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    ideal_boundary_of_smooth_center (t.boundary_structure_morphism i) (t.center i)
      (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) (t.boundary i) h_loc_22575 T.mult h_loc_8148
  have h_loc_241 : IdealBoundarySequence.controlled_transform_iterate t N s i ≤ t.center i ^ s :=
    ideal_boundary_of_smooth_center (t.boundary_structure_morphism i) (t.center i)
      (IdealBoundarySequence.controlled_transform_iterate t N s i) (t.boundary i) h_loc_22575 s h_mem_405
  obtain ⟨B', hB', -⟩ := exists_unique_ideal_transform (t.transition_map i) (t.center i)
    (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) T.mult hbl hle_118
  obtain ⟨A', hA', -⟩ := exists_unique_ideal_transform (t.transition_map i) (t.center i)
    (IdealBoundarySequence.controlled_transform_iterate t N s i) s hbl h_loc_241
  obtain ⟨C', hC'⟩ := resolution_condition_pullback hG _ h_loc_13319
    (t.center i) eval2_smul_of_is_homogeneous h_loc_22575 (t.extend_by_product (i + 1)) (t.transition_map i) hbl
    (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i)
    (IdealBoundarySequence.tower_exceptional_transform t M T.mult s i)
    (IdealBoundarySequence.controlled_transform_iterate t N s i) T.mult s h_arg_1358 h_loc_8148
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, h_loc_8148, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [h_loc_16384]
    exact hB'
  · rw [h_loc_16384]
    exact hA'
  · rw [h_loc_16384]
    exact hC'

private theorem controlled_transform_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    IdealBoundarySequence.controlled_transform_1 s I m i
      = ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).ideal_transform_tower I m i := by
  induction i with
  | zero =>
      exact (SchemeTowerOver.ideal_transform_tower_zero ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver) I m).symm
  | succ n ih =>
      have h2 := SchemeTowerOver.tower_transform_step ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun h_arg_11653 : (s.extend_by_product n).IdealSheafData =>
          semilinear_degree_transfer (h_arg_11653.comap (s.transition_map n)) (s.exists_nonzero_poly_vanishing_on_exceptional n) m) ih

private theorem controlled_transform_comap {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (IdealBoundarySequence.controlled_transform_1 s I m i).comap (s.transition_map i)
      = (((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).ideal_transform_tower I m i).comap
          (((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).map i) :=
  congrArg (fun h_arg_11653 : (s.extend_by_product i).IdealSheafData => h_arg_11653.comap (s.transition_map i))
    (controlled_transform_eq s I m i)

theorem order_bound_on_locus_1 (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) {M N : T.scheme.IdealSheafData}
    (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_loc_11950 : ∀ x ∈ order_at_least_locus T.ideal T.mult, ideal_order_at N x ≤ (s : ℕ∞))
    (t : IdealBoundarySequence T.structure_morphism_to_spec (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers t).toSchemeTowerOver.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult
      T.boundary := by
  have homogeneous_component_eq_self_1 := (IdealSheafTowerWithProjections.compatible_tower_of_centers t).tower_ideal_conditions
  refine ⟨?_, ?_, homogeneous_component_eq_self_1.smooth_boundary_strata, homogeneous_component_eq_self_1.boundary_open_subscheme_property⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (controlled_order_bound hG hT hsplit hs h_loc_11950 t i hi').2.2.1
    exact ⟨A, hA.trans (controlled_transform_comap t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (controlled_order_bound hG hT hsplit hs h_loc_11950 t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ ideal_order_at (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) x :=
      (mem_order_at_least_locus _ _ _).1 (hsub hx)
    have he : ideal_order_at (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult i) x
        = ideal_order_at (((IdealSheafTowerWithProjections.compatible_tower_of_centers t).toSchemeTowerOver).ideal_transform_tower T.ideal T.mult i) x :=
      congrArg (fun h_arg_11653 : (t.extend_by_product i).IdealSheafData => ideal_order_at h_arg_11653 x)
        (controlled_transform_eq t T.ideal T.mult i)
    exact (mem_order_at_least_locus _ _ _).2 (he ▸ h1)

theorem order_bound_on_locus (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) {M N : T.scheme.IdealSheafData}
    (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_loc_11950 : ∀ x ∈ order_at_least_locus T.ideal T.mult, ideal_order_at N x ≤ (s : ℕ∞))
    (t : IdealBoundarySequence T.structure_morphism_to_spec (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.extend_by_product t.length) (t.boundary_structure_morphism t.length)
      (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult t.length) (t.boundary t.length)).theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal (t.boundary t.length)
        (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult t.length) =
        IdealBoundarySequence.controlled_transform_iterate t N s t.length ∧
      transform_ideal_sheaf_1 (t.boundary t.length)
        (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult t.length) =
        IdealBoundarySequence.tower_exceptional_transform t M T.mult s t.length := by
  have h_loc_18939 := (reduction_of_residual_order_bound hG hT hsplit hs h_loc_11950 t t.length le_rfl).2.1
  exact ⟨hG.boundary_adjusted_ideal_eq_of_unique _ hTop _ _ h_loc_18939, hG.monomial_part_eq_of_factorization _ hTop _ _ h_loc_18939⟩

theorem tower_order_bound (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {M N : T.scheme.IdealSheafData} (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_loc_11950 : ∀ x ∈ order_at_least_locus T.ideal T.mult, ideal_order_at N x ≤ (s : ℕ∞))
    (t : IdealBoundarySequence T.structure_morphism_to_spec (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : order_at_least_locus (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ order_at_least_locus (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult t.length) T.mult,
      ideal_order_at (IdealBoundarySequence.controlled_transform_iterate t N s t.length) x < (s : ℕ∞) := by
  classical
  have h_loc_11145 : scheme_resolution_hypothesis.{u} := scheme_ideal_principle
  have h_le_5949 : (T.normalized_gap_of_factorization (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).theta_value_entry_nonvanishing :=
    (normalized_gap_basis_sup_pow hT hs h_loc_11950).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.boundary_structure_morphism t.length) :=
    IdealBoundarySequence.smooth_boundary_morphism h_loc_11145 h_le_5949 t t.length le_rfl
  obtain ⟨h_loc_13933, -, -⟩ := reduction_of_residual_order_bound hG hT hsplit hs h_loc_11950 t t.length le_rfl
  rw [h_loc_13933] at hempty
  exact (order_locus_sup_empty_iff T.base (t.boundary_structure_morphism t.length)
      (IdealBoundarySequence.controlled_transform_iterate t N s t.length)
      (IdealBoundarySequence.controlled_transform_1 t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end h_arg_1461

end SchemeGeometry_7

end
