import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.WeierstrassReduction_3

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {characteristic_locus h_arg_11088 : Type} [Field characteristic_locus] [Field h_arg_11088] [DecidableEq characteristic_locus] [DecidableEq h_arg_11088]
  (φ : characteristic_locus →+* h_arg_11088) (l : characteristic_locus)
  (m : (MarkedLabel l).toAffine.Point →+ (MarkedLabel (φ l)).toAffine.Point)

def weierstrass_map_compatibility : Prop :=
  ∀ (x y : characteristic_locus) (h : (MarkedLabel l).toAffine.Nonsingular x y),
    ∃ h' : (MarkedLabel (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem point_coordinate_map (hm : weierstrass_map_compatibility φ l m) (P : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (m P) = φ (definable_exists_of_reindexing P) := by
  cases P with
  | zero =>
    show definable_exists_of_reindexing (m 0) = φ (definable_exists_of_reindexing (0 : (MarkedLabel l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem marked_points_map (hinj : Function.Injective m) (C : AddSubgroup (MarkedLabel l).toAffine.Point) :
    marked_points (φ l) (C.map m) = m '' marked_points l C := by
  simp only [marked_points, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem finite_marked_points_1 (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] : (marked_points l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (MarkedLabel l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem eval_map_parameter (x : characteristic_locus) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem derivative_eval_map (x : characteristic_locus) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem marked_points_sum_map (hm : weierstrass_map_compatibility φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (g : characteristic_locus → characteristic_locus) (g' : h_arg_11088 → h_arg_11088)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ marked_points (φ l) (C.map m), g' (definable_exists_of_reindexing T) = φ (∑ᶠ T ∈ marked_points l C, g (definable_exists_of_reindexing T)) := by
  rw [marked_points_map φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ marked_points l C, g (definable_exists_of_reindexing T)) = (φ : characteristic_locus →+ h_arg_11088) (∑ᶠ T ∈ marked_points l C, g (definable_exists_of_reindexing T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (finite_marked_points_1 l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [point_coordinate_map φ l m hm, hg]
  rfl

theorem subgroup_invariant_map_injective (hinj : Function.Injective m) (C : AddSubgroup (MarkedLabel l).toAffine.Point) :
    valuation_pow_degree_le_of_total_degree_le (φ l) (C.map m) = valuation_pow_degree_le_of_total_degree_le l C :=
  AddSubgroup.card_map_of_injective hinj

theorem map_matrix_subst_deriv (hm : weierstrass_map_compatibility φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (i : Fin 5) :
    has_deriv_at_matrix_subst (φ l) (C.map m) i = φ (has_deriv_at_matrix_subst l C i) := by
  have hsx : variable_degree_and_coeff_le (φ l) (C.map m) = φ (variable_degree_and_coeff_le l C) :=
    marked_points_sum_map φ l m hm hinj C id id (fun _ => rfl)
  have mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes (φ l) (C.map m) = φ (affine_height_le_of_pullback_vanishes l C) := by
    unfold affine_height_le_of_pullback_vanishes
    exact marked_points_sum_map φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (derivative_eval_map φ l)
  have height_pair_one : homogeneous_quotient_span_eq_iff (φ l) (C.map m) = φ (homogeneous_quotient_span_eq_iff l C) := by
    unfold homogeneous_quotient_span_eq_iff
    exact marked_points_sum_map φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, eval_map_parameter φ l, derivative_eval_map φ l])
  have ho : ((valuation_pow_degree_le_of_total_degree_le (φ l) (C.map m) : ℕ) : h_arg_11088) = φ (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) := by
    rw [subgroup_invariant_map_injective φ l m hinj C, map_natCast]
  have polynomial_differentiation : exists_adjoin_generator_smul_sq (φ l) = φ (exists_adjoin_generator_smul_sq l) := by simp [exists_adjoin_generator_smul_sq]
  fin_cases i
  · rfl
  · simp [has_deriv_at_matrix_subst, a, map_div₀, map_ofNat]
  · simp only [has_deriv_at_matrix_subst, P, p]
    rw [hsx, ho, polynomial_differentiation]; simp [map_div₀, map_ofNat]
  · simp only [has_deriv_at_matrix_subst, Q]
    rw [mem_base_of_mem_dvr_localizations, ho, polynomial_differentiation]; simp [map_div₀, map_ofNat]
  · simp only [has_deriv_at_matrix_subst, R]
    rw [mem_base_of_mem_dvr_localizations, height_pair_one, ho, polynomial_differentiation]; simp [map_div₀, map_ofNat]

theorem ideal_point_condition_map (hm : weierstrass_map_compatibility φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    polynomial_ideal_point_set_condition (φ l) (C.map m) = (polynomial_ideal_point_set_condition l C).map φ := by
  unfold polynomial_ideal_point_set_condition
  rw [marked_points_map φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (definable_exists_of_reindexing T)))
    (Polynomial.mapRingHom φ).toMonoidHom (finite_marked_points_1 l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [point_coordinate_map φ l m hm]
  simp

end Nat

theorem cyclic_subgroups_eq_of_card_eq {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end residue_matrix_condition_6.L.WeierstrassReduction_3
