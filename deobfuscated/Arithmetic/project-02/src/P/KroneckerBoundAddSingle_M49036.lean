import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem monomial_lift_bound (h : ∀ j, polynomial_family_relation (S j)) (α : J →₀ ℕ) : SamePowerClasses L Ω (norm_kronecker_eq_mul K S₀ S α) (is_algebraic_of_mem_adjoin_1 K S₀ + is_algebraic_of_mem_adjoin_1 K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [norm_kronecker_eq_mul, vanishing_bound_add, vanishing_bound_add, lift_monomial_product h α V hV]

omit [Algebra Ω F] in
theorem mem_local_family_of_mem_products (h₀ : polynomial_family_relation S₀) (h : ∀ j, polynomial_family_relation (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ prods_1 S₀ S α) : s ∈ exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ S α) V := by
  have n := polynomial_family_relation.witt_filtration_finset_prod Finset.univ fun j _ => (h j).pow (α j)
  have := matrix_lift_vanishing_bound (h₀.mul n) V hs
  rwa [vanishing_bound_mul h₀ n, ← vanishing_bound_add, ← monomial_lift_bound h α V hV] at this

theorem products_add_single (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    prods_1 S₀ S (α + Finsupp.single j 1) = prods_1 S₀ S α * S j := by
  simp only [prods_1, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem kronecker_bound_add_single (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    norm_kronecker_eq_mul K S₀ S (α + Finsupp.single j 1) = norm_kronecker_eq_mul K S₀ S α + is_algebraic_of_mem_adjoin_1 K (S j) := by
  rw [norm_kronecker_eq_mul, norm_kronecker_eq_mul, mono_add, mono_single_one, add_assoc]

theorem algebraic_coordinate_data_norm [IsCurveFunctionField Ω F] (h_loc_10133 : field_extension_parameter_condition) {E : is_metric_interpolant K → CartierDivisor Ω F} {l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, AdmissibleScale Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : AlgebraicCoordinateData L t y B (norm_kronecker_eq_mul K S₀ S α) := by
  have n := polynomial_family_relation.witt_filtration_finset_prod Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := monomial_lift_bound (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((absval_matrix_of_finite_lift (h j).1).add (absval_matrix_of_finite_lift n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (absval_matrix_of_finite_lift (h j).1) (absval_matrix_of_finite_lift n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, CartierDivisor.support_partial_degree_add]
  have h1 := ((h_loc_10133 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem finsupp_single_induction {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem evaluation_height_estimate : evaluation_height_bound_1 := by
  intro _ h_loc_10133 h_loc_10724 h_loc_17405 h_le_2504 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_loc_10724 L Ω K t x ht hx B hB F y hy
  have scale_cutoff_1 : ∀ j, polynomial_family_relation (S j) := fun j => (hW j).2.1
  choose a Z h_loc_11894 hmem using fun j => h_loc_17405 L Ω K t x ht hx B hB F y hy E l hL (S j) (scale_cutoff_1 j) (hW j).2.2.2.1 J S scale_cutoff_1
  choose C hC using fun j => h_le_2504 L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (h_loc_11894 j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K (S j)) -
    dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K (S j)) (is_algebraic_of_mem_adjoin_1 K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (h_loc_11894 j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := kronecker_bound_add_single (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (polynomial_family_relation.witt_filtration_finset_prod Finset.univ fun j _ => (scale_cutoff_1 j).pow (β j)) (algebraic_coordinate_data_norm h_loc_10133 hL hW j α)
    (fun V _ => by rw [e]) (monomial_lift_bound scale_cutoff_1 β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : norm_kronecker_eq_mul K S₀ S α = is_algebraic_of_mem_adjoin_1 K S₀ + mono (fun j => is_algebraic_of_mem_adjoin_1 K (S j)) β - is_algebraic_of_mem_adjoin_1 K (S j) := eq_sub_of_add_eq e.symm
  rw [e', norm_kronecker_eq_mul]
  generalize mono (fun j => is_algebraic_of_mem_adjoin_1 K (S j)) β = R at h3 ⊢
  simp only [dot_singleton_coordinate, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (is_algebraic_of_mem_adjoin_1 K (S j)) R,
    hB.symm (is_algebraic_of_mem_adjoin_1 K (S j)) (is_algebraic_of_mem_adjoin_1 K S₀)] at h3 h4 ⊢
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
