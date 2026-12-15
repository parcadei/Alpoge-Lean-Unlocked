module

public import P.Core_M84332
import P.ExistsFieldExtensionOfIntegral_M21307
import P.DifferentialCoverTransform_M35010
import P.PowUnit_M60539

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MatrixSpan_1
open Fin_101 int_102

variable {R : Type} [CommRing R]

section System
variable {M : int_102.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem matrix_action_difference_mem (t : Matrix κ κ M.admissible_endomorphisms) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - endomorphism_matrix_action t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.transform_submodule_1 (Matrix.fromCols (-t) 1)).exi_108
    (complexity_select_option R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.mem_selection_preimage_iff.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [endomorphism_matrix_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem exists_induced_quotient_map (hBA : B ≤ A) (t : Matrix κ κ M.admissible_endomorphisms) (hA : A.matrix_image_submodule t ≤ A) (hB : B.matrix_image_submodule t ≤ B) :
    ∃ g : (int_102.sq_le_sum_norm_pow_sq A B hBA).admissible_endomorphisms, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨endomorphism_matrix_action t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (int_102.sq_le_sum_norm_pow_sq A B hBA).W :=
    Submodule.mapQ _ _ ((endomorphism_matrix_action t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := matrix_action_difference_mem t B
  have exists_complementary_rank_minor : B.exists_complementary_rank_minor (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.mem_swapped_product_iff.1 hx _) (hB ⟨_, Sub.mem_swapped_product_iff.1 hx _, rfl⟩))
  have lift : product_index_submodule (induced_submodule_of_product hBA X) = X ⊓ A.exists_complementary_rank_minor _ := by
    rw [complementary_projection_eq_inf_sup, sup_eq_left.2 (le_inf exists_complementary_rank_minor (FiniteMatrices_1.complementary_minor_mono hBA))]
  refine ⟨⟨g, _, (induced_submodule_of_product hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := MeasuredSubspaces_1.differential_cover_transform (hBA := hBA) y
  refine (MeasuredSubspaces_1.quotient_tuple_mem_iff (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.mem_swapped_product_iff.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨endomorphism_matrix_action t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : Fin_101.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev exists_multiple_of_eigenvalue_mem (x : a.1) : (M.interval_rank_measure b a h).toint_102.W := Submodule.Quotient.mk x

theorem projection_eq_zero_iff_const_mem {x : a.1} : exists_multiple_of_eigenvalue_mem h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem mem_subspace_map_iff {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.interval_rank_measure b a h).toint_102.W} :
    y ∈ (interval_subspace_map h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => exists_multiple_of_eigenvalue_mem h x := by
  have key : ∀ x : a.1, (fun _ => exists_multiple_of_eigenvalue_mem h x) ∈ (interval_subspace_map h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (MeasuredSubspaces_1.quotient_tuple_mem_iff (hBA := h) (S := interval_subspace_map h Unit S) fun _ => x).trans
      ((FiniteMatrices_1.integral_iff_prime_contraction_eq (T := interval_subspace_map h Unit S) (x := x.1)).symm.trans ?_)
    rw [FiniteMatrices_1.lift_quotient_eq_inf_sup, Sub.pow_unit_1, Sub.pow_unit_1, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => exists_multiple_of_eigenvalue_mem h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def compatible_endomorphisms (f : M.toint_102.admissible_endomorphisms) (g : (M.interval_rank_measure b a h).toint_102.admissible_endomorphisms) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (exists_multiple_of_eigenvalue_mem h x) = exists_multiple_of_eigenvalue_mem h y

theorem exists_compatible_endomorphism_1 (f : M.toint_102.admissible_endomorphisms) (ha : a.transform_submodule f ≤ a) (hb : b.transform_submodule f ≤ b) : ∃ g, compatible_endomorphisms h f g := by
  have act : ∀ x : Unit → M.toint_102.W, endomorphism_matrix_action (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [endomorphism_matrix_apply]
  obtain ⟨g, hg⟩ := exists_induced_quotient_map h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (exists_multiple_of_eigenvalue_mem h) (Subtype.ext ((act x.1).trans e)))⟩

theorem endomorphism_ext_of_agree_on_generators {g g' : (M.interval_rank_measure b a h).toint_102.admissible_endomorphisms} (e : ∀ x, g.1 (exists_multiple_of_eigenvalue_mem h x) = g'.1 (exists_multiple_of_eigenvalue_mem h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem compatible_endomorphisms_algebra_map (r : R) : compatible_endomorphisms h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace compatible_endomorphisms
variable {h} {f f' : M.toint_102.admissible_endomorphisms} {g g' : (M.interval_rank_measure b a h).toint_102.admissible_endomorphisms}

theorem apply (hg : compatible_endomorphisms h f g) (ha : a.transform_submodule f ≤ a) (x : a.1) :
    g.1 (exists_multiple_of_eigenvalue_mem h x) = exists_multiple_of_eigenvalue_mem h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem plane_interpolation_bound (hg : compatible_endomorphisms h f g) (hg' : compatible_endomorphisms h f g') (ha : a.transform_submodule f ≤ a) : g = g' :=
  endomorphism_ext_of_agree_on_generators h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : compatible_endomorphisms h f g) (hg' : compatible_endomorphisms h f' g') (ha' : a.transform_submodule f' ≤ a) : compatible_endomorphisms h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : compatible_endomorphisms h f g) (hg' : compatible_endomorphisms h f' g') (ha : a.transform_submodule f ≤ a) (ha' : a.transform_submodule f' ≤ a) :
    compatible_endomorphisms h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem interval_map_transform_eq (hg : compatible_endomorphisms h f g) (ha : a.transform_submodule f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (interval_subspace_map h Unit S).transform_submodule g = interval_subspace_map h Unit (S.transform_submodule f) := by
  have bracket_cartan_lowering : S.transform_submodule f ≤ a := ((Sub.transform_submodule_galois_connection f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_subspace_map_iff h hS).1 hz
    exact (mem_subspace_map_iff h bracket_cartan_lowering).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (mem_subspace_map_iff h bracket_cartan_lowering).1 hy
    exact ⟨_, (mem_subspace_map_iff h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem valuation_bound_zero_iff (hg : compatible_endomorphisms h f g) (ha : a.transform_submodule f ≤ a) : g = 0 ↔ a.transform_submodule f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (projection_eq_zero_iff_const_mem h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => endomorphism_ext_of_agree_on_generators h fun x => (hg.apply ha x).trans ((projection_eq_zero_iff_const_mem h).2 (l ⟨x.1, x.2, rfl⟩))
end compatible_endomorphisms

end Ari_102.Pri_101.prime_power_bound_condition.MatrixSpan_1
