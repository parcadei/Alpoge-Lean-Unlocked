module

public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.ExistsIterateCloseToConstant_M15952
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone FiniteWeights_9
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

def reduction_relation (x y : ReductionCompatible W n) : Prop :=
  ∀ L L', siegel_uniformization_1 (exi_114 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem uniformization_shear_3 {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) :
    siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) :=
  hE.siegel_uniformization_add_right_function fun e => (s : ZMod (p ^ n)) * e

variable {x y z : ReductionCompatible W n}
theorem reduction_relation.smul (h : reduction_relation x y) (c : ℝ≥0) : reduction_relation (ReductionCompatible.mul c x) (ReductionCompatible.mul c y) :=
  fun L L' hL => by simp only [ReductionCompatible.mul]; rw [← smul_metric_cone_box, h L L' hL, smul_metric_cone_box]

theorem reduction_relation.gluing_sum_independent (h : reduction_relation x y) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂ = x (homogeneous_gluing_base_change E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (homogeneous_gluing_base_change E₁ E₂ (u + p)) ⊞₂ y E₂ = x (homogeneous_gluing_base_change E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : homogeneous_gluing_base_change E₁ E₂ (u + p) = fun ω => homogeneous_gluing_base_change E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [homogeneous_gluing_base_change]; push_cast; ring
    rw [e]; exact h _ _ (uniformization_shear_3 hE u)
  have key (t : ℤ) : x (homogeneous_gluing_base_change E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev prime_ideal_extension_step (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem reduction_relation.scaled_pair_sum_step (h : reduction_relation x y) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (s : ℤ) : scaled_pair_sum x y E₁ E₂ (prime_ideal_extension_step p s) = x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂ := by
  have e : projective_linear_combination (p := p) E₁ E₂ (prime_ideal_extension_step p s) = homogeneous_gluing_base_change E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [projective_linear_combination, homogeneous_gluing_base_change]
  simp only [scaled_pair_sum, e, projective_cases, prime_ideal_extension_step]
  exact h.gluing_sum_independent hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem reduction_relation.trans [W.IsDense] (h : reduction_relation x y) (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z)
    (h' : Le y z) : reduction_relation x z := by
  intro L L' hL
  obtain ⟨D, uD, finite_configuration_data⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) hL.1
  have U : siegel_uniformization_1 (exi_114 D (exi_114 L L')) := uniform_pair_iff.2 ⟨uD, hL, finite_configuration_data⟩
  let Isr_100 (b : ZMod (p ^ n)) : characteristic_locus → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let TorsionActionCompatibility (a c : ZMod (p ^ n)) : characteristic_locus → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have exi_200 (a b c) : siegel_uniformization_1 (exi_114 (Isr_100 b) (exi_114 (TorsionActionCompatibility a c) L')) :=
    U.comp (uniform_fibers_of_equiv
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (Isr_100 b) ⊞₂ (x (TorsionActionCompatibility a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (Isr_100 b) ⊞₂ x (TorsionActionCompatibility a c)) ⊞₂ z L' ∧
      y (Isr_100 b) ⊞₂ (z L' ⊞₂ x (TorsionActionCompatibility a c)) = (y (Isr_100 b) ⊞₂ z L') ⊞₂ x (TorsionActionCompatibility a c) := by
    obtain ⟨u, v, i⟩ := uniform_pair_iff.1 (exi_200 a b c)
    have fx := (hx.exists_base_coordinates_of_galois_stable_line v.exists_level_three_translate).mono (Z' := exi_114 (TorsionActionCompatibility a c) L') fun _ _ e => congrArg Prod.fst e
    have finite_of_separating_valuations := (hz.exists_base_coordinates_of_galois_stable_line v.snd).mono (Z' := exi_114 (TorsionActionCompatibility a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(indep_dist_and_assoc i (hy.preserved_under_nonneg_shift _ u) (hy.eqv.exists_base_coordinates_of_galois_stable_line u) fx finite_of_separating_valuations).2,
      (indep_dist_and_assoc i (hy.preserved_under_nonneg_shift _ u) (hy.eqv.exists_base_coordinates_of_galois_stable_line u) finite_of_separating_valuations fx).2⟩
  have h_loc_16252 (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := uniform_pair_iff.1 (exi_200 a b c)
    have e : TorsionActionCompatibility (a + p) (c + p * b) = fun ω => TorsionActionCompatibility a c ω + p * Isr_100 b ω := by
      funext ω; simp only [TorsionActionCompatibility, Isr_100]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, binary_sum_comm (y _), binary_sum_comm (y _), e,
      h (TorsionActionCompatibility a c) (Isr_100 b) (uniform_pair_iff.2 ⟨v.exists_level_three_translate, u, i'⟩)]
  have h_loc_4772 (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := uniform_pair_iff.1 (exi_200 a b c)
    have e : Isr_100 (b + 1) = fun ω => Isr_100 b ω + L' ω := by funext ω; simp only [Isr_100]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [binary_sum_comm (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (Isr_100 b) L' (uniform_pair_iff.2 ⟨u, hL.snd, i'⟩)]
  have m1 := h_loc_16252 0 0 p
  have dot_product_singleton_words := h_loc_4772 p 0 p
  have ad_cube_apply_eq_ad_apply := h_loc_16252 0 1 0
  have number_field_polynomial_data_2 := h_loc_4772 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
  obtain ⟨u, v, i⟩ := uniform_pair_iff.1 (exi_200 0 0 p)
  have pair_eq_code_of_equality := (hx.exists_base_coordinates_of_galois_stable_line (exi_200 0 0 0).snd.exists_level_three_translate).mono
      fun ω ω' (e : exi_114 (TorsionActionCompatibility 0 p) L' ω = exi_114 (TorsionActionCompatibility 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [TorsionActionCompatibility] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have sum_range_mul_projector := (hx.exists_base_coordinates_of_galois_stable_line v.exists_level_three_translate).mono (Z' := exi_114 (TorsionActionCompatibility 0 p) L') fun _ _ e => congrArg Prod.fst e
  have finite_of_separating_valuations := (hz.exists_base_coordinates_of_galois_stable_line v.snd).mono (Z' := exi_114 (TorsionActionCompatibility 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (indep_dist_and_assoc i (hy.preserved_under_nonneg_shift _ u) (hy.eqv.exists_base_coordinates_of_galois_stable_line u) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ sum_range_mul_projector _ finite_of_separating_valuations)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ pair_eq_code_of_equality _ finite_of_separating_valuations)).1
  simp only [T] at m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
  rw [← m1, ← dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, dist_self] at d
  have e1 : TorsionActionCompatibility 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [TorsionActionCompatibility]
  have e0 : TorsionActionCompatibility 0 0 = L := by funext ω; simp [TorsionActionCompatibility]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def filtration_data_of_injective_cast (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => prime_ideal_extension_step p (c i)

theorem fin_three_cast_injective_1 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => prime_ideal_extension_step p (c i) :=
  OnePoint.coe_injective.comp hc

theorem card_one_point_triple (hc : Function.Injective fun i => (c i : ZMod p)) : (filtration_data_of_injective_cast p c).card = k := by
  classical
  rw [filtration_data_of_injective_cast, Finset.card_image_of_injective _ (fin_three_cast_injective_1 hc), Finset.card_univ,
    Fintype.card_fin]

theorem exists_fixed_frame_representative_2 (s : ℤ) : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (prime_ideal_extension_step p s) = ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (padic_matrix_set_transform p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem periodic_family_of_injective_residues {M : Fin_101.{0} (padic_matrix_set_transform p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (prime_ideal_extension_step p (c i)) = z i) (s : ℤ) : int_109 p c z s = real_place_factor p (filtration_data_of_injective_cast p c) w (prime_ideal_extension_step p s) := by
  classical
  have hN : (filtration_data_of_injective_cast p c).map (exists_intermediate_field_with_indep_generators p) =
      Finset.univ.image fun i => ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    rw [filtration_data_of_injective_cast, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => exists_fixed_frame_representative_2 (c i)
  rw [int_109, real_place_factor, hN, exists_fixed_frame_representative_2]
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
  have ex : ∃ j, ((c j : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := ⟨i, rfl⟩
  have sta_101 : prime_ideal_extension_step p (c ex.choose) = prime_ideal_extension_step p (c i) :=
    (exists_intermediate_field_with_indep_generators p).injective (by rw [exists_fixed_frame_representative_2, exists_fixed_frame_representative_2, ex.choose_spec])
  have back : Function.invFun (exists_intermediate_field_with_indep_generators p) ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = prime_ideal_extension_step p (c i) := by
    rw [← exists_fixed_frame_representative_2]; exact Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w sta_101).trans (h i))

theorem small_residue_injective (hp : 7 ≤ p) : Function.Injective fun v => (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, polynomial_bound_by_sixth_power v < p := fun v => by fin_cases v <;> simp [polynomial_bound_by_sixth_power] <;> omega
  have inj : Function.Injective polynomial_bound_by_sixth_power := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem marked_residues_eq_projective_residues : filtration_data_of_injective_cast p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) = projective_residues p := by
  ext v; simp [filtration_data_of_injective_cast, projective_residues, prime_ideal_extension_step, polynomial_bound_by_sixth_power, Fin.exists_fin_succ, eq_comm]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
