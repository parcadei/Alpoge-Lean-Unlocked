module

public import P.ExistsResidueSpecialization_M07125
public import P.ExistsGeometricBoundOfGenerators_M21460

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]
theorem eq_of_bilinear_lower_bound {x y : X} (hx : isi_100 x ^ 2 ≤ matrix_family_bilinear_form x y) (hy : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_symm_integral]
  linarith
variable [Had_100 X]
theorem pairing_self_add (x y : X) : matrix_family_bilinear_form x (x ⊞₂ y) = isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  rw [matrix_family_bilinear_form, norm_add_sq_1, dist_add_right_1]; ring
theorem add_left_comm_of_bilinear {x y z : X} (hx : matrix_family_bilinear_form x (y ⊞₂ z) ≤ matrix_family_bilinear_form x y + matrix_family_bilinear_form x z) (hy : matrix_family_bilinear_form y (x ⊞₂ z) ≤ matrix_family_bilinear_form y x + matrix_family_bilinear_form y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, matrix_family_bilinear_form w x + matrix_family_bilinear_form w y + matrix_family_bilinear_form w z ≤ matrix_family_bilinear_form (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [pairing_box_add_of_opposite w x (y ⊞₂ z), pairing_box_add_of_opposite w y z, matrix_family_pairing_comm w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [pairing_self_eq_norm_sq] at h₁ h₂ h₃
  have h₄ := pairing_box_add_of_opposite (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := pairing_box_add_of_opposite (x ⊞₂ (y ⊞₂ z)) x z
  refine eq_of_bilinear_lower_bound ?_ ?_ <;> rw [norm_add_sq_1, norm_add_sq_1] <;> linarith [matrix_family_pairing_comm y x, matrix_family_pairing_comm z x, matrix_family_pairing_comm z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (Q : GradedOperatorExpansion a)

def sq_le_sum_norm_pow_sq : ℝ := isi_100 (Q.F (e p 0)) ^ 2
theorem residue_model_values_eq {d : finite_coordinate_space p} (hd : d ≠ 0) : isi_100 (Q.F d) ^ 2 = sq_le_sum_norm_pow_sq Q := by
  obtain ⟨g, hg, -⟩ := exists_translate_dist_sq (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test, sq_le_sum_norm_pow_sq]
theorem bilinear_form_nonneg {u v : finite_coordinate_space p} (hu : u ≠ 0) (wed_100 : v ≠ 0) : 0 ≤ matrix_family_bilinear_form (Q.F u) (Q.F v) := by
  by_cases h : u ∈ exists_branched_fibers_and_pullback v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.map_smul_of_ne_zero r v (left_ne_zero_of_smul hu), pairing_self_eq_norm_sq]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := geodesic_functional_estimate wed_100 h
    rw [← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 1), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, Q.residue_eq]
theorem flat {u v : finite_coordinate_space p} (wed_100 : v ≠ 0) (hu : u ∉ exists_branched_fibers_and_pullback v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := geodesic_functional_estimate wed_100 hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
  rw [← map_add, ← Q.equivariant_on_nonzero g _ ne, ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 1), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit,
    ← map_binary_sum, ← map_binary_sum, Q.add_independent_shear_invariant]

inductive IndependentSum : GermExpressionBound p → M.F → Prop
  | bot : IndependentSum ⊥ 0
  | step {B x d} : IndependentSum B x → d ∉ B → IndependentSum (exists_branched_fibers_and_pullback d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : GermExpressionBound p} {x y ξ : M.F} {d : finite_coordinate_space p}
theorem coe_ne_zero_of_not_mem_prime_2 (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem exists_bounded_span_polynomial (Q : GradedOperatorExpansion a) (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : ∃ x, IndependentSum Q B x :=
  subspace_induction (P := fun B => ∃ x, IndependentSum Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace IndependentSum
theorem fin (h : IndependentSum Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : IndependentSum Q B x) (g : residue_linear_subgroup p) : IndependentSum Q (B.map g.1.toLinearMap) (a.adjoint_sub_eq_smul_imaginary_unit g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, cone_map_zero]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_binary_sum]
    change IndependentSum Q _ (a.adjoint_sub_eq_smul_imaginary_unit g _ ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g _)
    rw [Q.equivariant_on_nonzero g _ (coe_ne_zero_of_not_mem_prime_2 hd)]
    exact ih.step (by simpa using hd)
theorem nor_100 (h : IndependentSum Q B x) {g : residue_linear_subgroup p} (hg : ∀ v ∈ B, g.1 v = v) : a.adjoint_sub_eq_smul_imaginary_unit g x = x := by
  induction h with
  | bot => exact cone_map_zero _ _
  | step _ hd ih =>
    rw [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_binary_sum]
    change a.adjoint_sub_eq_smul_imaginary_unit g _ ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g _ = _
    rw [Q.equivariant_on_nonzero g _ (coe_ne_zero_of_not_mem_prime_2 hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v wed_100 => hg v (mem_sup_right wed_100)]
theorem distance_square_lower_bound (h : IndependentSum Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ matrix_family_bilinear_form ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ matrix_family_bilinear_form ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_sup_span_singleton_2 hd]
    linarith [pairing_box_add_of_opposite ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (coe_ne_zero_of_not_mem_prime_2 hd)]
theorem bilinear_form_nonneg_1 (h : IndependentSum Q B x) (hd : d ≠ 0) : 0 ≤ matrix_family_bilinear_form (Q.F d) x := by
  simpa using h.distance_square_lower_bound fun u _ hu => bilinear_form_nonneg Q hd hu

variable (hQ : Q.uniform_number_field_property_2)
include hQ
theorem ske_100 (h : IndependentSum Q B x) (hd : d ∉ B) : matrix_family_bilinear_form (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.bilinear_form_nonneg_1 (coe_ne_zero_of_not_mem_prime_2 hd))
  obtain ⟨g, rfl, nonproportional_of_distinct_unit_residues⟩ := exists_translate_dist_sq hd
  have := hQ _ (nonproportional_of_distinct_unit_residues.mono fun n hn => (h.map g⁻¹).nor_100 hn)
  rwa [← map_preserves_bilinear_form_1 (a.hom g) (a.eta_100 g Unit), ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.action_mul_apply_1, mul_inv_cancel, AdmissibleSubobjectAction.unit_action_apply,
    Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0)] at this
theorem norm_sq_eq_step_sum (h : IndependentSum Q B x) : isi_100 x ^ 2 = sq_le_sum_norm_pow_sq Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [norm_add_sq_1, finrank_sup_span_singleton_2 hd, ih, h.ske_100 hQ hd, residue_model_values_eq Q (coe_ne_zero_of_not_mem_prime_2 hd)]
    ring
theorem swap {u v : finite_coordinate_space p} (h : IndependentSum Q C x) (hu : u ∉ C) (wed_100 : v ∉ exists_branched_fibers_and_pullback u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => wed_100 (mem_sup_right h)
  have u0 := coe_ne_zero_of_not_mem_prime_2 hu
  have v0 := coe_ne_zero_of_not_mem_prime_2 wed_100
  refine add_left_comm_of_bilinear ?_ ?_
  · rw [(h.step hu).ske_100 hQ wed_100]
    exact add_nonneg (bilinear_form_nonneg Q v0 u0) (h.bilinear_form_nonneg_1 v0)
  · rw [(h.step hv').ske_100 hQ (nonmembership_sup_symm hu wed_100)]
    exact add_nonneg (bilinear_form_nonneg Q u0 v0) (h.bilinear_form_nonneg_1 u0)
private theorem eq_of_independent_sum (h : IndependentSum Q B x) (lines : ∀ u ∈ B, u ≠ 0 → sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form x (Q.F u)) (h' : IndependentSum Q B y) :
    x = y := eq_of_bilinear_lower_bound (h.norm_sq_eq_step_sum hQ ▸ h'.distance_square_lower_bound lines) (h'.norm_sq_eq_step_sum hQ ▸ h'.distance_square_lower_bound lines)
theorem sq_norm_le_bilinear_form (h : IndependentSum Q B x) : ∀ d ∈ B, d ≠ 0 → sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, wed_100⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_sup_span_singleton_2 wed_100).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := coe_ne_zero_of_not_mem_prime_2 wed_100
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [matrix_family_pairing_comm]
  obtain rfl | tendsto_inv_pow_at_top_zero := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [pairing_box_add_of_opposite (Q.F u) (Q.F v) x, bilinear_form_nonneg Q d0 v0, lines u hu d0, matrix_family_pairing_comm x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.map_smul_of_ne_zero r v tendsto_inv_pow_at_top_zero, pairing_self_add, residue_model_values_eq Q v0, h.ske_100 hQ wed_100, add_zero]
  by_cases hB : B ≤ exists_branched_fibers_and_pullback u
  · obtain rfl : B = exists_branched_fibers_and_pullback u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.eq_of_independent_sum hQ lines (IndependentSum.bot.step (by simpa using u0)), box_zero_eq_top, ← Q.map_smul_of_ne_zero r v tendsto_inv_pow_at_top_zero,
      ← flat Q u0 (by simpa [smul_mem_iff _ tendsto_inv_pow_at_top_zero] using wed_100), pairing_self_add, residue_model_values_eq Q d0]
    exact le_add_of_nonneg_right (bilinear_form_nonneg Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, h_loc_17696, h_loc_8038⟩ := exists_auxiliary_of_orbit_approximation hwu
    have split := span_sup_inf_ker_eq hw (h_loc_17696 ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := exists_bounded_span_polynomial Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [h_loc_17696] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => wed_100 h.1
    have dim' : finrank (ZMod p) ↥(exists_branched_fibers_and_pullback v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(exists_branched_fibers_and_pullback v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_sup_span_singleton_2 hv', finrank_inf_ker_add_one hw (h_loc_17696 ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, h_loc_8038 u (mem_span_singleton_self u)⟩)) d0
    rw [h.eq_of_independent_sum hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ wed_100)]
    linarith [pairing_box_add_of_opposite (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), bilinear_form_nonneg Q d0 (coe_ne_zero_of_not_mem_prime_2 hw'),
      matrix_family_pairing_comm (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem plane_interpolation_bound (h : IndependentSum Q B x) (h' : IndependentSum Q B y) : x = y := h.eq_of_independent_sum hQ (h.sq_norm_le_bilinear_form hQ) h'
end IndependentSum

end Ari_102.PrimeLocalAnalysis.Top
