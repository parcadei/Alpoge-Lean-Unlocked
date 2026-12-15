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
theorem eq_of_bilinear_lower_bound {x y : X} (hx : isi_100 x ^ 2 ≤ matrix_family_bilinear_form x y) (hy : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y :=
  dist_le_zero.1 (by nlinarith [MetricCone.dist_sq_eq_symm_integral x y, dist_nonneg (x := x) (y := y)])

variable [Had_100 X]
theorem pairing_self_add (x y : X) : matrix_family_bilinear_form x (x ⊞₂ y) = isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  have h := MetricCone.dist_sq_eq_symm_integral x (x ⊞₂ y)
  rw [MetricCone.dist_add_right_1, MetricCone.norm_add_sq_1] at h
  linarith

theorem add_left_comm_of_bilinear {x y z : X} (hx : matrix_family_bilinear_form x (y ⊞₂ z) ≤ matrix_family_bilinear_form x y + matrix_family_bilinear_form x z)
    (hy : matrix_family_bilinear_form y (x ⊞₂ z) ≤ matrix_family_bilinear_form y x + matrix_family_bilinear_form y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine eq_of_bilinear_lower_bound ?_ ?_ <;> linarith [pairing_box_add_of_opposite (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), pairing_box_add_of_opposite x y z,
    pairing_box_add_of_opposite (x ⊞₂ (y ⊞₂ z)) x z, pairing_self_add x (y ⊞₂ z), pairing_box_add_of_opposite y x (y ⊞₂ z), pairing_self_add y z,
    pairing_box_add_of_opposite z x (y ⊞₂ z), pairing_box_add_of_opposite z y z, pairing_self_eq_norm_sq z, norm_add_sq_1 x (y ⊞₂ z), norm_add_sq_1 y z,
    norm_add_sq_1 y (x ⊞₂ z), norm_add_sq_1 x z,
    matrix_family_pairing_comm x y, matrix_family_pairing_comm x z, matrix_family_pairing_comm y z, matrix_family_pairing_comm (x ⊞₂ (y ⊞₂ z)) x, matrix_family_pairing_comm (x ⊞₂ (y ⊞₂ z)) y,
    matrix_family_pairing_comm (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  (Q : GradedOperatorExpansion a)

def sq_le_sum_norm_pow_sq : ℝ := isi_100 (Q.F (e p 0)) ^ 2

private theorem shadow_map_add_pair (g : residue_linear_subgroup p) (z w : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (z ⊞₂ w) = a.adjoint_sub_eq_smul_imaginary_unit g z ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g w :=
  map_binary_sum _ _ z w


theorem residue_model_values_eq {d : finite_coordinate_space p} (hd : d ≠ 0) : isi_100 (Q.F d) ^ 2 = sq_le_sum_norm_pow_sq Q := by
  obtain ⟨g, hg, -⟩ := exists_translate_dist_sq (B := ⊥) (d := d) (by simpa using hd)
  rw [sq_le_sum_norm_pow_sq, ← hg, ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0)]
  exact congrArg (· ^ 2) (map_preserves_integral_test _ _ _)

theorem bilinear_form_nonneg {u v : finite_coordinate_space p} (hu : u ≠ 0) (wed_100 : v ≠ 0) : 0 ≤ matrix_family_bilinear_form (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ exists_branched_fibers_and_pullback u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.map_smul_of_ne_zero c u fun hc => wed_100 (by simp [hc]), MetricCone.pairing_self_eq_norm_sq]
    positivity
  obtain ⟨g, h0, h1⟩ := geodesic_functional_estimate hu huv
  rw [← h0, ← h1, ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 1), matrix_family_pairing_comm]
  exact ((map_preserves_bilinear_form_1 _ _ _ _).trans Q.residue_eq).ge

theorem flat {u v : finite_coordinate_space p} (wed_100 : v ≠ 0) (hu : u ∉ exists_branched_fibers_and_pullback v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := geodesic_functional_estimate wed_100 hu
  have := congrArg (a.adjoint_sub_eq_smul_imaginary_unit g) Q.add_independent_shear_invariant
  rwa [shadow_map_add_pair, shadow_map_add_pair, Q.equivariant_on_nonzero g _ fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h,
    Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 1), Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0),
    map_add, h0, h1] at this

inductive IndependentSum : GermExpressionBound p → M.F → Prop
  | bot : IndependentSum ⊥ 0
  | step {B x d} : IndependentSum B x → d ∉ B → IndependentSum (exists_branched_fibers_and_pullback d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : GermExpressionBound p} {x y ξ : M.F} {d : finite_coordinate_space p}
theorem coe_ne_zero_of_not_mem_prime_2 (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem exists_bounded_span_polynomial (Q : GradedOperatorExpansion a) (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : ∃ x, IndependentSum Q B x :=
  subspace_induction (P := fun D => ∃ x, IndependentSum Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace IndependentSum
theorem fin (h : IndependentSum Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : IndependentSum Q B x) (g : residue_linear_subgroup p) : IndependentSum Q (B.map g.1.toLinearMap) (a.adjoint_sub_eq_smul_imaginary_unit g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.adjoint_sub_eq_smul_imaginary_unit g 0 = 0 from cone_map_zero _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, shadow_map_add_pair,
      Q.equivariant_on_nonzero g d (coe_ne_zero_of_not_mem_prime_2 hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, h_loc_18223⟩ := mem_map.1 hm; rwa [← g.1.injective h_loc_18223])

theorem nor_100 (h : IndependentSum Q B x) {g : residue_linear_subgroup p} (hg : ∀ v ∈ B, g.1 v = v) : a.adjoint_sub_eq_smul_imaginary_unit g x = x := by
  induction h with
  | bot => exact cone_map_zero _ _
  | @step B x d h hd ih =>
    rw [shadow_map_add_pair, Q.equivariant_on_nonzero g d (coe_ne_zero_of_not_mem_prime_2 hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem distance_square_lower_bound (h : IndependentSum Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ matrix_family_bilinear_form ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ matrix_family_bilinear_form ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrank_sup_span_singleton_2 hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (coe_ne_zero_of_not_mem_prime_2 hd),
      ih fun w hw => ht w (mem_sup_right hw), pairing_box_add_of_opposite ξ (Q.F d) x]

theorem bilinear_form_nonneg_1 (h : IndependentSum Q B x) (hd : d ≠ 0) : 0 ≤ matrix_family_bilinear_form (Q.F d) x := by
  simpa using h.distance_square_lower_bound fun w _ hw => bilinear_form_nonneg Q hd hw

variable (hQ : Q.uniform_number_field_property_2)
include hQ
theorem ske_100 (h : IndependentSum Q B x) (hd : d ∉ B) : matrix_family_bilinear_form (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.bilinear_form_nonneg_1 (coe_ne_zero_of_not_mem_prime_2 hd))
  obtain ⟨g, hg, h_le_8549⟩ := exists_translate_dist_sq hd
  rw [← hg, ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← AdmissibleSubobjectAction.unit_action_apply (a := a) (x := x), ← mul_inv_cancel g,
    AdmissibleSubobjectAction.action_mul_apply_1]
  exact (map_preserves_bilinear_form_1 _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [h_le_8549] with n hn using (h.map g⁻¹).nor_100 hn

theorem norm_sq_eq_step_sum (h : IndependentSum Q B x) : isi_100 x ^ 2 = sq_le_sum_norm_pow_sq Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [norm_add_sq_1, ih, residue_model_values_eq Q (coe_ne_zero_of_not_mem_prime_2 hd), h.ske_100 hQ hd, finrank_sup_span_singleton_2 hd]
    ring

theorem swap {u v : finite_coordinate_space p} (h : IndependentSum Q C x) (hu : u ∉ C) (wed_100 : v ∉ exists_branched_fibers_and_pullback u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := coe_ne_zero_of_not_mem_prime_2 hu
  have height_cons_one_le_sum := coe_ne_zero_of_not_mem_prime_2 wed_100
  apply add_left_comm_of_bilinear
  · rw [(h.step hu).ske_100 hQ wed_100]
    linarith [bilinear_form_nonneg Q height_cons_one_le_sum hu0, h.bilinear_form_nonneg_1 height_cons_one_le_sum]
  · rw [(h.step fun h_loc_10226 => wed_100 (mem_sup_right h_loc_10226)).ske_100 hQ (nonmembership_sup_symm hu wed_100)]
    linarith [bilinear_form_nonneg Q hu0 height_cons_one_le_sum, h.bilinear_form_nonneg_1 hu0]

private theorem eq_of_independent_sum (h : IndependentSum Q B x) (lines : ∀ u ∈ B, u ≠ 0 → sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form x (Q.F u))
    (h' : IndependentSum Q B y) :
    x = y := by
  have := h'.distance_square_lower_bound lines
  exact eq_of_bilinear_lower_bound (by rwa [h.norm_sq_eq_step_sum hQ]) (by rwa [h'.norm_sq_eq_step_sum hQ])

theorem sq_norm_le_bilinear_form (h : IndependentSum Q B x) : ∀ d ∈ B, d ≠ 0 → sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, IndependentSum Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h wed_100 =>
  have := h.fin
  have height_cons_one_le_sum := coe_ne_zero_of_not_mem_prime_2 wed_100
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_sup_span_singleton_2 wed_100]
    linarith
  have iterate_growth_of_polynomial_relation : ∀ u Y, u ≠ 0 → sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form Y (Q.F w) → sq_le_sum_norm_pow_sq Q ≤ matrix_family_bilinear_form (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [matrix_family_pairing_comm] at hY ⊢
    linarith [pairing_box_add_of_opposite (Q.F w) (Q.F u) Y, bilinear_form_nonneg Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact iterate_growth_of_polynomial_relation v x height_cons_one_le_sum (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases exc_101 : t = 0
  · rw [exc_101, add_zero, Q.map_smul_of_ne_zero r v hr, matrix_family_pairing_comm, pairing_self_add, residue_model_values_eq Q height_cons_one_le_sum]
    linarith [h.bilinear_form_nonneg_1 height_cons_one_le_sum]
  by_cases hle : B ≤ exists_branched_fibers_and_pullback t
  · have hB : B = exists_branched_fibers_and_pullback t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := eq_of_independent_sum hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [box_zero_eq_top] using IndependentSum.bot.step (Q := Q) (d := t) (by simpa using exc_101))
    rw [hx, ← Q.map_smul_of_ne_zero r v hr,
      ← flat Q exc_101 fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      matrix_family_pairing_comm, pairing_self_add, residue_model_values_eq Q hw0]
    linarith [bilinear_form_nonneg Q hw0 exc_101]
  obtain ⟨w', h_arg_5487, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := exists_auxiliary_of_orbit_approximation hwt
  have h_le_170 : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := span_sup_inf_ker_eq h_arg_5487 h_le_170
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have h_mem_1693 : w' ∉ D := fun hm => h_le_170 (mem_inf.1 hm).2
  have h_loc_22464 : v ∉ D := fun hm => wed_100 (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := exists_bounded_span_polynomial Q D
  rw [eq_of_independent_sum hQ h (ih _ hlt h rfl) (hsup ▸ hz.step h_mem_1693), hz.swap hQ h_mem_1693 (by rwa [hsup])]
  refine iterate_growth_of_polynomial_relation w' _ (coe_ne_zero_of_not_mem_prime_2 h_mem_1693) (ih _ ?_ (hz.step h_loc_22464) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_sup_span_singleton_2 h_loc_22464, ← finrank_inf_ker_add_one h_arg_5487 h_le_170]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem plane_interpolation_bound (h : IndependentSum Q B x) (h' : IndependentSum Q B y) : x = y :=
  eq_of_independent_sum hQ h (h.sq_norm_le_bilinear_form hQ) h'

end IndependentSum

end Ari_102.PrimeLocalAnalysis.Top
