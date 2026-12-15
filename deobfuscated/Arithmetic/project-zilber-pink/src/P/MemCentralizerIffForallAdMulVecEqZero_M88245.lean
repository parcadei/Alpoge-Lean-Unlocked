import Mathlib
import P.WittCoordinateLift_M25747
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix
open _root_.finite_scale_index.Lie (exists_integral_commutator_expansion)

section
variable {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R]

theorem ad_add_8 (x x' : complex_coordinate_condition n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_scalar_mul (a : R) (x : complex_coordinate_condition n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem ad_apply_1 (x : complex_coordinate_condition n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem adjoint_bracket_eq_sum (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem ad_mul_ad_eq_double_sum (x x' : complex_coordinate_condition n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem ad_bracket_1 (x x' : complex_coordinate_condition n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [ad_mul_ad_eq_double_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have wed_100 : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, ad_apply_1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [ad_mul_ad_eq_double_sum, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, adjoint_bracket_eq_sum, Finset.smul_sum, smul_smul]
  have hd : ∀ v : complex_coordinate_condition n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [wed_100, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem killing_form_eq_trace_1 (x x' : complex_coordinate_condition n R) : x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [ad_mul_ad_eq_double_sum]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [scaled_mul_mem_filtration, Matrix.of_apply]
  ring

theorem symmetric_form_comm (x x' : complex_coordinate_condition n R) : x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ x' = x' ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ x := by
  rw [killing_form_eq_trace_1, killing_form_eq_trace_1, Matrix.trace_mul_comm]

theorem killing_form_invariant (x b c : complex_coordinate_condition n R) : x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ c := by
  rw [killing_form_eq_trace_1, killing_form_eq_trace_1, ad_bracket_1, ad_bracket_1]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem pairing_add_expansion {n : ℕ} (L' : IntegralLieBracket n) (v x x' : complex_coordinate_condition n ℚ) : v ⬝ᵥ scaled_mul_mem_filtration L' ℚ *ᵥ (x + x') = v ⬝ᵥ scaled_mul_mem_filtration L' ℚ *ᵥ x + v ⬝ᵥ scaled_mul_mem_filtration L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem rational_scaling_preserves_coordinates {n : ℕ} (p q r : ℤ) (evr_100 blm_100 def_100 : complex_coordinate_condition n ℤ) :
    prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (p • evr_100 + q • blm_100 + r • def_100) = (p : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 + (q : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero blm_100 + (r : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero def_100 := by
  ext i
  simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]

theorem pairing_vanishes_on_subspaces (D : IsHypersurfacePresentation) (Z E U : RootCorootAxioms D.n) (N N' N'' : ℕ)
    (def_101 : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0) (ist_100 : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0)
    (matrix_criterion_of_valuation_reduction : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0)
    (int_109 : D.subalgebra_compatibility Z N) (hE : D.subalgebra_compatibility E N') (hU : D.subalgebra_compatibility U N'') : D.subalgebra_compatibility (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := int_109
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨projection_eq_of_bracket_eq_zero, map_ring_bifiltration_exp_mul_exp⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [symmetric_form_comm]; exact def_101 b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [symmetric_form_comm]; exact ist_100 b hb a ha
  have mul_vec_eq_zero_of_det_ne_zero : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [symmetric_form_comm]; exact matrix_criterion_of_valuation_reduction b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) projection_eq_of_bracket_eq_zero, fun a => ?_⟩
  obtain ⟨evr_100, m1, shifted_commutator_sandwich_eq_zero⟩ := f1 a
  obtain ⟨blm_100, dot_product_singleton_words, mul_106⟩ := f2 a
  obtain ⟨def_100, ad_cube_apply_eq_ad_apply, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := map_ring_bifiltration_exp_mul_exp a
  refine ⟨((N' * N'' : ℕ) : ℤ) • evr_100 + ((N * N'' : ℕ) : ℤ) • blm_100 + ((N * N' : ℕ) : ℤ) • def_100, ?_, ?_⟩
  · rw [rational_scaling_preserves_coordinates]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right dot_product_singleton_words))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right ad_cube_apply_eq_ad_apply))
  · intro x hx
    obtain ⟨y, hy, nilpotent_ad_exp, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, commute_ad, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [rational_scaling_preserves_coordinates, pairing_add_expansion, pairing_add_expansion]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 + (((N * N'' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero blm_100 +
        (((N * N' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero def_100)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ xz = 0 := by
      have h1 := shifted_commutator_sandwich_eq_zero xz hxz
      have h2 := s1 _ dot_product_singleton_words _ hxz
      have h3 := s2 _ ad_cube_apply_eq_ad_apply _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 + (((N * N'' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero blm_100 +
        (((N * N' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero def_100)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ commute_ad = 0 := by
      have h1 := mul_106 commute_ad hxe
      have h2 := def_101 _ m1 _ hxe
      have h3 := mul_vec_eq_zero_of_det_ne_zero _ ad_cube_apply_eq_ad_apply _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 + (((N * N'' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero blm_100 +
        (((N * N' : ℕ) : ℤ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero def_100)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ nilpotent_ad_exp = 0 := by
      have h1 := ad_mul_vec_eq_inclusion_mul_ad_mul_projection nilpotent_ad_exp hxu
      have h2 := ist_100 _ m1 _ hxu
      have h3 := matrix_criterion_of_valuation_reduction _ dot_product_singleton_words _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def rational_to_real_vector_map (n : ℕ) : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n ℝ where
  toFun := cartier_operator_of_perfect_field
  map_add' x x' := by ext i; simp [cartier_operator_of_perfect_field]
  map_smul' a x := by ext i; simp [cartier_operator_of_perfect_field, Rat.smul_def]

theorem rational_coordinate_eq (x : complex_coordinate_condition n ℚ) : rational_to_real_vector_map n x = cartier_operator_of_perfect_field x := rfl

theorem rational_coordinates_eq_comp (x : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [cartier_operator_of_perfect_field]

theorem realification_span (s : Set (complex_coordinate_condition n ℚ)) : derivation_residue_set (Submodule.span ℚ s) = Submodule.span ℝ (cartier_operator_of_perfect_field '' s) := by
  unfold derivation_residue_set
  have h1 : (cartier_operator_of_perfect_field '' (Submodule.span ℚ s : Set (complex_coordinate_condition n ℚ))) = ((Submodule.span ℚ (rational_to_real_vector_map n '' s) : Submodule ℚ (complex_coordinate_condition n ℝ)) : Set (complex_coordinate_condition n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem finrank_real_span_eq (W : RootCorootAxioms n) : Module.finrank ℝ (derivation_residue_set W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → complex_coordinate_condition n ℚ := fun i => (b i : complex_coordinate_condition n ℚ)
  have wed_100 : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr wed_100
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : derivation_residue_set W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [realification_span, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem realification_mono {A B : RootCorootAxioms n} (h : A ≤ B) : derivation_residue_set A ≤ derivation_residue_set B :=
  Submodule.span_mono (Set.image_mono h)

theorem residue_set_sup (A B : RootCorootAxioms n) : derivation_residue_set (A ⊔ B) = derivation_residue_set A ⊔ derivation_residue_set B := by
  refine le_antisymm ?_ (sup_le (realification_mono le_sup_left) (realification_mono le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← rational_coordinate_eq, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem residue_set_inf (A B : RootCorootAxioms n) : derivation_residue_set (A ⊓ B) = derivation_residue_set A ⊓ derivation_residue_set B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (realification_mono inf_le_left) (realification_mono inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (derivation_residue_set A) (derivation_residue_set B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← residue_set_sup, finrank_real_span_eq, finrank_real_span_eq, finrank_real_span_eq] at h1
  rw [finrank_real_span_eq]
  omega

theorem residue_set_top_1 : derivation_residue_set (⊤ : RootCorootAxioms n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_real_span_eq, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem subobject_properties_and_mem (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.Sub (D.subobject_of_weighted_submodule y) ∧ y ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := by
  let S : Set (RootCorootAxioms D.n) := {U | D.Sub U ∧ y ∈ derivation_residue_set U}
  have top : (⊤ : RootCorootAxioms D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [residue_set_top_1]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, stable_subspace_of_commuting_span⟩ := (wellFounded_lt (α := RootCorootAxioms D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [residue_set_inf]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := stable_subspace_of_commuting_span _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra eva_108
      exact this (lt_of_le_of_ne inf_le_left eva_108)
    rw [← e]
    exact inf_le_right
  have hm : D.subobject_of_weighted_submodule y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R]

theorem ad_mul_vec_skew_1 (x x' : complex_coordinate_condition n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply_1, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem complexification_ad_mul_vec {n : ℕ} (L : IntegralLieBracket n) (x x' : complex_coordinate_condition n ℚ) :
    ad L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x') = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Matrix.mulVec, dotProduct, ad_apply_1]
  push_cast
  rfl

theorem eq_zero_of_block_vanishes {n : ℕ} {x : complex_coordinate_condition n ℚ} (h : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field] using this

theorem mem_centralizer_iff_forall_ad_mul_vec_eq_zero {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {z : complex_coordinate_condition D.n ℚ} : z ∈ D.exists_common_valuation_denominator U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold IsHypersurfacePresentation.exists_common_valuation_denominator
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem orthogonal_of_mem_complement (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (e b : complex_coordinate_condition D.n ℚ) (he : e ∈ D.exists_common_valuation_denominator U) (hb : b ∈ D.aev_100 U) :
    e ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := by
  unfold IsHypersurfacePresentation.aev_100 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [killing_form_invariant, ad_mul_vec_skew_1, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu wed_100 => rw [pairing_add_expansion, hu, wed_100, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem inf_orthogonal_eq_bot_1 (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (hU : satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral U)) : U ⊓ D.exists_common_valuation_denominator U = ⊥ := by
  have hz : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∀ b ∈ exists_uniform_bound_of_small_sq_integral (U ⊓ D.exists_common_valuation_denominator U), exists_integral_commutator_expansion D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold exists_uniform_bound_of_small_sq_integral at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold exists_uniform_bound_of_small_sq_integral at ha
      induction ha using Submodule.span_induction with
      | mem v wed_100 =>
        obtain ⟨v, wed_100, rfl⟩ := wed_100
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [complexification_ad_mul_vec, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp hw.2 v wed_100]
        ext i
        simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu wed_100 =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [ad_add_8, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu wed_100).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [ad_scalar_mul, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu wed_100 =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu wed_100).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : exists_uniform_bound_of_small_sq_integral (U ⊓ D.exists_common_valuation_denominator U) ≤ exists_uniform_bound_of_small_sq_integral U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (exists_uniform_bound_of_small_sq_integral (U ⊓ D.exists_common_valuation_denominator U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field w) ∈ exists_uniform_bound_of_small_sq_integral (U ⊓ D.exists_common_valuation_denominator U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (eq_zero_of_block_vanishes ((Submodule.mem_bot ℂ).mp this))

theorem weighted_submodule_le_sup (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (𝔢 U : RootCorootAxioms D.n) (hm' : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ (𝔢 ⊔ U)) (h_arg_11756 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.aev_100 (D.subobject_of_weighted_submodule y) ≤ 𝔢 ⊔ D.aev_100 U := by
  have hW : 𝔢 ⊔ U ≤ D.subobject_of_weighted_submodule y := by rw [hm']; exact le_sup_right
  have bounded_integral_weighted_coeff : ∀ z ∈ adjoint_conjugate_bracket_coordinates y, ∀ w ∈ D.subobject_of_weighted_submodule y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp (Submodule.mem_inf.mp (show z ∈ D.subobject_of_weighted_submodule y ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.aev_100 U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', lie_bracket_eq_zero_of_ne, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' lie_bracket_eq_zero_of_ne u hu).2
    rw [ad_add_8, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (h_arg_11756 e he e' lie_bracket_eq_zero_of_ne) (by unfold IsHypersurfacePresentation.aev_100; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.aev_100 (D.subobject_of_weighted_submodule y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [ad_mul_vec_skew_1, bounded_integral_weighted_coeff z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := bounded_integral_weighted_coeff z' hz' w (hW hw)
  rw [ad_add_8, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem compatibility_of_adjoint_conjugate (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) (hr : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 (D.subobject_of_weighted_submodule y)) (𝔢 U : RootCorootAxioms D.n)
    (hd : padic_operator_condition y U 𝔢) (hU : satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral U)) (N N' N'' : ℕ) (h1 : D.subalgebra_compatibility (adjoint_conjugate_bracket_coordinates y) N) (h2 : D.subalgebra_compatibility 𝔢 N')
    (h3 : D.subalgebra_compatibility U N'') : D.BoundedCoefficientFamily y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := subobject_properties_and_mem D y
  obtain ⟨hex, htU, hsum, center_eq_comap_1, -⟩ := hd
  obtain ⟨⟨⟨-, h_arg_11756, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_loc_5115, -⟩, -⟩ := htU
  have hm' : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have bounded_integral_weighted_coeff : ∀ z ∈ adjoint_conjugate_bracket_coordinates y, z ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.subobject_of_weighted_submodule y ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) from hz)).2
  have he : 𝔢 ≤ D.aev_100 (D.subobject_of_weighted_submodule y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.aev_100 (D.subobject_of_weighted_submodule y) := by rw [← hsum]; exact le_sup_right
  have def_101 : ∀ a ∈ adjoint_conjugate_bracket_coordinates y, ∀ b ∈ 𝔢, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    orthogonal_of_mem_complement D (D.subobject_of_weighted_submodule y) a b (bounded_integral_weighted_coeff a ha) (he hb)
  have ist_100 : ∀ a ∈ adjoint_conjugate_bracket_coordinates y, ∀ b ∈ U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    orthogonal_of_mem_complement D (D.subobject_of_weighted_submodule y) a b (bounded_integral_weighted_coeff a ha) (hu hb)
  have hbot := inf_orthogonal_eq_bot_1 D U hU
  have hdU : D.aev_100 U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_loc_5115 x hx x' hx')
  have matrix_criterion_of_valuation_reduction : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [ad_mul_vec_skew_1, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp (center_eq_comap_1 ha) b hb, neg_zero], mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp (center_eq_comap_1 ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.aev_100 U := weighted_submodule_le_sup D y 𝔢 U hm' h_arg_11756 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.exists_common_valuation_denominator U := Submodule.mem_inf.mpr ⟨hpU, center_eq_comap_1 hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact orthogonal_of_mem_complement D U a q (center_eq_comap_1 ha) hq
  refine ⟨D.subobject_of_weighted_submodule y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact pairing_vanishes_on_subspaces D _ _ _ N N' N'' def_101 ist_100 matrix_criterion_of_valuation_reduction h1 h2 h3

def rational_lie_subspace_condition : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 (D.subobject_of_weighted_submodule y)
def span_of_bounded_integral_adjoint_realizations : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y ∈ D.X,
  exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ Submodule.span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)}
def linear_representation_condition : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∃ 𝔢 U, padic_operator_condition (D := D) y U 𝔢
def invariant_subspace_condition : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ 𝔢 U, padic_operator_condition (D := D) y U 𝔢 → satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral 𝔢) ∧ satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral U)

theorem analytic_matrix_of_independence_1 : rational_lie_subspace_condition → span_of_bounded_integral_adjoint_realizations → linear_representation_condition → invariant_subspace_condition → analytic_matrix_condition_2 := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      compatibility_of_adjoint_conjugate D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem cast_rational_pairing (u v : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ cartier_operator_of_perfect_field v = ((u ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem scalar_extension_preserves_bracket (x x' : complex_coordinate_condition n ℚ) : ad L ℝ (cartier_operator_of_perfect_field x) *ᵥ cartier_operator_of_perfect_field x' = cartier_operator_of_perfect_field (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [cartier_operator_of_perfect_field, Matrix.mulVec, dotProduct, ad_apply_1]
  push_cast
  rfl

theorem ad_residue_mem (V W : RootCorootAxioms n) (T : Submodule ℝ (complex_coordinate_condition n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, cartier_operator_of_perfect_field (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ derivation_residue_set V, ∀ b ∈ derivation_residue_set W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold derivation_residue_set at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold derivation_residue_set at ha
    induction ha using Submodule.span_induction with
    | mem v wed_100 =>
      obtain ⟨v, wed_100, rfl⟩ := wed_100
      rw [scalar_extension_preserves_bracket]
      exact h v wed_100 w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu wed_100 => rw [ad_add_8, Matrix.add_mulVec]; exact T.add_mem hu wed_100
    | smul c u _ hu => rw [ad_scalar_mul, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu wed_100 => rw [Matrix.mulVec_add]; exact T.add_mem hu wed_100
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem ad_derivation (y a b : complex_coordinate_condition n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [ad_bracket_1, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem killing_orthogonal_vector_zero (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) (V : RootCorootAxioms D.n)
    (hV : ∀ x ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ x ∈ derivation_residue_set V) (u : complex_coordinate_condition D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have coefficient_linear_map_3 : ∀ w ∈ derivation_residue_set V, cartier_operator_of_perfect_field u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold derivation_residue_set at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, wed_100, rfl⟩ := hw
      rw [cast_rational_pairing, h0 v wed_100, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : cartier_operator_of_perfect_field u ∈ derivation_residue_set V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (derivation_residue_set V).add_mem hcu ((derivation_residue_set V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra eva_108
  have hx : cartier_operator_of_perfect_field u ≠ 0 := by
    intro h
    apply eva_108
    ext i
    have := congrFun h i
    simpa [cartier_operator_of_perfect_field] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, coefficient_linear_map_3 _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem associated_real_space_adjoint_stable (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : ∀ x ∈ derivation_residue_set (D.subobject_of_weighted_submodule y), ad D.L ℝ y *ᵥ x ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := by
  obtain ⟨hsub, hrs⟩ := subobject_properties_and_mem D y
  have h_le_8841 : ∀ x ∈ D.subobject_of_weighted_submodule y, ∀ x' ∈ D.subobject_of_weighted_submodule y, cartier_operator_of_perfect_field (ad D.L ℚ x *ᵥ x') ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => ad_residue_mem D.L _ _ (derivation_residue_set (D.subobject_of_weighted_submodule y)) h_le_8841 y hrs x hx

theorem subobject_derivation_closure (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : ∀ x ∈ derivation_residue_set (D.aev_100 (D.subobject_of_weighted_submodule y)), ad D.L ℝ y *ᵥ x ∈ derivation_residue_set (D.aev_100 (D.subobject_of_weighted_submodule y)) := by
  set M := D.subobject_of_weighted_submodule y with h_arg_5284
  have h_loc_21741 := associated_real_space_adjoint_stable D y
  have h_loc_16688 : D.aev_100 M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, cartier_operator_of_perfect_field (ad D.L ℚ x *ᵥ x') ∈ derivation_residue_set (D.aev_100 M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [h_loc_16688]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [h_loc_16688, realification_span] at hx
  rw [h_loc_16688, realification_span]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← scalar_extension_preserves_bracket, ad_derivation]
    have hca : cartier_operator_of_perfect_field a ∈ derivation_residue_set M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : cartier_operator_of_perfect_field b ∈ derivation_residue_set M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := realification_span (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← h_loc_16688] at e
    rw [← e]
    exact (derivation_residue_set (D.aev_100 M)).add_mem (ad_residue_mem D.L M M _ hgd _ hca _ (h_loc_21741 _ hcb))
      (ad_residue_mem D.L M M _ hgd _ (h_loc_21741 _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu wed_100 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu wed_100
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem centralizer_mem_associated_space (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : ∀ z ∈ adjoint_conjugate_bracket_coordinates y, z ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.subobject_of_weighted_submodule y ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) from hz)).2

theorem centralizer_intersection_trivial (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) : adjoint_conjugate_bracket_coordinates y ⊓ D.aev_100 (D.subobject_of_weighted_submodule y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (killing_orthogonal_vector_zero D y hy _ (subobject_derivation_closure D y) u hu2
    fun v wed_100 => orthogonal_of_mem_complement D (D.subobject_of_weighted_submodule y) u v (centralizer_mem_associated_space D y u hu1) wed_100)

theorem lie_subspace_independence : rational_lie_subspace_condition := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := subobject_properties_and_mem D y
  have h_loc_21741 := associated_real_space_adjoint_stable D y
  have h_diff_64 := centralizer_intersection_trivial D y hy
  set M := D.subobject_of_weighted_submodule y with h_arg_5284
  have h_loc_16688 : D.aev_100 M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have h_loc_23842 : D.aev_100 M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have h_le_8236 : adjoint_conjugate_bracket_coordinates y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.subobject_of_weighted_submodule y ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) from hz)).1
  let B := Matrix.toBilin' (scaled_mul_mem_filtration D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.aev_100 M) ≤ adjoint_conjugate_bracket_coordinates y := by
    intro u hu
    obtain ⟨h_mem_1160, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.aev_100 M, u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v = 0 := by
      intro v wed_100
      have : Matrix.toBilin' (scaled_mul_mem_filtration D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v wed_100
      rw [Matrix.toBilin'_apply'] at this
      rw [symmetric_form_comm]
      exact this
    refine Submodule.mem_inf.mpr ⟨h_mem_1160, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mpr fun a ha => ?_⟩
    refine killing_orthogonal_vector_zero D y hy M h_loc_21741 _ (hsub a ha u h_mem_1160) fun b hb => ?_
    rw [ad_mul_vec_skew_1, neg_dotProduct, ← killing_form_invariant, ho _ (by rw [h_loc_16688]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.aev_100 M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ adjoint_conjugate_bracket_coordinates y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (adjoint_conjugate_bracket_coordinates y) (D.aev_100 M)
  rw [h_diff_64, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have map_ring_bifiltration_exp_mul_exp : D.n ≤ Module.finrank ℚ (D.aev_100 M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.aev_100 M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have lie_bracket_matrix_intertwine : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have bracket_eq_zero_of_fixed : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(adjoint_conjugate_bracket_coordinates y) := Submodule.finrank_mono hK'
  have hle : adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 M ≤ M := sup_le h_le_8236 h_loc_23842
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem bracket_mem_of_invariance {n : ℕ} (L : IntegralLieBracket n) (V W : RootCorootAxioms n) (T : Submodule ℂ (complex_coordinate_condition n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral V, ∀ b ∈ exists_uniform_bound_of_small_sq_integral W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold exists_uniform_bound_of_small_sq_integral at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold exists_uniform_bound_of_small_sq_integral at ha
    induction ha using Submodule.span_induction with
    | mem v wed_100 =>
      obtain ⟨v, wed_100, rfl⟩ := wed_100
      rw [complexification_ad_mul_vec]
      exact h v wed_100 w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu wed_100 => rw [ad_add_8, Matrix.add_mulVec]; exact T.add_mem hu wed_100
    | smul c u _ hu => rw [ad_scalar_mul, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu wed_100 => rw [Matrix.mulVec_add]; exact T.add_mem hu wed_100
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem complex_span_is_lie_subalgebra (D : IsHypersurfacePresentation) (V : RootCorootAxioms D.n) (hV : D.Sub V) : finite_scale_index.Lie.Sub D.L (exists_uniform_bound_of_small_sq_integral V) := fun a ha b hb =>
  bracket_mem_of_invariance D.L V V (exists_uniform_bound_of_small_sq_integral V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def paired_invariant_subspace_vanishing : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ 𝔢 U, padic_operator_condition (D := D) y U 𝔢 →
  (∀ I ≤ exists_uniform_bound_of_small_sq_integral 𝔢, (∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔢, ∀ b ∈ I, exists_integral_commutator_expansion D.L ℂ a b ∈ I) → (∀ a ∈ I, com_120 D.L a I) → I = ⊥) ∧
  (∀ I ≤ exists_uniform_bound_of_small_sq_integral U, (∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∀ b ∈ I, exists_integral_commutator_expansion D.L ℂ a b ∈ I) → (∀ a ∈ I, com_120 D.L a I) → I = ⊥)

theorem matrix_independence_of_family (h : paired_invariant_subspace_vanishing) : invariant_subspace_condition := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, h_arg_11756, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_loc_5115, -⟩, -⟩ := htU
  exact ⟨⟨complex_span_is_lie_subalgebra D 𝔢 h_arg_11756, h2.1⟩, ⟨complex_span_is_lie_subalgebra D U h_loc_5115, h2.2⟩⟩

theorem analytic_matrix_of_family (hz : span_of_bounded_integral_adjoint_realizations) (he : linear_representation_condition) (hk : paired_invariant_subspace_vanishing) : analytic_matrix_condition_2 :=
  analytic_matrix_of_independence_1 lie_subspace_independence hz he (matrix_independence_of_family hk)

theorem invariant_real_span_adjoint_stable (D : IsHypersurfacePresentation) (V : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) (h : D.lie_subspace_compatible V y) : ∀ x ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ x ∈ derivation_residue_set V := by
  intro x hx
  unfold derivation_residue_set at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, wed_100, rfl⟩ := hw
    exact h.2.2 v wed_100
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu wed_100 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu wed_100
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem le_derivation_closure (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) (𝔢 U : RootCorootAxioms D.n) (hd : padic_operator_condition y U 𝔢) :
    U ⊓ D.exists_common_valuation_denominator U = ⊥ ∧ 𝔢 ⊓ D.exists_common_valuation_denominator 𝔢 = ⊥ ∧ U ≤ D.aev_100 U ∧ 𝔢 ≤ D.aev_100 𝔢 := by
  have hr := lie_subspace_independence D y hy
  have h_diff_64 := centralizer_intersection_trivial D y hy
  obtain ⟨hsub, -⟩ := subobject_properties_and_mem D y
  obtain ⟨hex, htU, hsum, center_eq_comap_1, -⟩ := hd
  obtain ⟨⟨⟨-, h_arg_11756, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_loc_5115, -⟩, -⟩ := htU
  have hm' : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have h_loc_23842 : D.aev_100 (D.subobject_of_weighted_submodule y) ≤ D.subobject_of_weighted_submodule y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.aev_100 (D.subobject_of_weighted_submodule y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.aev_100 (D.subobject_of_weighted_submodule y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [ad_mul_vec_skew_1, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp (center_eq_comap_1 ha) b hb, neg_zero], mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp (center_eq_comap_1 ha) b hb⟩
  have key : ∀ c ∈ D.aev_100 (D.subobject_of_weighted_submodule y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ adjoint_conjugate_bracket_coordinates y := by
      refine Submodule.mem_inf.mpr ⟨h_loc_23842 hcd, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, lie_bracket_eq_zero_of_ne, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [ad_mul_vec_skew_1, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp (centralizer_mem_associated_space D y z hz) c (h_loc_23842 hcd), neg_zero]
      rw [ad_add_8, ad_add_8, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e lie_bracket_eq_zero_of_ne, h2 u hu', add_zero, add_zero]
    have : c ∈ adjoint_conjugate_bracket_coordinates y ⊓ D.aev_100 (D.subobject_of_weighted_submodule y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [h_diff_64] at this
    exact (Submodule.mem_bot ℚ).mp this
  have h_loc_11205 : U ⊓ D.exists_common_valuation_denominator U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, nor_101⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp nor_101 b hb))
  have block_matrix_complexity_bound : 𝔢 ⊓ D.exists_common_valuation_denominator 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, nor_101⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mp nor_101 a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.aev_100 U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_loc_5115 x hx x' hx')
  have h_loc_4519 : D.aev_100 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_arg_11756 x hx x' hx')
  refine ⟨h_loc_11205, block_matrix_complexity_bound, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.aev_100 U := weighted_submodule_le_sup D y 𝔢 U hm' h_arg_11756 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.exists_common_valuation_denominator U := Submodule.mem_inf.mpr ⟨hpU, center_eq_comap_1 hp⟩
    rw [h_loc_11205] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have par_101 : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have nor_101 : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.aev_100 𝔢 := weighted_submodule_le_sup D y U 𝔢 par_101 h_loc_5115 nor_101 (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have h_loc_19534 : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (h_loc_4519 hq)
    have : p ∈ 𝔢 ⊓ D.exists_common_valuation_denominator 𝔢 := Submodule.mem_inf.mpr ⟨h_loc_19534, mem_centralizer_iff_forall_ad_mul_vec_eq_zero.mpr fun a ha => (hc a ha p hp).1⟩
    rw [block_matrix_complexity_bound] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def invariant_subspace_vanishing_of_ad_stable : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ V : RootCorootAxioms D.n, D.Sub V → (∀ x ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ x ∈ derivation_residue_set V) →
  V ≤ D.aev_100 V → V ⊓ D.exists_common_valuation_denominator V = ⊥ → ∀ I ≤ exists_uniform_bound_of_small_sq_integral V, (∀ a ∈ exists_uniform_bound_of_small_sq_integral V, ∀ b ∈ I, exists_integral_commutator_expansion D.L ℂ a b ∈ I) → (∀ a ∈ I, com_120 D.L a I) → I = ⊥

theorem family_independence_of_matrix (h : invariant_subspace_vanishing_of_ad_stable) : paired_invariant_subspace_vanishing := by
  intro D y hy 𝔢 U hd
  obtain ⟨h_loc_11205, block_matrix_complexity_bound, monomial_unit, pE⟩ := le_derivation_closure D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨h_loc_10796, -⟩, -⟩ := hex
  obtain ⟨h_ne_zero_562, -⟩ := htU
  exact ⟨h D y hy 𝔢 h_loc_10796.2.1 (invariant_real_span_adjoint_stable D 𝔢 y h_loc_10796) pE block_matrix_complexity_bound, h D y hy U h_ne_zero_562.2.1 (invariant_real_span_adjoint_stable D U y h_ne_zero_562) monomial_unit h_loc_11205⟩

theorem analytic_matrix_of_independence (hz : span_of_bounded_integral_adjoint_realizations) (he : linear_representation_condition) (hs : invariant_subspace_vanishing_of_ad_stable) : analytic_matrix_condition_2 := analytic_matrix_of_family hz he (family_independence_of_matrix hs)

end finite_scale_index.BinaryPolynomial_1
