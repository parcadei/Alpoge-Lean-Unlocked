import P.ScaledMulMemFiltration_M32929
import P.ExistsPositiveTraceRatio_M58780
import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module
variable {n n' : ℕ} {U V : RootCorootAxioms n} {y : complex_coordinate_condition n ℝ}

theorem mem_rat_span_iff_forall_linear {R : Type} [Field R] [CharZero R] {y : complex_coordinate_condition n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (complex_coordinate_condition n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem mem_real_span_of_rational_duals : y ∈ derivation_residue_set U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := mem_rat_span_iff_forall_linear
theorem mem_cell_iff_scaled_bounds {y : complex_coordinate_condition n ℂ} : y ∈ exists_uniform_bound_of_small_sq_integral U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := mem_rat_span_iff_forall_linear
theorem rational_cast_mem_real_span {x : complex_coordinate_condition n ℚ} (h : x ∈ U) : cartier_operator_of_perfect_field x ∈ derivation_residue_set U := Submodule.subset_span ⟨x, h, rfl⟩
theorem mem_residue_set_iff {x : complex_coordinate_condition n ℚ} : cartier_operator_of_perfect_field x ∈ derivation_residue_set U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (mem_real_span_of_rational_duals.1 h φ), rational_cast_mem_real_span⟩
theorem mul_vec_mem_of_generators {W : Submodule ℝ (complex_coordinate_condition n ℝ)} : derivation_residue_set U ≤ W ↔ ∀ x ∈ U, cartier_operator_of_perfect_field x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem derivation_residue_set_le_iff : derivation_residue_set U ≤ derivation_residue_set V ↔ U ≤ V := mul_vec_mem_of_generators.trans (forall₂_congr fun _ _ => mem_residue_set_iff)
theorem mem_derivation_residue_set_top : y ∈ derivation_residue_set ⊤ := mem_real_span_of_rational_duals.2 fun _ => trivial
theorem derivation_residue_inf : derivation_residue_set (U ⊓ V) = derivation_residue_set U ⊓ derivation_residue_set V := Submodule.ext fun _ => by
  simp only [mem_real_span_of_rational_duals, Submodule.mem_inf, forall_and]
theorem map_inf_eq_inf : exists_uniform_bound_of_small_sq_integral (U ⊓ V) = exists_uniform_bound_of_small_sq_integral U ⊓ exists_uniform_bound_of_small_sq_integral V := Submodule.ext fun _ => by
  simp only [mem_cell_iff_scaled_bounds, Submodule.mem_inf, forall_and]
theorem mem_residue_set_sinf {S : Set (RootCorootAxioms n)} : y ∈ derivation_residue_set (sInf S) ↔ ∀ U ∈ S, y ∈ derivation_residue_set U := by
  simp only [mem_real_span_of_rational_duals, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem perfect_field_map_add (x x' : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (x + x') = cartier_operator_of_perfect_field x + cartier_operator_of_perfect_field x' := funext fun _ => Rat.cast_add _ _
theorem derivation_residue_sup : derivation_residue_set (U ⊔ V) = derivation_residue_set U ⊔ derivation_residue_set V := by
  refine le_antisymm (mul_vec_mem_of_generators.2 fun x h => ?_) (sup_le (derivation_residue_set_le_iff.2 le_sup_left) (derivation_residue_set_le_iff.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact perfect_field_map_add a b ▸ Submodule.add_mem_sup (rational_cast_mem_real_span ha) (rational_cast_mem_real_span hb)
theorem lifted_matrix_mul_vec (α : Matrix (Fin n') (Fin n) ℚ) (x : complex_coordinate_condition n ℚ) : exists_positive_trace_ratio α *ᵥ cartier_operator_of_perfect_field x = cartier_operator_of_perfect_field (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem matrix_transform_mul_1 {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : exists_positive_trace_ratio (α * β) = exists_positive_trace_ratio α * exists_positive_trace_ratio β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem trace_ratio_one : exists_positive_trace_ratio (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem linear_map_comp_rat_mul_vec (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : complex_coordinate_condition n ℝ) : φ ∘ (exists_positive_trace_ratio α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [exists_positive_trace_ratio, mulVec, dotProduct, ← Rat.smul_def]
theorem mem_residue_set_comap {α : Matrix (Fin n') (Fin n) ℚ} {U' : RootCorootAxioms n'} : y ∈ derivation_residue_set (U'.comap α.mulVecLin) ↔ exists_positive_trace_ratio α *ᵥ y ∈ derivation_residue_set U' := by
  simp only [mem_real_span_of_rational_duals, linear_map_comp_rat_mul_vec, Submodule.mem_comap, mulVecLin_apply]
theorem map_mem_of_generators_mem (α : Matrix (Fin n') (Fin n) ℚ) : derivation_residue_set (U.map α.mulVecLin) = (derivation_residue_set U).map (exists_positive_trace_ratio α).mulVecLin := by
  simp only [derivation_residue_set, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, lifted_matrix_mul_vec]
theorem real_span_finrank_eq_rational : finrank ℝ (derivation_residue_set U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : derivation_residue_set U = Submodule.span ℝ (Set.range fun k => cartier_operator_of_perfect_field (b k)) := le_antisymm (mul_vec_mem_of_generators.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [cartier_operator_of_perfect_field, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => rational_cast_mem_real_span (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : IntegralLieBracket n}
theorem ad_rat_cast_2 (x : complex_coordinate_condition n ℚ) : ad L ℝ (cartier_operator_of_perfect_field x) = exists_positive_trace_ratio (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, exists_positive_trace_ratio, cartier_operator_of_perfect_field, Matrix.sum_apply]
theorem real_ad_rat (x x' : complex_coordinate_condition n ℚ) : ad L ℝ (cartier_operator_of_perfect_field x) *ᵥ cartier_operator_of_perfect_field x' = cartier_operator_of_perfect_field (ad L ℚ x *ᵥ x') := by
  rw [ad_rat_cast_2, lifted_matrix_mul_vec]
theorem linear_map_ad_mul_vec (φ : ℝ →ₗ[ℚ] ℚ) (y : complex_coordinate_condition n ℝ) (x : complex_coordinate_condition n ℚ) : φ ∘ (ad L ℝ y *ᵥ cartier_operator_of_perfect_field x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [ad_mul_vec_eq_neg_swap (φ ∘ y), ← linear_map_comp_rat_mul_vec, ← ad_rat_cast_2, ad_mul_vec_eq_neg_swap y]
  exact funext fun i => φ.map_neg _
theorem ad_mem_of_mem_derivation_residue {W : Submodule ℝ (complex_coordinate_condition n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ cartier_operator_of_perfect_field x ∈ W) : ∀ x ∈ derivation_residue_set U, ad L ℝ y *ᵥ x ∈ W :=
  (mul_vec_mem_of_generators (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem ad_mem_of_rational_generators {W : Submodule ℝ (complex_coordinate_condition n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, cartier_operator_of_perfect_field (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ derivation_residue_set U, ∀ x' ∈ derivation_residue_set V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => ad_mem_of_mem_derivation_residue fun x' b => ?_
  rw [ad_mul_vec_eq_neg_swap]
  refine neg_mem (ad_mem_of_mem_derivation_residue (fun z c => ?_) x a)
  rw [ad_mul_vec_eq_neg_swap, real_ad_rat]
  exact neg_mem (h z c x' b)

variable {D : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}
theorem lie_sub_of_sub (h : D.Sub U) : Lie.Sub D.L (derivation_residue_set U) := ad_mem_of_rational_generators fun x a x' b => rational_cast_mem_real_span (h x a x' b)
theorem mem_matrix_centralizer_iff {z : complex_coordinate_condition D.n ℚ} : z ∈ D.exists_common_valuation_denominator U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [IsHypersurfacePresentation.exists_common_valuation_denominator]
theorem mem_centralizer_iff_ad_mul_vec_eq_zero : y ∈ derivation_residue_set (D.exists_common_valuation_denominator U) ↔ ∀ x ∈ derivation_residue_set U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => ad_mem_of_rational_generators (W := ⊥) (fun x a z b => ?_) x a y h, fun h => mem_real_span_of_rational_duals.2 fun φ => mem_matrix_centralizer_iff.2 fun x a => ?_⟩
  · rw [mem_matrix_centralizer_iff.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← linear_map_comp_rat_mul_vec, ← ad_rat_cast_2, h _ (rational_cast_mem_real_span a)]
    exact funext fun _ => φ.map_zero
theorem sub_closed_under_infimum {S : Set (RootCorootAxioms D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem small_range_sequence_of_det (h : y ∈ D.X) : D.SmallRangeSequence (D.subobject_of_weighted_submodule y) y := ⟨h, sub_closed_under_infimum fun _ => And.left, mem_residue_set_sinf.2 fun _ => And.right⟩
theorem lie_compatible_of_small_range (h : D.SmallRangeSequence U y) : D.lie_subspace_compatible U y := ⟨h.1, h.2.1, fun _ a => lie_sub_of_sub h.2.1 y h.2.2 _ (rational_cast_mem_real_span a)⟩
theorem lie_subspace_compatible_inf (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible V y) : D.lie_subspace_compatible (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => derivation_residue_inf.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem ad_sq_eq_neg (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrank_residue_inf_plane (h : D.lie_subspace_compatible U y) : finrank ℝ ↥(derivation_residue_set U ⊓ D.pp y) = 2 * D.dyadic_quadratic_valuation_bound U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := derivation_residue_set U ⊓ D.pp y) (q := derivation_residue_set U ⊓ D.pp y) fun x a =>
    ⟨ad_mem_of_mem_derivation_residue h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((ad_sq_eq_neg h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem exists_geometric_bound_of_generators (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, -, -, -, -, mul_106⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, evr_100, rfl⟩ := shifted_commutator_sandwich_eq_zero.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le evr_100.1, (mul_106 b evr_100).2.2⟩

end finite_scale_index.L
