module

public import P.StableUnderBaseChangedEndomorphism_M41642

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def local_matrix_condition_1 (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ Pol_101 s
abbrev algebraic_relation_of_cofinite_specializations (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def polynomial_condition_of_compatibility (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (exists_universal_support_polynomial c ^ n) (pow_ne_zero n (universal_support_ne_zero c))
def rat_func_unit (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure PrescribedLocalFactors {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, local_matrix_condition_1 (b v : OnePoint K) r ∧ g = algebraic_relation_of_cofinite_specializations (κ v) * diagonal_unit (polynomial_condition_of_compatibility (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → local_matrix_condition_1 (s : OnePoint K) g
  infty : ∃ r, local_matrix_condition_1 OnePoint.infty r ∧ g = r * diagonal_unit (rat_func_unit K G)

structure SubmoduleLimitModel (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends PolynomialSLRepresentation K W m where
  idem : ∀ i, π i * π i = π i
  ske_100 : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  projection_mul_eq_mul_projection : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  map_constant_eq_base_change : ∀ g, (ϱ (algebraic_relation_of_cofinite_specializations g)).1 = (ρ g).1.baseChange (RatFunc K)
  map_unipotent_eq_sum : ∀ β, (ϱ (elementary_sl_matrix β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  rat_func_unit_action_fst : ∀ t : (RatFunc K)ˣ, (ϱ (diagonal_unit t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  maps_to_test_set : ∀ s g, local_matrix_condition_1 s g → ∀ S, toPolynomialSLRepresentation.UniformTestBounds S → ∀ w ∈ place_subalgebra_1 s S, (ϱ g).1 w ∈ place_subalgebra_1 s S
  specialization_compatible : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, local_vojta_condition (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, specializes_to c w x → specializes_to c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace SubmoduleLimitModel
variable (R : SubmoduleLimitModel K W m)
abbrev rat_func_end (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem representation_mul_apply (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem uniform_test_bounds_top : R.toPolynomialSLRepresentation.UniformTestBounds ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem weight_projection_comp (i j : ℤ) (w) : R.rat_func_end i (R.rat_func_end j w) = if i = j then R.rat_func_end j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.ske_100 i j h]

theorem diagonal_unit_smul_weight (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.rat_func_end i w = w) :
    (R.ϱ (diagonal_unit t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.rat_func_unit_action_fst, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.weight_projection_comp, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, rat_func_end, R.out i hi]; simp
    simp

variable {R}
theorem action_mem_compatible_lie_embedding {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toPolynomialSLRepresentation.UniformTestBounds (z a)) {g}
    (hg : local_matrix_condition_1 (c : OnePoint K) g) {w} (hw : w ∈ CompatibleLieEmbedding c z) : (R.ϱ g).1 w ∈ CompatibleLieEmbedding c z :=
  support_polynomial_pow_bound _ _ (fun a _ hr _ hx => scaled_element_mem_compatible_lattice a (R.maps_to_test_set _ g hg _ (hz a) _ (tensor_mem_place_subalgebra hr hx))) hw

theorem diagonal_action_identity {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ CompatibleLieEmbedding c z) :
    (R.ϱ (algebraic_relation_of_cofinite_specializations κ * diagonal_unit (polynomial_condition_of_compatibility c n))).1 w ∈ CompatibleLieEmbedding c z' := by
  refine support_polynomial_pow_bound _ _ (fun a r hr x hx => ?_) hw
  rw [R.representation_mul_apply, R.rat_func_unit_action_fst, R.map_constant_eq_base_change, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : exists_universal_support_polynomial c ^ (-a) * ((polynomial_condition_of_compatibility c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      exists_universal_support_polynomial c ^ (-(a + n * (2 * i + 1))) := by
    rw [polynomial_condition_of_compatibility, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (universal_support_ne_zero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact scaled_tensor_mem_lie_embedding _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem filtered_section_of_fixed_endomorphism (hg : PrescribedLocalFactors b κ n G g) (hs : ∀ v a, R.toPolynomialSLRepresentation.UniformTestBounds (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : FilteredRationalSection b z c w) (hi : R.rat_func_end i w = w) : FilteredRationalSection b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.maps_to_test_set _ g (hg.off s h) _ R.uniform_test_bounds_top _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.representation_mul_apply]
    exact diagonal_action_identity (hz v) (action_mem_compatible_lie_embedding (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((rat_func_unit K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [rat_func_unit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.representation_mul_apply, R.diagonal_unit_smul_weight _ hi, ← map_smul, smul_smul, e]
    exact R.maps_to_test_set _ r hr _ R.uniform_test_bounds_top _ hw.infty

variable (R b z) in
def tensor_degree_submodule (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, FilteredRationalSection b z (c - G * (2 * i + 1)) w ∧ R.rat_func_end i w = w}

theorem rat_func_end_mem_shifted_submodule (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.rat_func_end i w ∈ R.tensor_degree_submodule b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.tensor_degree_submodule b z G _).comap (R.rat_func_end i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.weight_projection_comp, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact FilteredRationalSection.stable_under_base_changed_endomorphism hw _ fun v a => hπ v a i

theorem diagonal_elementary_action_mem (hs : ∀ v a, R.toPolynomialSLRepresentation.UniformTestBounds (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.tensor_degree_submodule b z G c) : (R.ϱ (diagonal_unit t * elementary_sl_matrix β)).1 w ∈ R.tensor_degree_submodule b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.tensor_degree_submodule b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.tensor_degree_submodule b z G c := by
    refine (Submodule.span_le (p := (R.tensor_degree_submodule b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.stable_under_base_changed_endomorphism _ fun v a => (hs v a l).2).dist_le_of_approximates_linear ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.projection_mul_eq_mul_projection, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.tensor_degree_submodule b z G c, (R.ϱ (diagonal_unit t)).1 w ∈ R.tensor_degree_submodule b z G c := by
    refine (Submodule.span_le (p := (R.tensor_degree_submodule b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.diagonal_unit_smul_weight t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.representation_mul_apply, R.map_unipotent_eq_sum, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem filtered_action_weight_bound (hg : PrescribedLocalFactors b κ n G g) (hs : ∀ v a, R.toPolynomialSLRepresentation.UniformTestBounds (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diagonal_unit t * elementary_sl_matrix β))).1 (R.rat_func_end i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.representation_mul_apply]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (diagonal_elementary_action_mem hs t β (rat_func_end_mem_shifted_submodule (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := filtered_section_of_fixed_endomorphism hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end SubmoduleLimitModel

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
