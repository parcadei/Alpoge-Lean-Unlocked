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
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem uniform_test_bounds_top : R.toPolynomialSLRepresentation.UniformTestBounds ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem weight_projection_comp (i j : ℤ) (w) : R.rat_func_end i (R.rat_func_end j w) = if i = j then R.rat_func_end j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.ske_100 i j h, LinearMap.baseChange_zero]; rfl

theorem diagonal_unit_smul_weight (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.rat_func_end i w = w) :
    (R.ϱ (diagonal_unit t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.rat_func_end i' w = if i' = i then w else 0 := fun i' => by
    conv_lhs => rw [← h]
    rw [R.weight_projection_comp, h]
  simp only [R.rat_func_unit_action_fst, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    show 0 = _ • (R.π i).baseChange (RatFunc K) w
    rw [R.out i hi, LinearMap.baseChange_zero, LinearMap.zero_apply, smul_zero]

variable {R}
theorem action_mem_compatible_lie_embedding {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toPolynomialSLRepresentation.UniformTestBounds (z a)) {g}
    (hg : local_matrix_condition_1 (c : OnePoint K) g) {w} (hw : w ∈ CompatibleLieEmbedding c z) : (R.ϱ g).1 w ∈ CompatibleLieEmbedding c z :=
  support_polynomial_pow_bound (R.ϱ g).1 (CompatibleLieEmbedding c z) (fun a _ hr _ hx => scaled_element_mem_compatible_lattice a
    (R.maps_to_test_set _ g hg _ (hz a) _ (tensor_mem_place_subalgebra hr hx))) hw

theorem diagonal_action_identity {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ CompatibleLieEmbedding c z) :
    (R.ϱ (algebraic_relation_of_cofinite_specializations κ * diagonal_unit (polynomial_condition_of_compatibility c n))).1 w ∈ CompatibleLieEmbedding c z' := by
  refine support_polynomial_pow_bound _ (CompatibleLieEmbedding c z') (fun a r hr x hx => ?_) hw
  simp only [R.representation_mul_apply, R.rat_func_unit_action_fst, R.map_constant_eq_base_change, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.baseChange_tmul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : exists_universal_support_polynomial c ^ (-a) * (polynomial_condition_of_compatibility c n : RatFunc K) ^ (-2 * i - 1) = exists_universal_support_polynomial c ^ (-(a + n * (2 * i + 1))) := by
    rw [polynomial_condition_of_compatibility, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (universal_support_ne_zero c)]
    congr 1; ring
  rw [e]
  exact scaled_tensor_mem_lie_embedding _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem filtered_section_of_fixed_endomorphism (hg : PrescribedLocalFactors b κ n G g) (hs : ∀ v a, R.toPolynomialSLRepresentation.UniformTestBounds (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : FilteredRationalSection b z c w) (hi : R.rat_func_end i w = w) : FilteredRationalSection b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.representation_mul_apply]
    exact diagonal_action_identity (hz v) (action_mem_compatible_lie_embedding (hs v) hr (hw.node v))
  off s hb := R.maps_to_test_set _ g (hg.off s hb) ⊤ R.uniform_test_bounds_top _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    have hX : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * (rat_func_unit K G : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [rat_func_unit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    have := R.maps_to_test_set _ r hr ⊤ R.uniform_test_bounds_top _ hw.infty
    rw [map_smul] at this
    rwa [e, R.representation_mul_apply, R.diagonal_unit_smul_weight _ hi, map_smul, smul_smul, hX]

variable (R b z) in
def tensor_degree_submodule (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, FilteredRationalSection b z (c - G * (2 * i + 1)) w ∧ R.rat_func_end i w = w}

theorem rat_func_end_mem_shifted_submodule (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.rat_func_end i w ∈ R.tensor_degree_submodule b z G (c + G * (2 * i + 1)) := by
  have key : gen b z c ≤ (R.tensor_degree_submodule b z G (c + G * (2 * i + 1))).comap (R.rat_func_end i) := by
    rw [gen, Submodule.span_le]
    intro u (hu : FilteredRationalSection b z c u)
    rw [SetLike.mem_coe, Submodule.mem_comap, tensor_degree_submodule]
    refine Submodule.subset_span ⟨i, ?_, by rw [R.weight_projection_comp]; simp⟩
    rw [add_sub_cancel_right]
    exact hu.stable_under_base_changed_endomorphism _ fun v a x hx => hπ v a i x hx
  exact key hw

theorem diagonal_elementary_action_mem (hs : ∀ v a, R.toPolynomialSLRepresentation.UniformTestBounds (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.tensor_degree_submodule b z G c) : (R.ϱ (diagonal_unit t * elementary_sl_matrix β)).1 w ∈ R.tensor_degree_submodule b z G c := by
  have key : R.tensor_degree_submodule b z G c ≤ (R.tensor_degree_submodule b z G c).comap (R.ϱ (diagonal_unit t * elementary_sl_matrix β)).1 := by
    conv_lhs => rw [tensor_degree_submodule]
    rw [Submodule.span_le]
    rintro u ⟨i, hu, hui⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.representation_mul_apply, R.map_unipotent_eq_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hc : R.rat_func_end (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
      have := congrArg (fun f : Module.End K W => f.baseChange (RatFunc K) u) (R.projection_mul_eq_mul_projection i l)
      have h_loc_4311 : (R.π i).baseChange (RatFunc K) u = u := hui
      simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, h_loc_4311] using this
    rw [R.diagonal_unit_smul_weight t hc, tensor_degree_submodule]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.stable_under_base_changed_endomorphism _ fun v a x hx =>
      (hs v a l).2 x hx).dist_le_of_approximates_linear ?_, hc⟩)
    have : (0 : ℤ) ≤ G * l := by positivity
    linarith
  exact key hw

theorem filtered_action_weight_bound (hg : PrescribedLocalFactors b κ n G g) (hs : ∀ v a, R.toPolynomialSLRepresentation.UniformTestBounds (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diagonal_unit t * elementary_sl_matrix β))).1 (R.rat_func_end i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  have key : R.tensor_degree_submodule b z G (c + G * (2 * i + 1)) ≤ (gen b z' (c + G * (2 * i + 1))).comap (R.ϱ g).1 := by
    rw [tensor_degree_submodule, Submodule.span_le]
    rintro u ⟨j, hu, h_loc_14599⟩
    have := filtered_section_of_fixed_endomorphism hg hs hz hu h_loc_14599
    rw [sub_add_cancel] at this
    exact Submodule.subset_span this
  rw [R.representation_mul_apply]
  exact key (diagonal_elementary_action_mem hs t β (rat_func_end_mem_shifted_submodule hπ i hw))
end SubmoduleLimitModel

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
