module

public import P.WeightedMatrixConditionZero_M75846
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
export _root_.Ari_102.number_field_zeta_condition (char_two_spanning_family_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.PrimeSet
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open MetricCone Ari_102.PrimeLocalAnalysis
open _root_.Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] (W : NormalizedMeasureAction K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem lift_projective_direction {Γ : Type} (Z : characteristic_locus → Γ) : scaled_pair_sum W l Z = l • witt_lift_matrix_condition W Z := rfl
omit [Field K] in
theorem uniform_of_surjective_additive {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (exists_theta_mem_mul_with_smul_identity : Function.Surjective f) : siegel_uniformization_1 fun ω => f (E ω) :=
  h.comp (prime_condition_of_surjective (AddMonoidHom.mk' f add) exists_theta_mem_mul_with_smul_identity)
section WeightedSequenceRelations
variable {U V : characteristic_locus → ZMod q}

theorem scaled_pair_norm_sq (h : siegel_uniformization_1 U) : MetricCone.isi_100 (scaled_pair_sum W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [scaled_pair_norm_sq_1 W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem uniformization_add_left (h : siegel_uniformization_1 (exi_114 U V)) : siegel_uniformization_1 (U + V) :=
  uniform_of_surjective_additive h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem scaled_pair_sum_add (h : siegel_uniformization_1 (exi_114 U V)) : scaled_pair_sum W l U ⊞₂ scaled_pair_sum W l V = scaled_pair_sum W l (exi_114 U V) := by
  rw [lift_projective_direction, lift_projective_direction, lift_projective_direction, (independent_sum_and_orthogonality (uniform_pair_iff.1 h).2.2).1, smul_metric_cone_box]
theorem scaled_pair_sum_add_1 (ho : Odd q) (h : siegel_uniformization_1 (exi_114 U V)) :
    scaled_pair_sum W l (U - V) ⊞₂ scaled_pair_sum W l (U + V) = scaled_pair_sum W l U ⊞₂ scaled_pair_sum W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : siegel_uniformization_1 (exi_114 (U - V) (U + V)) := uniform_of_surjective_additive h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [scaled_pair_sum_add W l h, scaled_pair_sum_add W l h', scaled_pair_sum, scaled_pair_sum]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := exi_114 U V x) (b := exi_114 U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem scaled_pair_integral_eq {U' V' : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 U V)) (h' : siegel_uniformization_1 (exi_114 U' V')) :
    MetricCone.isi_100 (exi_200 p (scaled_pair_sum W l U') (scaled_pair_sum W l (U' + V')) (scaled_pair_sum W l V')) =
      MetricCone.isi_100 (exi_200 p (scaled_pair_sum W l U) (scaled_pair_sum W l (U + V)) (scaled_pair_sum W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    FiniteMeasureModels.weight_three_modular_form_comparison h.1 h'.1 (FiniteMeasureModels.uniformizations_equivalent h h')
  rw [show prime_power_lift_condition_reindex g U + prime_power_lift_condition_reindex g V = prime_power_lift_condition_reindex g (U + V) from rfl, ← scaled_pair_sum_reindex_1 W g l (uniformization_add_left h).1,
    ← scaled_pair_sum_reindex_1 W g l (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h).1,
    ← scaled_pair_sum_reindex_1 W g l (FiniteMeasureModels.uniformization_right h).1, ← spanning_family_smul_invariant, MetricCone.isi_100, MetricCone.isi_100]
  exact (congrArg (dist _) (pri_109 g).symm).trans (dist_smul g _ 0)
end WeightedSequenceRelations

section IndexedClassPresentation
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem generator_image_eq_singleton (a : ℕ) : witt_lift_matrix_condition W (exists_geometric_bound_of_generators q a) = W.F (configuration_space.F (exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q a})) := by
  rw [witt_lift_matrix_condition, FiniteMeasureModels.is_iff_ker_eq.1 (factorial_exp_bound_spec hq a)]
theorem pair_sum_smul_compatibility (a : ℕ) : Mri_100.compatible_ring_filtrations (scaled_pair_sum W l (exists_geometric_bound_of_generators q a)) (l • finite_coordinate_element W {sum_sq_norm_inner_matrix_mul_vec_eq q a}) := by
  rw [lift_projective_direction, generator_image_eq_singleton hq]
  exact (W.configuration_filtration_compatible _).smul l
private theorem scaled_pair_sum_orthogonal {a b : ℕ} (h : a ≠ b) :
    MetricCone.matrix_family_bilinear_form (scaled_pair_sum W l (exists_geometric_bound_of_generators q a)) (scaled_pair_sum W l (exists_geometric_bound_of_generators q b)) = 0 := by
  rw [lift_projective_direction, lift_projective_direction, generator_image_eq_singleton hq, generator_image_eq_singleton hq, bilinear_form_smul_invariant, W.pairing_eq_zero_of_disjoint_support (configuration_space.filtration_of_evaluation_condition le_rfl)
    (configuration_space.filtration_of_evaluation_condition le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem scaled_pair_condition_of_ne {a b : ℕ} (h : a ≠ b) :
    Mri_100.weighted_witt_matrix_condition (scaled_pair_sum W l (exists_geometric_bound_of_generators q a)) (l • finite_coordinate_element W {sum_sq_norm_inner_matrix_mul_vec_eq q a}) (scaled_pair_sum W l (exists_geometric_bound_of_generators q b)) := by
  rw [(pair_sum_smul_compatibility l hq a).filtration_split_iff, scaled_pair_sum_orthogonal l hq h.symm, lift_projective_direction, generator_image_eq_singleton hq, bilinear_form_smul_invariant, finite_coordinate_element,
    W.pairing_eq_zero_of_disjoint_support (configuration_space.filtration_of_evaluation_condition le_rfl) (configuration_space.finite_filtration_of_relation le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end IndexedClassPresentation

def gram_form_eq_quadratic_of_sum (X Y Z : characteristic_locus → ZMod q) : Fin 4 → Fin 4 → characteristic_locus → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem gram_form_symmetric_2 (X Y Z : characteristic_locus → ZMod q) (i j : Fin 4) : gram_form_eq_quadratic_of_sum X Y Z i j = gram_form_eq_quadratic_of_sum X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem scaled_triangle_sq_le (hq : 2 ≤ q) (ho : Odd q) {U V : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 U V)) :
    MetricCone.isi_100 (exi_200 2 (scaled_pair_sum W l U) (scaled_pair_sum W l (U + V)) (scaled_pair_sum W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : siegel_uniformization_1 fun ω (α : Fin 3) => ![exists_geometric_bound_of_generators q 0, exists_geometric_bound_of_generators q 1, exists_geometric_bound_of_generators q 2] α ω := by
    convert uniformization_row_sum hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := cyclic_weighted_matrix_condition 2 (pair_sum_smul_compatibility (W := W) l hq 0) (pair_sum_smul_compatibility l hq 1) (pair_sum_smul_compatibility l hq 2)
    (scaled_pair_condition_of_ne l hq (by decide : 1 ≠ 0)) (scaled_pair_condition_of_ne l hq (by decide : 2 ≠ 0))
    (scaled_pair_condition_of_ne l hq (by decide : 2 ≠ 1)) (scaled_pair_sum_orthogonal l hq (by decide : 0 ≠ 1))
    (scaled_pair_sum_orthogonal l hq (by decide : 2 ≠ 0)) (scaled_pair_sum_orthogonal l hq (by decide : 2 ≠ 1))
  have h_loc_24030 := scaled_pair_sum_orthogonal (W := W) l hq (by decide : 0 ≠ 1)
  have h_loc_221 := scaled_pair_sum_orthogonal (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := scaled_pair_sum_orthogonal (W := W) l hq (by decide : 1 ≠ 2)
  generalize exists_geometric_bound_of_generators q 0 = X at *
  generalize exists_geometric_bound_of_generators q 1 = Y at *
  generalize exists_geometric_bound_of_generators q 2 = Z at *
  have P₀ : siegel_uniformization_1 (exi_114 (X - Z) (Y - X)) := uniform_of_surjective_additive hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : siegel_uniformization_1 (exi_114 (X - Z) (Y + Z)) := uniform_of_surjective_additive hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : siegel_uniformization_1 (exi_114 (Y - Z) (X + Z)) := uniform_of_surjective_additive hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : siegel_uniformization_1 (exi_114 (Y - X) (X + Z)) := uniform_of_surjective_additive hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : siegel_uniformization_1 (exi_114 X Z) := uniform_of_surjective_additive hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : siegel_uniformization_1 (exi_114 Y Z) := uniform_of_surjective_additive hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : siegel_uniformization_1 (exi_114 Y X) := uniform_of_surjective_additive hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := scaled_pair_integral_eq W l 2 h P₀
  have e₁ := scaled_pair_integral_eq W l 2 h P₁
  have e₂ := scaled_pair_integral_eq W l 2 h P₂
  have e₃ := scaled_pair_integral_eq W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := char_two_spanning_family_bound W.mass (fun i j => scaled_pair_sum W l (gram_form_eq_quadratic_of_sum X Y Z i j))
    fun i j => congrArg (scaled_pair_sum W l) (gram_form_symmetric_2 X Y Z i j)
  simp only [gram_form_eq_quadratic_of_sum, Matrix.cons_val] at c
  rw [scaled_pair_sum_add_1 W l ho A, scaled_pair_sum_add_1 W l ho B, scaled_pair_sum_add_1 W l ho C,
    binary_sum_comm (scaled_pair_sum W l Y) (scaled_pair_sum W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : characteristic_locus → ZMod q} (hE : siegel_uniformization_1 E) => scaled_pair_norm_sq W l hE
  linarith [norm_add_sq_1 (scaled_pair_sum W l X) (scaled_pair_sum W l Z), norm_add_sq_1 (scaled_pair_sum W l Y) (scaled_pair_sum W l Z),
    norm_add_sq_1 (scaled_pair_sum W l X) (scaled_pair_sum W l Y), n (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 A),
    n (FiniteMeasureModels.uniformization_right A), n (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 B),
    n (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 P₀), n (FiniteMeasureModels.uniformization_right P₀),
    n (FiniteMeasureModels.uniformization_right P₁), n (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 P₂),
    n (FiniteMeasureModels.uniformization_right P₂), n (uniformization_add_left C)]
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.PrimeSet
