module

public import P.WeightedMatrixConditionZero_M77111
public import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeSet
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] (W : NormalizedMeasureAction K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem lift_projective_direction {Γ : Type} (Z : characteristic_locus → Γ) : scaled_pair_sum W l Z = l • witt_lift_matrix_condition W Z := rfl

omit [Field K] in
theorem uniform_of_surjective_additive {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (exists_theta_mem_mul_with_smul_identity : Function.Surjective f) : siegel_uniformization_1 fun ω => f (E ω) :=
  h.comp (prime_condition_of_surjective (AddMonoidHom.mk' f add) exists_theta_mem_mul_with_smul_identity)

section WeightedSequenceRelations
variable {U V : characteristic_locus → ZMod q}

theorem scaled_pair_norm_sq (h : siegel_uniformization_1 U) : MetricCone.isi_100 (scaled_pair_sum W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [scaled_pair_norm_sq_1 W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem uniformization_add_left (h : siegel_uniformization_1 (exi_114 U V)) : siegel_uniformization_1 (U + V) :=
  uniform_of_surjective_additive h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem scaled_pair_sum_add (h : siegel_uniformization_1 (exi_114 U V)) : scaled_pair_sum W l U ⊞₂ scaled_pair_sum W l V = scaled_pair_sum W l (exi_114 U V) := by
  rw [lift_projective_direction, lift_projective_direction, lift_projective_direction, (independent_sum_and_orthogonality (uniform_pair_iff.1 h).2.2).1, smul_metric_cone_box]

theorem scaled_pair_sum_add_1 (ho : Odd q) (h : siegel_uniformization_1 (exi_114 U V)) :
    scaled_pair_sum W l (U - V) ⊞₂ scaled_pair_sum W l (U + V) = scaled_pair_sum W l U ⊞₂ scaled_pair_sum W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (exi_114 (U - V) (U + V)) := uniform_of_surjective_additive h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [scaled_pair_sum_add W l eventually_norm_sub_fderiv_le_second_variable, scaled_pair_sum_add W l h, lift_projective_direction, lift_projective_direction]
  exact congrArg _ (valuation_matrix_eq_of_same_fibers (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem scaled_pair_integral_eq {U' V' : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 U V)) (h' : siegel_uniformization_1 (exi_114 U' V')) :
    MetricCone.isi_100 (exi_200 p (scaled_pair_sum W l U') (scaled_pair_sum W l (U' + V')) (scaled_pair_sum W l V')) =
      MetricCone.isi_100 (exi_200 p (scaled_pair_sum W l U) (scaled_pair_sum W l (U + V)) (scaled_pair_sum W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : prime_power_lift_condition_reindex g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : prime_power_lift_condition_reindex g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := uniform_pair_iff.1 h
  rw [← scaled_pair_sum_reindex_1 W g l hU.1, ← scaled_pair_sum_reindex_1 W g l hV.1, show prime_power_lift_condition_reindex g U + prime_power_lift_condition_reindex g V = prime_power_lift_condition_reindex g (U + V) from rfl,
    ← scaled_pair_sum_reindex_1 W g l (uniformization_add_left h).1, ← spanning_family_smul_invariant, MetricCone.isi_100, MetricCone.isi_100, ← _root_.dist_smul g (exi_200 p _ _ _), pri_109]
end WeightedSequenceRelations

section IndexedClassPresentation
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem generator_image_eq_singleton (a : ℕ) : witt_lift_matrix_condition W (exists_geometric_bound_of_generators q a) = W.F (configuration_space.F (exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q a})) :=
  congrArg (fun Y => W.F (configuration_space.F Y)) (factorial_exp_bound_spec hq a)

theorem pair_sum_smul_compatibility (a : ℕ) : Mri_100.compatible_ring_filtrations (scaled_pair_sum W l (exists_geometric_bound_of_generators q a)) (l • finite_coordinate_element W {sum_sq_norm_inner_matrix_mul_vec_eq q a}) := by
  rw [lift_projective_direction, generator_image_eq_singleton hq]
  exact (W.configuration_filtration_compatible _).smul l

theorem scaled_pair_condition_of_ne {a b : ℕ} (h : a ≠ b) :
    Mri_100.weighted_witt_matrix_condition (scaled_pair_sum W l (exists_geometric_bound_of_generators q a)) (l • finite_coordinate_element W {sum_sq_norm_inner_matrix_mul_vec_eq q a}) (scaled_pair_sum W l (exists_geometric_bound_of_generators q b)) := by
  have hd : Disjoint ({sum_sq_norm_inner_matrix_mul_vec_eq q a} : Finset prime_measure_index) {sum_sq_norm_inner_matrix_mul_vec_eq q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have the_104 := W.configuration_add_relation configuration_space.empty_configuration_filtration (configuration_space.filtration_of_evaluation_condition (Y := exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q b}) le_rfl) hd
  rw [configuration_space.add_comm', configuration_space.add_zero_and_zero_add] at the_104
  rw [lift_projective_direction, lift_projective_direction, generator_image_eq_singleton hq, generator_image_eq_singleton hq]
  exact (W.configuration_filtration_compatible _).weighted_matrix_condition_smul_1 ((W.configuration_filtration_compatible _).weighted_matrix_condition_smul_2 the_104 l) l
end IndexedClassPresentation

def gram_form_eq_quadratic_of_sum (X Y Z : characteristic_locus → ZMod q) : Fin 4 → Fin 4 → characteristic_locus → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem gram_form_symmetric_2 (X Y Z : characteristic_locus → ZMod q) (i j : Fin 4) : gram_form_eq_quadratic_of_sum X Y Z i j = gram_form_eq_quadratic_of_sum X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem scaled_triangle_sq_le (hq : 2 ≤ q) (ho : Odd q) {U V : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 U V)) :
    MetricCone.isi_100 (exi_200 2 (scaled_pair_sum W l U) (scaled_pair_sum W l (U + V)) (scaled_pair_sum W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω (α : Fin 3) => exists_geometric_bound_of_generators q α ω := uniformization_row_sum hq Fin.valEmbedding
  set X := exists_geometric_bound_of_generators q 0
  set Y := exists_geometric_bound_of_generators q 1
  set Z := exists_geometric_bound_of_generators q 2
  have p₀ : siegel_uniformization_1 (exi_114 (X - Z) (Y - X)) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : siegel_uniformization_1 (exi_114 (X - Z) (Y + Z)) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : siegel_uniformization_1 (exi_114 (Y - Z) (X + Z)) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : siegel_uniformization_1 (exi_114 (Y - X) (X + Z)) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have h_loc_18786 : siegel_uniformization_1 (exi_114 X Z) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have h_loc_13284 : siegel_uniformization_1 (exi_114 Y Z) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have h_loc_3287 : siegel_uniformization_1 (exi_114 Y X) := uniform_of_surjective_additive eventually_norm_sub_fderiv_le_second_variable (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := scaled_pair_integral_eq W l 2 h p₀
  have t₁ := scaled_pair_integral_eq W l 2 h p₁
  have t₂ := scaled_pair_integral_eq W l 2 h p₂
  have t₃ := scaled_pair_integral_eq W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : characteristic_locus → ZMod q}, siegel_uniformization_1 (exi_114 A B) → MetricCone.isi_100 (scaled_pair_sum W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => scaled_pair_norm_sq W l (uniform_pair_iff.1 h).1
  have snd : ∀ {A B : characteristic_locus → ZMod q}, siegel_uniformization_1 (exi_114 A B) → MetricCone.isi_100 (scaled_pair_sum W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => scaled_pair_norm_sq W l (uniform_pair_iff.1 h).2.1
  have ske_100 : ∀ {A B : characteristic_locus → ZMod q}, siegel_uniformization_1 (exi_114 A B) → MetricCone.matrix_family_bilinear_form (scaled_pair_sum W l A) (scaled_pair_sum W l B) = 0 := fun h => by
    rw [lift_projective_direction, lift_projective_direction, bilinear_form_smul_invariant, (independent_sum_and_orthogonality (uniform_pair_iff.1 h).2.2).2, mul_zero]
  have h₀ := cyclic_weighted_matrix_condition 2 (pair_sum_smul_compatibility (W := W) l hq 0) (pair_sum_smul_compatibility l hq 1) (pair_sum_smul_compatibility l hq 2)
    (scaled_pair_condition_of_ne l hq (by decide)) (scaled_pair_condition_of_ne l hq (by decide)) (scaled_pair_condition_of_ne l hq (by decide))
    ((MetricCone.matrix_family_pairing_comm _ _).trans (ske_100 h_loc_3287)) ((MetricCone.matrix_family_pairing_comm _ _).trans (ske_100 h_loc_18786))
    ((MetricCone.matrix_family_pairing_comm _ _).trans (ske_100 h_loc_13284))
  have count := char_two_spanning_family_bound W.mass (fun i j => scaled_pair_sum W l (gram_form_eq_quadratic_of_sum X Y Z i j)) fun i j => by rw [gram_form_symmetric_2]
  simp only [gram_form_eq_quadratic_of_sum, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, scaled_pair_sum_add_1 W l ho h_loc_18786, scaled_pair_sum_add_1 W l ho h_loc_13284, scaled_pair_sum_add_1 W l ho h_loc_3287,
    binary_sum_comm (scaled_pair_sum W l Y) (scaled_pair_sum W l X), h₀, norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, ske_100 h_loc_18786, ske_100 h_loc_13284,
    MetricCone.matrix_family_pairing_comm, ske_100 h_loc_3287, fst h_loc_18786, fst h_loc_13284, snd h_loc_18786, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    scaled_pair_norm_sq W l (uniformization_add_left h_loc_3287)] at count
  linarith

end Ari_102.number_field_zeta_condition.PrimeSet
