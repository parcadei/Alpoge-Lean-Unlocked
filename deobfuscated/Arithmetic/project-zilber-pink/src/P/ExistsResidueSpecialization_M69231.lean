module

public import P.ObservableRelationPrimePowerZeroOne_M80670

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (polar_cone_of_indep exists_reindex_of_indep filtration_add_independent)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
export _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting (exists_uniform_witt_bound_1 translated_pair_dist_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {Γ Δ Θ : Type}

theorem observable_relation_pair_1 {Γ' : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {Z : characteristic_locus → Γ'} (hA : observable_relation A Z)
    (hB : observable_relation B Z) : observable_relation (exi_114 A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem polar_cone_parameter_comparison {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {A : characteristic_locus → Γ}
    {B : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hA : Indep A (exi_114 B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (nonarchimedean_sum_le_one_mul : mem_polar_cone_1 a) (fa : bou_100 A a) (nb : mem_polar_cone_1 b) (fb : bou_100 B b) (exists_map_of_commuting_action : bou_100 Z y) (fd : bou_100 Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono random_variable_relation_refl fun _ _ e => (Prod.mk.inj e).1
  exact (polar_cone_of_indep (hA.indep_pair_reassoc hB).1 nonarchimedean_sum_le_one_mul nb ((indep_sum_polar_properties hAB nonarchimedean_sum_le_one_mul fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) exists_map_of_commuting_action
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : Tow_100 W n lam η} {j : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

abbrev projective_residue_value (T : Tow_100 W n lam η) (j : ℕ) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ nonnegative_scale_3 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem indep_base_change {Z : characteristic_locus → Θ} (h₁ : siegel_uniformization_1 E₁) (hi : Indep E₁ (exi_114 E₂ Z)) (s : ℤ) :
    siegel_uniformization_1 (homogeneous_gluing_base_change E₁ E₂ s) ∧ Indep (homogeneous_gluing_base_change E₁ E₂ s) (exi_114 E₂ Z) :=
  hi.finite_polynomial_system_estimate h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem uniformization_shear_3 (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) : siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem projective_residue_bounded (hj : j < n) (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) :
    mem_polar_cone_1 (projective_residue_value T j E₁ E₂ s) ∧ bou_100 (exi_114 E₁ E₂) (projective_residue_value T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := uniform_pair_iff.1 (uniformization_shear_3 h s)
  have projective_realization_bound := (T.transfer_eq j hj).eqv.exists_base_coordinates_of_galois_stable_line hL
  have evaluate_relation_family := bounded_and_zero_smul ((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h₂) (nonnegative_scale_3 η lam)
  refine ⟨(indep_sum_polar_properties hi ((T.transfer_eq j hj).preserved_under_nonneg_shift _ hL) projective_realization_bound evaluate_relation_family).2 (((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h₂).smul _),
    exists_uniform_witt_bound_1 (projective_realization_bound.mono fun _ _ e => ?_) (evaluate_relation_family.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [homogeneous_gluing_base_change, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Θ}

abbrev exists_residue_specialization (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem independence_uniformization_transfer (hj : j < n) (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z)
    {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (even_coordinate_form : observable_relation E Z) (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂)
    (i₁ : Indep E₁ (exi_114 E₂ (exi_114 X Z))) (i₂ : Indep E₂ (exi_114 X Z)) {g : residue_coordinate_space}
    (g₁ : prime_power_lift_condition_reindex g E₁ = fun ω => E₁ ω + exists_residue_specialization p n (X ω))
    (g₂ : prime_power_lift_condition_reindex g E₂ = fun ω => E₂ ω + E ω) (coordinate_directional_data : prime_power_lift_condition_reindex g (exi_114 X Z) = exi_114 X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : thi_100 (fun ω => exists_residue_specialization p n (X ω) + s * E ω ≠ exists_residue_specialization p n (valuation_of_directional_difference X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' → thi_100 (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (projective_residue_value T j E₁ E₂ s ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ nonnegative_scale_3 η lam • T.G j E)))
      (projective_residue_value T j E₁ E₂ s ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ nonnegative_scale_3 η lam • T.G j E)) ≤ δ + κ := by
  set V := valuation_of_directional_difference X fun ω => f (Z ω)
  set L := homogeneous_gluing_base_change E₁ E₂ s
  set L' : characteristic_locus → ZMod (p ^ n) := fun ω => L ω + exists_residue_specialization p n (V ω)
  set c := nonnegative_scale_3 η lam
  have hq := T.transfer_eq j hj
  have hG := T.equivariant_filtration_of_le j hj.le
  have h_loc_15269 : observable_relation E (exi_114 X Z) := fun _ _ e => even_coordinate_form _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := indep_base_change (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := exists_independent_directional_difference hX hi f
  have definable_iterate_growth_bounds := (h.eqv.exists_base_coordinates_of_galois_stable_line hV).mono (directional_difference_relation f)
  have h_loc_5095 := bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hE).mono h_loc_15269) c
  have h_loc_5579 : Indep L V := iL.mono random_variable_relation_refl fun _ _ e => directional_difference_relation f _ _ (Prod.mk.inj e).2
  have mab_100 : dist (T.q j (prime_power_lift_condition_reindex g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := h_loc_5579.finite_polynomial_system_estimate hL fun v => Equiv.addRight (exists_residue_specialization p n v)
    refine mod _ _ (hL.prime_power_lift_condition_reindex g) hL' (le_of_eq_of_le (congrArg thi_100 (funext fun ω => propext ?_)) wrap)
    rw [show prime_power_lift_condition_reindex g L = homogeneous_gluing_base_change (prime_power_lift_condition_reindex g E₁) (prime_power_lift_condition_reindex g E₂) s from rfl, g₁, g₂]
    simp only [L', L, homogeneous_gluing_base_change]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [projective_residue_value, smul_box_add, smul_box_add, smul_box_add, definable_iterate_growth_bounds g coordinate_directional_data, h_loc_5095 g coordinate_directional_data, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    polar_cone_parameter_comparison (coordinate_directional_data ▸ iL.prime_power_lift_condition_reindex g) (coordinate_directional_data ▸ i₂.prime_power_lift_condition_reindex g) (hq.preserved_under_nonneg_shift _ (hL.prime_power_lift_condition_reindex g)) (hq.eqv.exists_base_coordinates_of_galois_stable_line (hL.prime_power_lift_condition_reindex g))
      ((hG.preserved_under_nonneg_shift _ (h₂.prime_power_lift_condition_reindex g)).smul c) (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line (h₂.prime_power_lift_condition_reindex g)) c) definable_iterate_growth_bounds h_loc_5095,
    polar_cone_parameter_comparison iL i₂ (hq.preserved_under_nonneg_shift _ hL) (hq.eqv.exists_base_coordinates_of_galois_stable_line hL) ((hG.preserved_under_nonneg_shift _ h₂).smul c)
      (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line h₂) c) definable_iterate_growth_bounds h_loc_5095, g₂,
    (T.le_refl_1 j hj.le).smul c E₂ E (uniform_pair_iff.2 ⟨h₂, hE, i₂.mono random_variable_relation_refl h_loc_15269⟩)]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (prime_power_lift_condition_reindex g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    dist_translate_scaled_sum (T.q j (prime_power_lift_condition_reindex g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.exi_145 V hV L hL h_loc_5579]

omit [NeZero q] in
theorem residue_approximation_invariance (hj : j < n) (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂)
    (i₁ : Indep E₁ (exi_114 E₂ (exi_114 X Z))) (i₂ : Indep E₂ (exi_114 X Z)) {g : residue_coordinate_space}
    (g₁ : prime_power_lift_condition_reindex g E₁ = fun ω => E₁ ω + exists_residue_specialization p n (X ω))
    (coordinate_variable : prime_power_lift_condition_reindex g X = X) {u : W.M.F} (hu : bou_100 (exi_114 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + exists_residue_specialization p n (X ω)) ⊞₂ filtration_level_condition_bounded_filtration_map X u) (T.q j E₁ ⊞₂ filtration_level_condition_bounded_filtration_map X u) ≤
      dist (g • (projective_residue_value T j E₁ E₂ 0 ⊞₂ u)) (projective_residue_value T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.transfer_eq j hj
  have hG := T.equivariant_filtration_of_le j hj.le
  have projective_realization_bound := hq.eqv.exists_base_coordinates_of_galois_stable_line h₁
  have evaluate_relation_family := bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line h₂) (nonnegative_scale_3 η lam)
  have h_loc_806 : bou_100 (exi_114 E₂ (exi_114 X Z)) (nonnegative_scale_3 η lam • T.G j E₂) :=
    evaluate_relation_family.mono fun _ _ e => (Prod.mk.inj e).1
  have transform_polynomial_pair : bou_100 (exi_114 E₂ (exi_114 X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have analytic_at_of_local_condition : homogeneous_gluing_base_change E₁ E₂ 0 = E₁ := funext fun ω => by simp [homogeneous_gluing_base_change]
  have split : filtration_level_condition_bounded_filtration_map (exi_114 E₁ X) (projective_residue_value T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ filtration_level_condition_bounded_filtration_map X u := by
    rw [projective_residue_value, analytic_at_of_local_condition, ← (indep_dist_and_assoc i₁ (hq.preserved_under_nonneg_shift _ h₁) projective_realization_bound h_loc_806 transform_polynomial_pair).2,
      filtration_map_independent_sum i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.preserved_under_nonneg_shift _ h₁) projective_realization_bound
        (exists_uniform_witt_bound_1 h_loc_806 transform_polynomial_pair),
      filtration_add_independent i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.preserved_under_nonneg_shift _ h₂).smul _) evaluate_relation_family hu]
  have directional_valuation : prime_power_lift_condition_reindex g (exi_114 E₁ X) = exi_114 (fun ω => E₁ ω + exists_residue_specialization p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun coordinate_variable ω)
  have h_loc_1513 : observable_relation (exi_114 E₁ X) (prime_power_lift_condition_reindex g (exi_114 E₁ X)) := by
    rw [directional_valuation]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : observable_relation (prime_power_lift_condition_reindex g (exi_114 E₁ X)) (exi_114 E₁ X) := by rw [directional_valuation]; intro ω ω' e; simp_all
  have exists_full_root_presentation := bounded_filtration_displacement_le h_loc_1513 back (projective_residue_value T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, smul_box_add, hq.eqv g E₁ h₁, g₁, bounded_filtration_map_mem X u g coordinate_variable] at exists_full_root_presentation

theorem rank_preserving_evaluation_sum (hj : j < n) (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : RankPreservingEvaluation W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : bou_100 (exi_114 X Z) u)
    (hs : finite_lattice_configuration L ν ϑ R τ D (exi_114 X Z) (fun i => yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (nonnegative_scale_3 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, siegel_uniformization_1 (exi_114 E₁ E₂) → dist (projective_residue_value T j E₁ E₂ s) ((projective_residue_value T j E₁ E₂ s).prime_weight_bound_of_uniform_estimate a) ≤ τ)
    (has_100 : ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) → ∃ χ : Mri_100 L.S, filtration_level_condition χ R ∧ L.filtration_mass χ ≠ ∞ ∧
      ϑ * (L.filtration_mass χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.eval_bind_1 (s : AlgebraicClosure (ZMod p)) χ) (projective_residue_value T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, thi_100 (fun ω => exists_residue_specialization p n (X ω) + c i * ε (Z ω) ≠
      exists_residue_specialization p n (valuation_of_directional_difference X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' → thi_100 (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : characteristic_locus → ZMod q) (hX' : siegel_uniformization_1 X') :
    finite_group_approximation_condition (δ + κ + 4 * τ + D) (T.q j) X' (exists_residue_specialization p n) (transport_along_observable X (filtration_level_condition_bounded_filtration_map X u) X') := by
  obtain ⟨F, hF, h_loc_19442⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.exi_114 hi.2.1)
  set F₁ : characteristic_locus → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : characteristic_locus → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : siegel_uniformization_1 (exi_114 F₁ F₂) := hF
  have h_loc_1353 : Indep (exi_114 F₁ F₂) (exi_114 X Z) := h_loc_19442
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hF'
  have i₁ : Indep F₁ (exi_114 F₂ (exi_114 X Z)) := (h_loc_1353.symm.indep_pair_reassoc h₁₂).2.mono random_variable_relation_refl
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (exi_114 X Z) := h_loc_1353.mono (fun _ _ e => (Prod.mk.inj e).2) random_variable_relation_refl
  obtain ⟨g, pol_113, coordinate_directional_data⟩ := exists_reindex_of_indep hF' h_loc_1353 fun v => Equiv.addRight (exists_residue_specialization p n v.1, ε v.2)
  have g₁ : prime_power_lift_condition_reindex g F₁ = fun ω => F₁ ω + exists_residue_specialization p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun pol_113 ω)
  have g₂ : prime_power_lift_condition_reindex g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun pol_113 ω)
  obtain ⟨χ, hχ, fin, dg, mab_100⟩ := has_100 F₁ F₂ hF'
  set G := nonnegative_scale_3 η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => projective_residue_value T j F₁ F₂ (c i)) (fun i => (projective_residue_value T j F₁ F₂ (c i)).prime_weight_bound_of_uniform_estimate a)
    (projective_residue_value T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF h_loc_19442
    (fun i => ⟨(projective_residue_bounded hj hF' _).1, (projective_residue_bounded hj hF' _).2, (filtration_level_of_weight_bound a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (projective_residue_bounded hj hF' 0).1 (projective_residue_bounded hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact mab_100 (c i))
    (by have := mab_100 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (valuation_of_directional_difference X fun ω => f i (Z ω))
      set x := projective_residue_value T j F₁ F₂ (c i)
      linarith [displacement_le_add_twice_dist g (x.prime_weight_bound_of_uniform_estimate a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        dist_translate_scaled_sum (x.prime_weight_bound_of_uniform_estimate a) (V ⊞₂ y) x (V ⊞₂ G), dist_translate_scaled_sum V y V G, dist_comm x (x.prime_weight_bound_of_uniform_estimate a),
        clip F₁ F₂ (c i) hF', independence_uniformization_transfer hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          coordinate_directional_data (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := equivariant_extension_spec hX (bounded_filtration_map_mem X u)
  refine translated_pair_dist_bound (T.transfer_eq j hj).eqv eqv (E := F₁)
    (uniform_pair_iff.2 ⟨h₁, hX, i₁.mono random_variable_relation_refl fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [residue_approximation_invariance (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) coordinate_directional_data) hu]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
