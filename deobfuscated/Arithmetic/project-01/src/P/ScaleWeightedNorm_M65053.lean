module
public import P.ModelCoordinate_M85616
public import P.PolynomialSystemTheorem_M31095

public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open PolynomialAlgebra_1 projective_chart_coordinate_regularity

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}

private theorem derivation_two_zpow {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem scale_weighted_norm {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : CompatibleCoordinateModel F B) (a : Fin g) :
    algebraMap B K (π.weighted_norm_mul_le a) ≠ 0 ∧ F.scale (algebraMap B K (π.weighted_norm_mul_le a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.zero_value + g * F.unit_value_1) *
        algebraMap B K (π.weighted_norm_mul_le a) := by
  have hm : algebraMap B K (π.polynomial_eq_1.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.scaled_minor_formula, ← IsScalarTower.algebraMap_apply]
  unfold CompatibleCoordinateModel.weighted_norm_mul_le coordinate_factor_2
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (polynomial_system_theorem R K g F B π).1 π.base⟩
    have := π.polynomial_compatibility_7.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem two_ne_zero_of_compatible_model {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : CompatibleCoordinateModel F B) (hg : 0 < g) (hc : F.unit_value_1 = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (polynomial_system_theorem R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.polynomial_compatibility_7.map (algebraMap B K)
  rw [π.scaled_minor_formula, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem compatible_degree_model_identity {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : CompatibleCoordinateModel F B) {𝒟 : approximate_root_translation_type F B T}
    (hs : π.LargeParameterHypotheses 𝒟) {Γ : 𝒟.CompatibleDegreeFamilies} (hΓ : degree_family_compatible Γ) (hg : 0 < g)
    (hc : F.unit_value_1 = 1) (a : Fin g) {d : ℤ} {v : witt_transform_of_linear_independent B F.coord} (wed_100 : v ∈ Γ.degree d) :
    𝒟.coordinate_derivations_1 a v ∈ Γ.degree (d + relative_module_height F a) := by
  rw [hΓ.2] at wed_100 ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have aev_102 := (polynomial_system_theorem R K g F B π).2 π.base a (v : K)
  rw [wed_100, Derivation.leibniz, derivation_two_zpow, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (scale_weighted_norm π a).2] at aev_102
  have h2 := two_ne_zero_of_compatible_model π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (scale_weighted_norm π a).1)
  rw [aev_102]
  simp only [← zpow_natCast]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 : K) ^ ((F.zero_value + (g - 1) * F.unit_value_1 : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.zero_value + g * F.unit_value_1 : ℕ)) : ℤ) *
        2 ^ (d + relative_module_height F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold relative_module_height
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.weighted_norm_mul_le a) * ((𝒟.coordinate_derivations_1 a v : witt_transform_of_linear_independent B F.coord) : K)) * parabolic_lie_automorphism_exp_of_nilpotent_ad

private theorem map_sum_mul_indicator {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem dual_coordinates_of_linear_combination {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.ResidueFieldSpecialization k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem localized_reduction_degree_compatibility (P : LocalizedReductionModel ρ h (FractionRing ρ.Red)) (Γ : P.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies)
    (hΓ : letI := P.algebra; degree_family_compatible (𝒟 := P.approximate_translations_of_small_range) Γ) (hg : 0 < g)
    (hc : F.unit_value_1 = 1) (t : kˣ) (φ : P.lifted_constraint_subspace.GradedScalingLift Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ relative_module_height F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ relative_module_height F a)) •
        P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a v) := by
    intro v
    have wed_100 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.degree_closure_eq_top]; trivial
    induction wed_100 using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.field_on_fun b (P.lifted_constraint_subspace.approximate_translations_of_small_range.red x)
      have hfr : ∀ a, P.lifted_constraint_subspace.approximate_translations_of_small_range.field a (P.lifted_constraint_subspace.approximate_translations_of_small_range.red x) =
          P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a x) := fun a => P.lifted_constraint_subspace.approximate_translations_of_small_range.action_red a x
      rw [φ.polynomial_identity_12 d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.lifted_constraint_subspace.approximate_translations_of_small_range.field a (P.lifted_constraint_subspace.approximate_translations_of_small_range.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + relative_module_height F a)) •
            P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a x)) := fun a _ => by
        rw [hfr, φ.polynomial_identity_12 _ _ (by
          letI := P.algebra
          exact compatible_degree_model_identity P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have h_loc_14680 : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 b x)) := by
            rw [smul_smul, h_loc_14680, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ relative_module_height F a)) * h_loc_14680
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a (x + y)) =
          P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a x) + P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.lifted_constraint_subspace.approximate_translations_of_small_range.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.lifted_constraint_subspace.approximate_translations_of_small_range.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.lifted_constraint_subspace.approximate_translations_of_small_range.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.lifted_constraint_subspace.approximate_translations_of_small_range.dual P.lifted_constraint_subspace.approximate_translations_of_small_range.origin a
  have h_loc_10644 : ∀ a' : Fin g, ∑ i, P.lifted_constraint_subspace.approximate_translations_of_small_range.red (u i) * P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    map_sum_mul_indicator P.lifted_constraint_subspace.approximate_translations_of_small_range.red u _ _ (hw a')
  apply P.lifted_constraint_subspace.approximate_translations_of_small_range.injective
  refine (dual_coordinates_of_linear_combination (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ relative_module_height F a'))
    (fun a' i => P.lifted_constraint_subspace.approximate_translations_of_small_range.red (P.lifted_constraint_subspace.approximate_translations_of_small_range.coordinate_derivations_1 a' (w i))) (fun i => P.lifted_constraint_subspace.approximate_translations_of_small_range.red (u i))
    a b h_loc_10644 fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.lifted_constraint_subspace.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.lifted_constraint_subspace.Total).map_zero.symm

private theorem map_additive_constraint_coeffs (P : LocalizedReductionModel ρ h (FractionRing ρ.Red))
    {Γ : P.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies} {t : kˣ} (φ : P.lifted_constraint_subspace.GradedScalingLift Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.map_additive_coeffs (P.lifted_constraint_subspace.approximate_translations_of_small_range.base (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.lifted_constraint_subspace.approximate_translations_of_small_range.base (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) r) := by
  letI := P.algebra
  have hb : P.lifted_constraint_subspace.approximate_translations_of_small_range.base (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.approximate_translations_of_small_range.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have co_mul_vec_eq_map_of_real_mul_vec := φ.map_coord (ρ.red r)
  rw [φ.smul_on_grade n _ (ρ.reduction_mem_chart n r hr)] at co_mul_vec_eq_map_of_real_mul_vec
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at co_mul_vec_eq_map_of_real_mul_vec
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at co_mul_vec_eq_map_of_real_mul_vec
  | erw [map_smul, Algebra.smul_def] at co_mul_vec_eq_map_of_real_mul_vec
  exact co_mul_vec_eq_map_of_real_mul_vec

private theorem model_coordinate_base_change {E : Type} (ι : E → F.rank_condition_eq)
    (P : LocalizedReductionModel ρ h (FractionRing ρ.Red)) {Γ : P.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies} {t : kˣ}
    (φ : P.lifted_constraint_subspace.GradedScalingLift Γ t) (e : E) (a : Fin g) :
    φ.map_additive_coeffs (P.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.zero_value + g * F.unit_value_1 else 0)) *
        P.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P.patch ι e a) := by
  have hM := map_additive_constraint_coeffs P φ
    ((polynomial_system_theorem R K g F (localization_relation_of_weighted_sum_eq_zero K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold model_coordinate CompatibleCoordinateModel.weighted_norm_mul_le coordinate_factor_2
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.polynomial_compatibility_7
    rw [P.patch.scaled_minor_formula] at hu ⊢
    have hW := map_additive_constraint_coeffs P φ ((polynomial_system_theorem R K g F (localization_relation_of_weighted_sum_eq_zero K h) P.patch).1 P.patch.base)
    have hXY : P.lifted_constraint_subspace.approximate_translations_of_small_range.base (Ring.inverse (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (F.minor P.patch.base))) *
        P.lifted_constraint_subspace.approximate_translations_of_small_range.base (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.zero_value + g * F.unit_value_1)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.lifted_constraint_subspace.approximate_translations_of_small_range.base (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have h_loc_9544 := congrArg φ.map_additive_coeffs hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at h_loc_9544
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left h_loc_9544, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem field_reduction_criterion_2 : polynomial_ideal_condition_12 := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-relative_module_height F a)) := fun a => by
    rw [← localized_reduction_degree_compatibility P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -relative_module_height F i +
      (((if (i : ℕ) = 0 then F.zero_value + g * F.unit_value_1 else 0 : ℕ)) : ℤ) = 1 := by
    unfold relative_module_height
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.map_additive_coeffs (P.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, model_coordinate_base_change ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end w_arith.AbelianHeights_1.GradedOperatorExpansion
