module
public import P.DedekindIntegralityCondition_M09629
public import P.ExistsHomogeneousSubstitution_M95344
public import P.AddTwoSqLeWindow_M68743
public import P.ValueMul_M50492

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel
open NumberFieldCompositum NumberFieldTower_6


private lemma standard_monomial_point_estimate (h_subset_62 : ded_100) (h_mem_2241 : reduced_period_basis_and_differential_laws) (h_arg_12056 : BoundedCurveFrames genus_bound_1)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K) (y : K) (H : ℝ)
    (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M))
    (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100) (x : M → poi_100 F K) (z : FieldValuedPoint P.L F) (i₀ : M)
    (hK : IsCurveFunctionField F K) (eval2_smul_of_is_homogeneous : 𝓑.Smooth_1) (hi₀ : i₀ ∉ insert o (Set.range j))
    (mat_106 : ∀ i, Int_103 𝓑 y H (x i)) (hz : CompatiblePointEvaluation P z (Sum.elim q x))
    (dif_105 : (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0)
    (h_le_1971 : ∀ a, z.val (dual_number_eval_1 P j a o) ≠ 0)
    (hlo_168 : ∀ i ∉ insert o (Set.range j),
      z.val (dual_number_eval_1 P j a₀ i) ≠ 0 ∧ z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ≠ 0) :
    ∃ (IndependentResidueFamily : F[X][X]) (residue_approximation_of_discrete_norm distinguished_filtration : K) (e : ℕ) (eqv : Fin (prime_matrix_condition_of_siegel_geometry F K) ≃ 𝓑.sta_100),
      e ≤ genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ∧
      IntegralProjectiveFamily IndependentResidueFamily residue_approximation_of_discrete_norm distinguished_filtration ∧ DegreeLe_1 IndependentResidueFamily (genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K)) ∧ IndependentResidueFamily.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), IndependentResidueFamily.evalEval (z.val (tangent_minor_cross_identity P j o a₀ a₁ i))
        (∑ a : Fin (prime_matrix_condition_of_siegel_geometry F K), (e : F) ^ (a : ℕ) *
          (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i₀) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) *
            z.val (tangent_minor_cross_identity P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = value_1 (x i) f) ∧
      (∀ c : F, value_1 (x i) (algebraMap F K c) = c) ∧ ∀ f, value_1 (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (h_subset_62 F K).1 (x i)
  choose φ h_loc_2569 hφc h_loc_2392 using hφ
  obtain ⟨h_loc_23603, -, -, hgen, hbij⟩ := h_mem_2241 F K 𝓑
  have h_loc_8429 : prime_matrix_condition_of_siegel_geometry F K = Fintype.card 𝓑.sta_100 := hgen eval2_smul_of_is_homogeneous
  have h_loc_1021 : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.derivation_eq, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((mat_106 i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((mat_106 i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have h_mem_1625 : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (mat_106 i).1 _ (hs_mem i b)
  have h_loc_8310 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have weierstrass_root_parameters : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = value_1 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have h_mem_1033 : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = value_1 (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (h_mem_1625 i b)
  set V : Matrix 𝓑.sta_100 𝓑.sta_100 F := Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, complex_matrix_coefficient P j a b ∈ z.A ∧ z.val (complex_matrix_coefficient P j a b) = V⁻¹ a b := by
    intro a b
    let padic_differential_extension : Matrix 𝓑.sta_100 𝓑.sta_100 z.A := fun b' c => ⟨exi_110 P (.inr (j c)) b', (weierstrass_root_parameters (j c) b').1⟩
    have h2 : z.φ.mapMatrix padic_differential_extension = V := by
      ext b' c
      change z.φ ⟨_, (weierstrass_root_parameters (j c) b').1⟩ = value_1 (x (j c)) (𝓑.s b')
      rw [← val_eq_hom_of_mem_1 z (weierstrass_root_parameters (j c) b').1]
      exact (weierstrass_root_parameters (j c) b').2
    have h_loc_17015 : z.val (padic_differential_extension.det : P.L) = V.det := by
      rw [val_eq_hom_of_mem_1 z padic_differential_extension.det.2, ← h2, ← RingHom.map_det]
    have hinv : (padic_differential_extension.det : P.L)⁻¹ ∈ z.A := hz.inv _ padic_differential_extension.det.2 (by rw [h_loc_17015]; exact dif_105)
    have hdc : complex_matrix_coefficient P j a b = (padic_differential_extension.det : P.L)⁻¹ * (padic_differential_extension.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => exi_110 P (.inr (j c)) b') = z.A.subtype.mapMatrix padic_differential_extension := rfl
      simp only [complex_matrix_coefficient, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (padic_differential_extension.adjugate a b).2, ?_⟩
    rw [val_mul_of_mem_1 z hinv (padic_differential_extension.adjugate a b).2,
      value_inv_1 z padic_differential_extension.det.2 hinv (by rw [h_loc_17015]; exact dif_105), h_loc_17015,
      val_eq_hom_of_mem_1 z (padic_differential_extension.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have h_mem_1413 : ∀ a i, dual_number_eval_1 P j a i ∈ z.A ∧
      z.val (dual_number_eval_1 P j a i) = ∑ b, V⁻¹ a b * value_1 (x i) (𝓑.s b) := by
    intro a i
    have h := specialization_sum_2 z Finset.univ (fun b => complex_matrix_coefficient P j a b * exi_110 P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (weierstrass_root_parameters i b).1)
    refine ⟨h.1, ?_⟩
    rw [dual_number_eval_1, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [val_mul_of_mem_1 z (b := exi_110 P (.inr i) b) (hγ a b).1 (weierstrass_root_parameters i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (weierstrass_root_parameters i b).2
  have h_mem_451 : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (dual_number_eval_1 P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (dual_number_eval_1 P j a i)) = ∑ b, V⁻¹ a b * value_1 (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [IntermediateAdjoin.dual_eval_eq_sum_coordinates P j hi]
    have h := specialization_sum_2 z Finset.univ (fun b => complex_matrix_coefficient P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (h_mem_1033 i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [val_mul_of_mem_1 z (hγ a b).1 (h_mem_1033 i b).1, (hγ a b).2, (h_mem_1033 i b).2]
  let l : 𝓑.sta_100 → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ value_1 (x i) (l a) = z.val (dual_number_eval_1 P j a i) := by
    intro a i
    have h := sum_mem_and_value_sum (h_loc_2569 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (h_loc_8310 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_mem_1413 a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [value_mul (h_loc_2569 i) (h_loc_8310 i _) (hs_mem i b), hφc]
  have h_loc_13643 : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have h_loc_19869 : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      value_1 (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (dual_number_eval_1 P j a i)) := by
    intro a i hi
    rw [h_loc_13643]
    have h := sum_mem_and_value_sum (h_loc_2569 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (h_loc_8310 i _) (h_mem_1625 i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_mem_451 a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [value_mul (h_loc_2569 i) (h_loc_8310 i _) (h_mem_1625 i b), hφc]
  have h_mem_1341 : ∀ a i, z.val (dual_number_eval_1 P j a i) ≠ 0 → (dual_number_eval_1 P j a i)⁻¹ ∈ z.A ∧
      z.val (dual_number_eval_1 P j a i)⁻¹ = (z.val (dual_number_eval_1 P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (h_mem_1413 a i).1 h, value_inv_1 z (h_mem_1413 a i).1 (hz.inv _ (h_mem_1413 a i).1 h) h⟩
  have log_height_rat_cast_le_1 : ∀ a i, z.val (dual_number_eval_1 P j a₀ i) ≠ 0 → tangent_minor_cross_identity P j o a₀ a i ∈ z.A ∧
      z.val (tangent_minor_cross_identity P j o a₀ a i) = z.val (dual_number_eval_1 P j a i) / z.val (dual_number_eval_1 P j a o) /
        (z.val (dual_number_eval_1 P j a₀ i) / z.val (dual_number_eval_1 P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := h_mem_1341 a o (h_le_1971 a)
    obtain ⟨dot_product_singleton_words, v2⟩ := h_mem_1341 a₀ o (h_le_1971 a₀)
    have ad_cube_apply_eq_ad_apply : dual_number_eval_1 P j a₀ i * (dual_number_eval_1 P j a₀ o)⁻¹ ∈ z.A := mul_mem (h_mem_1413 a₀ i).1 dot_product_singleton_words
    have v3 : z.val (dual_number_eval_1 P j a₀ i * (dual_number_eval_1 P j a₀ o)⁻¹) ≠ 0 := by
      rw [val_mul_of_mem_1 z (h_mem_1413 a₀ i).1 dot_product_singleton_words, v2]
      exact mul_ne_zero hi (inv_ne_zero (h_le_1971 a₀))
    have number_field_polynomial_data_2 := hz.inv _ ad_cube_apply_eq_ad_apply v3
    have e : tangent_minor_cross_identity P j o a₀ a i = dual_number_eval_1 P j a i * (dual_number_eval_1 P j a o)⁻¹ *
        (dual_number_eval_1 P j a₀ i * (dual_number_eval_1 P j a₀ o)⁻¹)⁻¹ := by
      simp only [tangent_minor_cross_identity, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (h_mem_1413 a i).1 m1) number_field_polynomial_data_2, ?_⟩
    rw [val_mul_of_mem_1 z (mul_mem (h_mem_1413 a i).1 m1) number_field_polynomial_data_2, val_mul_of_mem_1 z (h_mem_1413 a i).1 m1, value_inv_1 z ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 v3,
      val_mul_of_mem_1 z (h_mem_1413 a₀ i).1 dot_product_singleton_words, v1, v2]
    simp only [div_eq_mul_inv]
  have h_ne_zero_974 : ∀ i, i ≠ o → i ∉ Set.range j → dual_number_eval_1 P j a₀ i ≠ 0 →
      dual_number_eval_1 P j a₁ o ≠ 0 → dual_number_eval_1 P j a₀ o ≠ 0 →
      finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i * dual_number_eval_1 P j a₀ i ^ 3 * dual_number_eval_1 P j a₁ o =
        dual_number_eval_1 P j a₀ o * (P.pd (.inr i) (dual_number_eval_1 P j a₁ i) * dual_number_eval_1 P j a₀ i -
          dual_number_eval_1 P j a₁ i * P.pd (.inr i) (dual_number_eval_1 P j a₀ i)) := by
    intro i h_loc_3846 hi h0 h1 h2
    have hr : tangent_minor_cross_identity P j o a₀ a₁ i =
        dual_number_eval_1 P j a₀ o / dual_number_eval_1 P j a₁ o * dual_number_eval_1 P j a₁ i / dual_number_eval_1 P j a₀ i := by
      simp only [tangent_minor_cross_identity, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (dual_number_eval_1 P j a₀ o / dual_number_eval_1 P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, IntermediateAdjoin.partial_dual_number_eval_eq_zero P j hi h_loc_3846]
    rw [finsum_over_fiber_eq_base_add_ite, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_loc_22669 : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have h_le_7000 : ∀ i ∉ insert o (Set.range j), finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i ∈ z.A ∧
      z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) * z.val (dual_number_eval_1 P j a₀ i) ^ 3 * z.val (dual_number_eval_1 P j a₁ o) =
        z.val (dual_number_eval_1 P j a₀ o) * (z.val (P.pd (.inr i) (dual_number_eval_1 P j a₁ i)) *
          z.val (dual_number_eval_1 P j a₀ i) - z.val (dual_number_eval_1 P j a₁ i) *
            z.val (P.pd (.inr i) (dual_number_eval_1 P j a₀ i))) := by
    intro i hi
    obtain ⟨h_loc_3846, hij⟩ := h_loc_22669 i hi
    have h0 := (hlo_168 i hi).1
    have bifiltration_and_deriv_compatibility_of_over := (log_height_rat_cast_le_1 a₁ i h0).1
    have m768693 := (h_mem_1341 a₀ i h0).1
    have ms : finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i ∈ z.A := by
      rw [finsum_over_fiber_eq_base_add_ite, div_eq_mul_inv]
      exact mul_mem (hz.der_100 _ _ bifiltration_and_deriv_compatibility_of_over) m768693
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (h_ne_zero_974 i h_loc_3846 hij (ne_zero_of_value_ne_zero z h0)
      (ne_zero_of_value_ne_zero z (h_le_1971 a₁))
      (ne_zero_of_value_ne_zero z (h_le_1971 a₀)))
    have m0 := (h_mem_1413 a₀ i).1
    have m1 := (h_mem_1413 a₁ i).1
    have p0 := (h_mem_451 a₀ i hij).1
    have p1 := (h_mem_451 a₁ i hij).1
    rwa [val_mul_of_mem_1 z (mul_mem ms (pow_mem m0 3)) (h_mem_1413 a₁ o).1, val_mul_of_mem_1 z ms (pow_mem m0 3),
      point_val_pow z m0, val_mul_of_mem_1 z (h_mem_1413 a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      point_val_sub z (mul_mem p1 m0) (mul_mem m1 p0), val_mul_of_mem_1 z p1 m0, val_mul_of_mem_1 z m1 p0] at e
  set κ : F := z.val (dual_number_eval_1 P j a₀ o) / z.val (dual_number_eval_1 P j a₁ o) with hκ
  set residue_approximation_of_discrete_norm : K := algebraMap F K κ * l a₁ / l a₀ with polynomial_criterion_of_level_bounds
  have hlo_200 : ∀ i ∉ insert o (Set.range j), value_1 (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (hlo_168 i hi).1
  have h_le_8110 : l a₀ ≠ 0 := ne_zero_of_value_ne_zero_1 (h_loc_2569 i₀) (hlo_200 i₀ hi₀)
  have h_mem_574 : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      value_1 (x i) (l a₀)⁻¹ = (value_1 (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨h_loc_2392 i _ (hlo_200 i hi), value_inv_of_mem (h_loc_2569 i) (hl a₀ i).1 (h_loc_2392 i _ (hlo_200 i hi)) (hlo_200 i hi)⟩
  have h_mem_1316 : ∀ i ∉ insert o (Set.range j), residue_approximation_of_discrete_norm ∈ (x i).1 ∧
      value_1 (x i) residue_approximation_of_discrete_norm = z.val (tangent_minor_cross_identity P j o a₀ a₁ i) := by
    intro i hi
    have e : residue_approximation_of_discrete_norm = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [polynomial_criterion_of_level_bounds, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (h_loc_8310 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (h_mem_574 i hi).1, ?_⟩
    rw [value_mul (h_loc_2569 i) m (h_mem_574 i hi).1, value_mul (h_loc_2569 i) (h_loc_8310 i κ) (hl a₁ i).1, hφc,
      (h_mem_574 i hi).2, (hl a₁ i).2, (hl a₀ i).2, (log_height_rat_cast_le_1 a₁ i (hlo_168 i hi).1).2, hκ]
    have := h_le_1971 a₀
    have := h_le_1971 a₁
    have := (hlo_168 i hi).1
    field_simp
  have h_loc_4286 : 𝓑.D residue_approximation_of_discrete_norm * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [polynomial_criterion_of_level_bounds, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_mem_893 : ∀ i ∉ insert o (Set.range j), 𝓑.D residue_approximation_of_discrete_norm ∈ (x i).1 ∧
      value_1 (x i) (𝓑.D residue_approximation_of_discrete_norm) = z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) * z.val (dual_number_eval_1 P j a₀ i) := by
    intro i hi
    obtain ⟨h_loc_3846, hij⟩ := h_loc_22669 i hi
    have packing_count := (mat_106 i).1 _ (h_mem_1316 i hi).1
    refine ⟨packing_count, ?_⟩
    have e := congrArg (value_1 (x i)) h_loc_4286
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, wei_121⟩ := h_loc_19869 a₀ i hij
    obtain ⟨d1, tez_100⟩ := h_loc_19869 a₁ i hij
    rw [value_mul (h_loc_2569 i) packing_count (pow_mem m0 2), value_pow_1 (h_loc_2569 i) m0,
      value_mul (h_loc_2569 i) (h_loc_8310 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      value_sub_3 (h_loc_2569 i) (mul_mem d1 m0) (mul_mem m1 d0), value_mul (h_loc_2569 i) d1 m0,
      value_mul (h_loc_2569 i) m1 d0, v0, v1, wei_121, tez_100] at e
    have hs := (h_le_7000 i hi).2
    have h0 := (hlo_168 i hi).1
    have h1 := h_le_1971 a₁
    have h2 := h_le_1971 a₀
    rw [hκ] at e
    have key : (value_1 (x i) (𝓑.D residue_approximation_of_discrete_norm) - z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) * z.val (dual_number_eval_1 P j a₀ i)) *
        (z.val (dual_number_eval_1 P j a₀ i) ^ 2 * z.val (dual_number_eval_1 P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have h_ne_zero_644 : 𝓑.D residue_approximation_of_discrete_norm ≠ 0 := ne_zero_of_value_ne_zero_1 (h_loc_2569 i₀) (by
    rw [(h_mem_893 i₀ hi₀).2]
    exact mul_ne_zero (hlo_168 i₀ hi₀).2 (hlo_168 i₀ hi₀).1)
  have trace_bound_of_entry_bounds : Transcendental F residue_approximation_of_discrete_norm := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact h_ne_zero_644 (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.sta_100),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ joint_arithmetic_bounds F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (eval2_smul_of_is_homogeneous b)
  have h_loc_9031 : ∀ (f : K) (c : F) (a : 𝓑.sta_100), f * 𝓑.D residue_approximation_of_discrete_norm = algebraMap F K c * l a →
      plane_parametrization_condition F residue_approximation_of_discrete_norm f := fun f c a hf => by
    unfold plane_parametrization_condition
    rw [h_loc_1021 residue_approximation_of_discrete_norm, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D residue_approximation_of_discrete_norm with h_arg_4937
  have hs0 : s ≠ 0 := div_ne_zero h_le_8110 h_ne_zero_644
  have h_loc_12347 : plane_parametrization_condition F residue_approximation_of_discrete_norm s :=
    h_loc_9031 s 1 a₀ (by rw [h_arg_4937, div_mul_cancel₀ _ h_ne_zero_644, map_one, one_mul])
  have h_loc_21212 : plane_parametrization_condition F residue_approximation_of_discrete_norm (residue_approximation_of_discrete_norm * s) := h_loc_9031 _ κ a₁ (by
    rw [h_arg_4937, mul_assoc, div_mul_cancel₀ _ h_ne_zero_644, polynomial_criterion_of_level_bounds, div_mul_cancel₀ _ h_le_8110])
  set scale : 𝓑.sta_100 → F := fun a => z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i₀) * z.val (dual_number_eval_1 P j a₀ o) /
    z.val (dual_number_eval_1 P j a o) with h_arg_47
  have eval_weighted_homogeneous_smul_1 : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (hlo_168 i₀ hi₀).2 (h_le_1971 a₀)) (h_le_1971 a)
  set σ' : 𝓑.sta_100 → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D residue_approximation_of_discrete_norm with h_arg_14694
  have h_loc_10069 : ∀ a, plane_parametrization_condition F residue_approximation_of_discrete_norm (σ' a) := fun a => h_loc_9031 _ (scale a) a (div_mul_cancel₀ _ h_ne_zero_644)
  have h_linIndep_4 : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at h_loc_23603 ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D residue_approximation_of_discrete_norm = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, h_arg_14694, div_mul_cancel₀ _ h_ne_zero_644, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D residue_approximation_of_discrete_norm = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := h_loc_23603 _ h2
    have wed_100 : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [wed_100]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr dif_105),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (eval_weighted_homogeneous_smul_1 a)
  let eqv : Fin (prime_matrix_condition_of_siegel_geometry F K) ≃ 𝓑.sta_100 := (finCongr h_loc_8429).trans (Fintype.equivFin _).symm
  obtain ⟨e, IndependentResidueFamily, he, h_le_3485, exists_weighted_homogeneous_monic_relation, hprim⟩ := h_arg_12056 F K hK residue_approximation_of_discrete_norm s trace_bound_of_entry_bounds hs0 h_loc_12347 h_loc_21212 (σ' ∘ eqv)
    (h_linIndep_4.comp _ eqv.injective) (fun a => h_loc_10069 (eqv a))
  refine ⟨IndependentResidueFamily, residue_approximation_of_discrete_norm, _, e, eqv, he, h_le_3485, exists_weighted_homogeneous_monic_relation, hprim, fun i hi => ?_⟩
  obtain ⟨associated_subspace_eq_span_orbit, h_arg_4535⟩ := h_mem_1316 i hi
  obtain ⟨packing_count, residue_vector_pair⟩ := h_mem_893 i hi
  have hD0 : value_1 (x i) (𝓑.D residue_approximation_of_discrete_norm) ≠ 0 := by
    rw [residue_vector_pair]
    exact mul_ne_zero (hlo_168 i hi).2 (hlo_168 i hi).1
  have h_mem_1756 : (𝓑.D residue_approximation_of_discrete_norm)⁻¹ ∈ (x i).1 := h_loc_2392 i _ hD0
  have h_loc_21105 := value_inv_of_mem (h_loc_2569 i) packing_count h_mem_1756 hD0
  have h_loc_8803 : ∀ a, σ' a ∈ (x i).1 ∧ value_1 (x i) (σ' a) =
      z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i₀) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) * z.val (tangent_minor_cross_identity P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D residue_approximation_of_discrete_norm)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (h_loc_8310 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m h_mem_1756, ?_⟩
    rw [value_mul (h_loc_2569 i) m h_mem_1756, value_mul (h_loc_2569 i) (h_loc_8310 i _) (hl a i).1, hφc, h_loc_21105, residue_vector_pair,
      (hl a i).2, (log_height_rat_cast_le_1 a i (hlo_168 i hi).1).2, h_arg_47]
    have := h_le_1971 a
    have := h_le_1971 a₀
    have := (hlo_168 i hi).1
    have := (hlo_168 i hi).2
    field_simp
  have ten_101 : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ value_1 (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨h_loc_8310 i _, hφc i _⟩
  have uniform_points_of_torsion_orbit_sum := sum_mem_and_value_sum (h_loc_2569 i) Finset.univ
    (fun a : Fin (prime_matrix_condition_of_siegel_geometry F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (h_loc_8803 (eqv a)).1 (ten_101 a.val).1)
  have h_loc_3471 := eval_eval_value_eq_zero (h_loc_2569 i) (hφc i) IndependentResidueFamily associated_subspace_eq_span_orbit uniform_points_of_torsion_orbit_sum.1 h_le_3485.root
  rw [h_arg_4535, uniform_points_of_torsion_orbit_sum.2] at h_loc_3471
  convert h_loc_3471 using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, value_mul (h_loc_2569 i) (h_loc_8803 (eqv a)).1 (ten_101 a.val).1, (ten_101 a.val).2,
    (h_loc_8803 (eqv a)).2, mul_comm]

theorem intermediate_field_point_bound : relative_generator_condition := by
  intro h_subset_62 h_mem_2241 h_arg_12056 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK eval2_smul_of_is_homogeneous _ hcard mat_106 hz dif_105
    h_le_1971 hlo_168
  classical
  obtain ⟨-, -, -, hgen, -⟩ := h_mem_2241 F K 𝓑
  have h_loc_6318 : prime_matrix_condition_of_siegel_geometry F K = Fintype.card 𝓑.sta_100 := hgen eval2_smul_of_is_homogeneous
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have h_le_1569 : 2 * genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.sta_100 + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨IndependentResidueFamily, residue_approximation_of_discrete_norm, distinguished_filtration, e, eqv, he, hM, hD, hP, hme_100⟩ :=
    standard_monomial_point_estimate h_subset_62 h_mem_2241 h_arg_12056 𝓑 y H q M P j o a₀ a₁ x z i₀ hK eval2_smul_of_is_homogeneous hi₀' mat_106 hz dif_105 h_le_1971
      (fun i hi => ⟨(hlo_168 i hi).1, (hlo_168 i hi).2.1⟩)
  have hconst := genus_expression_le hL (prime_matrix_condition_of_siegel_geometry F K)
  generalize hn : genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) = n at he hD h_le_1569 hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h_le_1569)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (tangent_minor_cross_identity P j o a₀ a₁ (pt m)), ∑ a : Fin (prime_matrix_condition_of_siegel_geometry F K), (e : F) ^ (a : ℕ) *
      (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i₀) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ (pt m)) *
        z.val (tangent_minor_cross_identity P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (abc_height_nonneg _).trans ((hlo_168 i₀ hi₀').2.2.1 a₀)
  have h_inj_65 : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra eva_108
    have hne' : (pt m : M) ≠ pt m' := fun h => eva_108 (pt.injective (Subtype.ext h))
    exact ((hlo_168 _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨PermutationTripleEncoding, h_loc_2486⟩ : ∃ PermutationTripleEncoding : ℕ, PermutationTripleEncoding = prime_matrix_condition_of_siegel_geometry F K ^ 2 * n + 2 * prime_matrix_condition_of_siegel_geometry F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ PermutationTripleEncoding := by
    rw [h_loc_2486]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ PermutationTripleEncoding * (1 + B) ∧ ht (p m).2 ≤ PermutationTripleEncoding * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := sum_power_height_estimate (prime_matrix_condition_of_siegel_geometry F K) n e he B hB
      (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i₀) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ (pt m)))
      (fun a => z.val (tangent_minor_cross_identity P j o a₀ (eqv a) (pt m))) ((hlo_168 i₀ hi₀').2.2.2 _ hi).2
      (fun a => (hlo_168 _ hi).2.2.1 _)
    rw [← h_loc_2486] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (hlo_168 _ hi).2.2.1 a₁
      _ ≤ PermutationTripleEncoding * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, h_loc_19600⟩ := distinct_coordinate_point_estimate IndependentResidueFamily residue_approximation_of_discrete_norm distinguished_filtration n hM hP hD p h_inj_65
    (fun m => hme_100 _ (hgd (pt m).2)) (PermutationTripleEncoding * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * IndependentResidueFamily, residue_approximation_of_discrete_norm, distinguished_filtration, IntermediateAdjoin.integral_projective_family_smul hM hc0,
    IntermediateAdjoin.degree_le_smul hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * PermutationTripleEncoding) + 1) : ℕ) : ℝ) ≤ G' (prime_matrix_condition_of_siegel_geometry F K) := by
    rw [h_loc_2486]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * PermutationTripleEncoding) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (PermutationTripleEncoding * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc height_1 (C (C c) * IndependentResidueFamily) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (PermutationTripleEncoding * (1 + B))) + 1)) := h_loc_19600
    _ ≤ ((N * N ^ N * (N * (2 * n * PermutationTripleEncoding) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (prime_matrix_condition_of_siegel_geometry F K) * (1 + B) := by gcongr

end Corollaries_1.Curves_1
