module
public import P.ResidueCongrMul_M92984

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField w_arith.V

open FieldAdjunction_1 in
theorem polynomial_absolute_value_criterion : absolute_value_height_condition_2 := by
  intro exists_square_parameter_configuration k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := exists_factor_of_residue_zero (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := exists_factor_of_residue_zero (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, h_loc_19449, hs⟩ := exists_factor_of_residue_zero (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, h_arg_9967, hw⟩ := exists_factor_of_residue_zero (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := rational_eval_of_projective_valuation hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := rational_eval_of_projective_valuation hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := eval_of_nested_relation hG'
  obtain ⟨Γ₂, B₂, hB₂, -, h_arg_6772⟩ := exists_square_parameter_configuration k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, h_arg_10151⟩ := exists_square_parameter_configuration k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (exceptional_specializations G ∪ exceptional_specializations G' ∪ exceptional_specializations (derivative G') ∪ exceptional_specializations (C G.leadingCoeff) ∪
    exceptional_specializations (C G'.leadingCoeff) ∪ exceptional_specializations P₁ ∪ exceptional_specializations Q₁ ∪ exceptional_specializations P₂ ∪ exceptional_specializations Q₂ ∪ exceptional_specializations P₃ ∪ exceptional_specializations Q₃ ∪
    exceptional_specializations P₄ ∪ exceptional_specializations Q₄), ?_⟩
  intro F _ irreducibility_scalar h_loc_20176 K _ _ t₁ y₁ orbit_height
  have hc : ∀ P : k[X][X], (∀ c ∈ exceptional_specializations P, c ∈ Γ₁ ∪ Γ₂ ∪ (exceptional_specializations G ∪ exceptional_specializations G' ∪ exceptional_specializations (derivative G') ∪
      exceptional_specializations (C G.leadingCoeff) ∪ exceptional_specializations (C G'.leadingCoeff) ∪ exceptional_specializations P₁ ∪ exceptional_specializations Q₁ ∪ exceptional_specializations P₂ ∪ exceptional_specializations Q₂ ∪
      exceptional_specializations P₃ ∪ exceptional_specializations Q₃ ∪ exceptional_specializations P₄ ∪ exceptional_specializations Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ irreducibility_scalar.A :=
    fun P hP => coeff_mem_of_exceptional_mem P fun c hc => h_loc_20176.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have h_loc_16877 := hc G' (by intro c hc; simp [hc])
  have continuous_dbar_norm_sq_sum := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ irreducibility_scalar.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have h_loc_25144 : ∀ j, G'.leadingCoeff.coeff j ∈ irreducibility_scalar.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have h_le_4040 := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, h_arg_3578, h_mem_1253, hzt, hzy, -⟩ := h_arg_10151 K (push K irreducibility_scalar) ⟨fun g hg => h_loc_20176.1 g (by simp [hg]), h_loc_20176.2⟩ t₁ y₁
    (by rw [spec_push, eval_map_eq_eval_ring_hom]; exact orbit_height.root)
    (by rw [map_polynomial_at_point_push, eval_map, ← aeval_def]; exact rational_eval_of_projective_valuation orbit_height.transcendental (map_monic_at_point_ne_zero irreducibility_scalar hB₁))
  have projective_filtration_family : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    h_arg_3578.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ irreducibility_scalar.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => eval_eval_mem_point_ring h_mem_1253 P hP ha hb
  have ht₁ : t₁ = (spec irreducibility_scalar P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec irreducibility_scalar Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (projective_filtration_family s (by simp)) (projective_filtration_family w (by simp))
    rw [← hzt, val_aeval_div z (projective_filtration_family t (by simp)) hQ.1 (projective_filtration_family _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (projective_filtration_family s (by simp)) (projective_filtration_family w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec irreducibility_scalar P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec irreducibility_scalar Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (projective_filtration_family s (by simp)) (projective_filtration_family w (by simp))
    rw [← hzy, val_aeval_div z (projective_filtration_family y (by simp)) hQ.1 (projective_filtration_family _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (projective_filtration_family s (by simp)) (projective_filtration_family w (by simp))).2, hQ.2]
  have h_le_5206 : s₁ = (spec irreducibility_scalar P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec irreducibility_scalar Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (projective_filtration_family t (by simp)) (projective_filtration_family y (by simp))
    rw [hs₁, val_aeval_div z (projective_filtration_family s (by simp)) hQ.1 (projective_filtration_family _ (by simp)) h_loc_19449 hs,
      (ev P₃ c₃ t y (projective_filtration_family t (by simp)) (projective_filtration_family y (by simp))).2, hQ.2, hzt, hzy]
  have h_loc_8161 : w₁ = (spec irreducibility_scalar P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec irreducibility_scalar Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ h_le_4040 t y (projective_filtration_family t (by simp)) (projective_filtration_family y (by simp))
    rw [hw₁, val_aeval_div z (projective_filtration_family w (by simp)) hQ.1 (projective_filtration_family _ (by simp)) h_arg_9967 hw,
      (ev P₄ c₄ t y (projective_filtration_family t (by simp)) (projective_filtration_family y (by simp))).2, hQ.2, hzt, hzy]
  have scaled_root_bound : (spec irreducibility_scalar G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' h_loc_16877 s w (projective_filtration_family s (by simp)) (projective_filtration_family w (by simp))).2, hG'.root, place_val_zero]
  have hlc : aeval s₁ (map_polynomial_at_point irreducibility_scalar G'.leadingCoeff) ≠ 0 := by
    have h := aeval_mem_and_value h_mem_1253 _ h_loc_25144 (projective_filtration_family s (by simp))
    rw [← h.2]
    exact specialization_bound_of_alg_size z h.1 (projective_filtration_family _ (by simp)) hl'
  have log_height_nat_cast_le_finrank_mul : (spec irreducibility_scalar G').natDegree = G'.natDegree :=
    nat_degree_specialization irreducibility_scalar fun h => hlc (by rw [h, map_zero])
  have h_loc_8598 : (spec irreducibility_scalar G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := spec_map_ne_zero_of_leading_coeff irreducibility_scalar _ hlc
  have h_mem_1026 : (spec irreducibility_scalar G').map (eval_adjoin_simple s₁) ≠ 0 :=
    spec_map_ne_zero_of_leading_coeff irreducibility_scalar _ fun h => hlc (by rw [← coe_adjoin_polynomial, h]; rfl)
  have trace_bound_of_entry_bounds : Transcendental F s₁ :=
    transcendental_ratio_specialization (spec irreducibility_scalar G') (spec irreducibility_scalar P₁) (spec irreducibility_scalar Q₁) h_loc_8598 scaled_root_bound (ht₁ ▸ orbit_height.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← orbit_height.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := is_integral_of_monic_relation h_mem_1026 scaled_root_bound
  refine ⟨s₁, w₁, trace_bound_of_entry_bounds, hadj, scaled_root_bound, log_height_nat_cast_le_finrank_mul ▸ hG'.natDegree_pos, ?_⟩
  rw [linear_independent_smul_generator hadj hint]
  refine le_antisymm ?_ (algebraic_size_bound h_mem_1026 scaled_root_bound)
  let ι := algebraMap K (AlgebraicClosure K)
  have h_loc_15719 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have h_loc_21911 : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    trace_bound_of_entry_bounds ⟨p, hp, ι.injective (by rw [derivation_aeval_eq_sum ι h_loc_15719, h0, map_zero])⟩
  have h_loc_13462 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (map_polynomial_at_point irreducibility_scalar G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← derivation_aeval_eq_sum ι h_loc_15719]
    exact (_root_.map_ne_zero ι).mpr hlc
  have h_le_1675 := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, log_height_nat_cast_le_finrank_mul, coeff_specialization_2]; exact h_loc_13462)
  rw [← h_le_1675]
  refine (degree_le_of_simple_root_subset (spec_map_ne_zero_of_leading_coeff irreducibility_scalar _ h_loc_13462)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec irreducibility_scalar G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', h_arg_6939, h_mem_991, h_arg_13319, h_arg_1391, -⟩ := h_arg_6772 (AlgebraicClosure K) (push _ irreducibility_scalar)
    ⟨fun g hg => h_loc_20176.1 g (by simp [hg]), h_loc_20176.2⟩ (ι s₁) w' (by rw [spec_push, eval_map_eq_eval_ring_hom]; exact hw'')
    (by rw [map_polynomial_at_point_push, eval_map, ← aeval_def]; exact rational_eval_of_projective_valuation h_loc_21911 (map_monic_at_point_ne_zero irreducibility_scalar hB₂))
  have h_mem_736 : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := h_arg_6939.1
  have eval_sum_eq_zero_map : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ irreducibility_scalar.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => eval_eval_mem_point_ring h_mem_991 P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have h_mem_2016 : (spec irreducibility_scalar G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (eval_sum_eq_zero_map G cG t y (h_mem_736 t (by simp)) (h_mem_736 y (by simp))).2, hG.root, place_val_zero]
  have hlt : aeval t' (map_polynomial_at_point irreducibility_scalar G.leadingCoeff) ≠ 0 := by
    have h := aeval_mem_and_value h_mem_991 _ cl (h_mem_736 t (by simp))
    rw [← h.2]
    exact specialization_bound_of_alg_size z' h.1 (h_mem_736 _ (by simp)) hl
  have intermediate_field_valuation_condition_holds_3 : ι s₁ = (spec irreducibility_scalar P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec irreducibility_scalar Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := eval_sum_eq_zero_map Q₃ d₃ t y (h_mem_736 t (by simp)) (h_mem_736 y (by simp))
    rw [← h_arg_13319, val_aeval_div z' (h_mem_736 s (by simp)) hQ.1 (h_mem_736 _ (by simp)) h_loc_19449 hs,
      (eval_sum_eq_zero_map P₃ c₃ t y (h_mem_736 t (by simp)) (h_mem_736 y (by simp))).2, hQ.2]
  have hwv : w' = (spec irreducibility_scalar P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec irreducibility_scalar Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := eval_sum_eq_zero_map Q₄ h_le_4040 t y (h_mem_736 t (by simp)) (h_mem_736 y (by simp))
    rw [← h_arg_1391, val_aeval_div z' (h_mem_736 w (by simp)) hQ.1 (h_mem_736 _ (by simp)) h_arg_9967 hw,
      (eval_sum_eq_zero_map P₄ c₄ t y (h_mem_736 t (by simp)) (h_mem_736 y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    transcendental_ratio_specialization (spec irreducibility_scalar G) (spec irreducibility_scalar P₃) (spec irreducibility_scalar Q₃) (spec_map_ne_zero_of_leading_coeff irreducibility_scalar _ hlt) h_mem_2016 (intermediate_field_valuation_condition_holds_3 ▸ h_loc_21911)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (transcendental_adjoin_equiv orbit_height.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (eval_adjoin_simple t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, adjoin_map_polynomial]
      exact coe_adjoin_polynomial t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := minpoly_eval_eq_zero orbit_height φ₀ y'' (by rw [eval₂_map, hφ₀]; exact h_mem_2016)
  set σ := exists_countable_compatible_extension orbit_height φ₀ y'' hz₀
  have h_loc_48 : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, extension_algebra_map]
    simp [φ₀]
  have h_loc_20095 : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (eval_adjoin_simple t₁ X) := by simp [eval_adjoin_simple]
    rw [h1, extension_algebra_map, ← RingHom.comp_apply, hφ₀]
    simp
  have h_loc_4598 : σ y₁ = y'' := extension_apply_generator orbit_height φ₀ y'' hz₀
  have h_ne_zero_788 : σ s₁ = ι s₁ := by
    rw [intermediate_field_valuation_condition_holds_3, h_le_5206, map_div₀, map_eval₂ σ h_loc_48, map_eval₂ σ h_loc_48, h_loc_20095, h_loc_4598]
  have h_loc_17423 : σ w₁ = w' := by
    rw [hwv, h_loc_8161, map_div₀, map_eval₂ σ h_loc_48, map_eval₂ σ h_loc_48, h_loc_20095, h_loc_4598]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← specialize_derivative irreducibility_scalar G' h_loc_16877, ← h_arg_13319, ← h_arg_1391,
      ← (eval_sum_eq_zero_map (derivative G') continuous_dbar_norm_sq_sum s w (h_mem_736 s (by simp)) (h_mem_736 w (by simp))).2]
    have h := eval_sum_eq_zero_map (derivative G') continuous_dbar_norm_sq_sum s w (h_mem_736 s (by simp)) (h_mem_736 w (by simp))
    exact specialization_bound_of_alg_size z' h.1 (h_mem_736 _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (eq_on_adjoin_simple σ ι h_loc_48 h_loc_15719 h_ne_zero_788 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← h_loc_17423, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end Corollaries_1.Curves_1
