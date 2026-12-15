import P.EffectiveFormBoundMono_M90605
import P.BasicCondition_M46707
import P.NumberFieldPolynomialCriterion_M94796

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1 w_arith.V.EffectiveForm_1

namespace is_regular

variable {K : Ground_1} {A : AbelianVariety_1 K} {r m : ℕ} {c : A.AffineRatioCover (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : HomogeneousCoefficientSystem ρ} {G₁ : ω.CompleteProjectiveAdditionLaws}
  {f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G₁.FieldValuedPoint Algebraic_1}

theorem alg_111 {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : Alg_102 a y x) : Alg_102 a' y x := by
  obtain ⟨H, hH, hb, exi_115⟩ := hx
  exact ⟨H, hH, ArithmeticGeometry_3.effective_form_bound_mono h hb, exi_115⟩

theorem torus_approximation_transfer (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.FieldValuedPoint Algebraic_1)} (hH : G₁.point_subgroup_condition_1 a H) :
    c.point_subgroup_condition_1 a' (arithmetic_geometry_condition_11.torus_approximation_of_linear_maps f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => alg_111 ha (hsize l),
    fun P y hy => ?_⟩
  rw [arithmetic_geometry_condition_11.mem_boundary_preimage_iff, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [ArithmeticGeometry_3.homogeneous_aeval_eq_zero_iff hδ hq, ArithmeticGeometry_3.homogeneous_aeval_eq_zero_iff hP hq]

theorem affine_ratio_cover_compatibility {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : Homogeneous_1 σ)
    (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) {P : A.FieldValuedPoint (algebraMap K Algebraic_1)}
    {x : Fin (r + 1) → Algebraic_1} (hx : c.affine_ratio_cover_point_coordinates P x) : (f (.ofMul P)).power_series_evaluation_condition σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact ArithmeticGeometry_3.homogeneous_aeval_eq_zero_iff ((hf P x).2 hx) he

end is_regular

open is_regular ArithmeticGeometry_3 in
theorem regularity_criterion : is_regular := by
  intro uniform_basis_bound presentation geometric_polynomial_criterion G G' blo_104 resize arithmetic_polynomial_condition_18 g K _ θ A r c hc κ σ hσ h_ne_zero_788 F _ h_loc_8778 P x n z hPx h_loc_12867
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, hlo_122, h_loc_23921, hgen, hf⟩ :=
    exists_homogeneous_chart_system uniform_basis_bound presentation geometric_polynomial_criterion resize hc
  letI : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_mem_1067 : (f (.ofMul P)).power_series_evaluation_condition σ := (affine_ratio_cover_compatibility hσ hf hPx).2 h_loc_12867
  have h_le_6114 : (n • f (.ofMul P)).BaseChangeCompatibility fun l => algebraMap F Algebraic_1 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, exists_weighted_homogeneous_monic_relation, h_loc_19600⟩ :=
    arithmetic_polynomial_condition_18 (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ hlo_122 (polynomial_size_mono (lem_100 blo_104 g) h_loc_23921) L o ζ
      hgen σ hσ (fun i => sized_mono (lem_100 blo_104 g) (h_ne_zero_788 i)) F Algebraic_1 (f (.ofMul P)) n z h_mem_1067 hn h_le_6114
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨arithmetic_geometry_condition_11.torus_approximation_of_linear_maps f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    torus_approximation_transfer hf (nested_growth_le blo_104 g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [arithmetic_geometry_condition_11.mem_boundary_preimage_iff, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((arithmetic_geometry_condition_11.mem_boundary_preimage_iff f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (affine_ratio_cover_compatibility hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation).trans (mul_nested_growth_le blo_104 g _)
  · refine h_loc_19600.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast nested_growth_le blo_104 g _) ?_)
    linarith [w_arith.V.ValuationIntegralityCriterion.log_abs_number_field_discr_nonneg_1 F]

end AbelianSetting_1
