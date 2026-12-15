module
public import P.ExistsRightInverseOfLinearIndependent_M54595
public import P.MapPolynomialSubstitution_M07570
public import P.IntegralRelationOfRelativelyClosed_M48423
public import P.AevalMemIntermediateField_M72409
public import P.NumberFieldValuationConditionValid_M24059

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.absolute_value_comparison_condition
open MvPolynomial HomogeneousCoefficientSystem

variable (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem generating_point_empty_support_identity (hgen : S.ω.normalized_at o ζ) (Φ : S.ω.GeneratingPointData o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_mem_1387 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀}
    (int_109 : S.binary_witt_polynomials Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.projective_chart_condition_1 b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value_1 a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose is_homogeneous_det_1 h_diff_78 using fun a m => exists_homogenization_of_total_degree_le (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨coordinate_field_variable, hxP⟩ : ∃ P : S.G.FieldValuedPoint L, P.BaseChangeCompatibility x :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, h_ne_zero_407⟩ : ∃ o₁ e, S.ω.projective_chart_condition_1 o₁ e ∧ (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e :=
    FieldValuedPoint.exists_compatible_coordinates S.homogeneous _
  have h_diff : Z.Specialises_1 S.E (0 : S.G.FieldValuedPoint S.E) := by
    have : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials Z := by rw [int_109]; trivial
    exact this
  have h_mem_190 : Z.1.rep o₁ ≠ 0 := h_diff.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep Z) h_ne_zero_407 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_arg_5646⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_loc_4923 : Z.BaseChangeCompatibility w := h_arg_5646 ▸ (FieldValuedPoint.base_change_compatible_rep Z).smul (inv_ne_zero h_mem_190)
  have hwo : w o₁ = 1 := by simp [h_arg_5646, h_mem_190]
  have hwc : S.ω.projective_chart_condition_1 o₁ w := ⟨he.1, hwo, fun i => h_loc_4923.polynomial_window_estimate S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (FieldValuedPoint.specialises_iff_vanishing h_loc_4923 h_ne_zero_407 hwo he.2.1).1 h_diff
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨matrix_family_regular_at, h_arg_12080, h_arg_13122⟩ := theta_embedding_of_point_specialization.tensor_product_independence i₀ i₁ hi 0 D
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) coordinate_field_variable).BaseChangeCompatibility fun m => i₁ (x m) :=
    S.G.base_change_compatibility_map S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).BaseChangeCompatibility fun m => i₀ (w m) :=
    S.G.base_change_compatibility_map S.homogeneous _ h_loc_4923
  generalize h_loc_21112 : S.G.map S.homogeneous (i₁.restrictScalars S.k) coordinate_field_variable = base_point_free_map_condition at hX
  generalize h_loc_14994 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = block_submodule at hW
  have h_mem_1021 : S.binary_witt_polynomials (base_point_free_map_condition - block_submodule) = Set.univ := by
    obtain ⟨ex, hex⟩ := normalized_valuation_condition_2.exists_specialization_over_base S coordinate_field_variable
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises_1 S.E (ex - p) := by
      have : ex - p ∈ S.binary_witt_polynomials Z := by rw [int_109]; trivial
      exact this
    have := HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.field_point_specialization_comparison S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_loc_21112, h_loc_14994, sub_sub_cancel] at this
    exact this
  let h_loc_24705 := AlgebraicClosure K
  let h_loc_12919 : S.E →ₐ[S.k] h_loc_24705 := IsAlgClosed.lift
  letI : Algebra S.E h_loc_24705 := h_loc_12919.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E h_loc_24705 := IsScalarTower.of_algebraMap_eq fun c => (h_loc_12919.commutes c).symm
  have h_loc_20620 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K h_loc_24705 (ζ m)) q = algebraMap K h_loc_24705 (aeval ζ q) := fun q =>
    intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.k K h_loc_24705) ζ q
  have h_loc_20118 : S.ω.projective_chart_condition_1 o fun m => algebraMap K h_loc_24705 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K h_loc_24705 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [h_loc_20620, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, h_loc_16244⟩ : ∃ P : S.G.FieldValuedPoint h_loc_24705, P.BaseChangeCompatibility fun m => algebraMap K h_loc_24705 (ζ m) :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_20118.2.2 ⟨o, h_loc_20118.1, by simp [hgen.1.2.1]⟩
  have h_loc_4889 : (base_point_free_map_condition - block_submodule).Specialises_1 S.E Z₁ := normalized_valuation_condition_2.witt_specialization_of_surjective S h_mem_1021 h_loc_24705 Z₁
  have h_loc_9511 : (base_point_free_map_condition - block_submodule).1.rep o ≠ 0 :=
    h_loc_4889.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep _) h_loc_16244 (by simp [hgen.1.2.1])
  obtain ⟨y, h_arg_2900⟩ : ∃ y, y = ((base_point_free_map_condition - block_submodule).1.rep o)⁻¹ • (base_point_free_map_condition - block_submodule).1.rep := ⟨_, rfl⟩
  have h_loc_14519 : (base_point_free_map_condition - block_submodule).BaseChangeCompatibility y := h_arg_2900 ▸ (FieldValuedPoint.base_change_compatible_rep _).smul (inv_ne_zero h_loc_9511)
  have hyo : y o = 1 := by simp [h_arg_2900, h_loc_9511]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (FieldValuedPoint.specialises_iff_vanishing h_loc_14519 h_loc_16244 hyo h_loc_20118.2.1).1 h_loc_4889 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, h_loc_20620] at h
    exact (map_eq_zero_iff _ (algebraMap K h_loc_24705).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', exi_115⟩ := exists_homogenization_of_total_degree_le q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [exi_115 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (base_point_free_map_condition - block_submodule) q' _ hq' h0
    rw [← exi_115 M y hyo, h_arg_2900, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := exists_alg_hom_of_same_relations_1 ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_mem_1387
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_exists_169 : (base_point_free_map_condition - block_submodule).BaseChangeCompatibility fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact h_loc_14519.smul (inv_ne_zero hyb)
  have h_loc_9727 : S.ω.projective_chart_condition_1 b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self h_mem_1387, map_one], fun i => h_exists_169.polynomial_window_estimate S.homogeneous i⟩
  have com_102 : ∀ a, S.ω.value_1 a b (fun m => κ (ζ m / ζ b)) (matrix_family_regular_at.restrictScalars S.k) =
      i₁ (S.ω.value_1 a b x D) := by
    intro a
    have e1 := S.G.sum_assignment_terms S.homogeneous a (matrix_family_regular_at.restrictScalars S.k) h_exists_169 h_loc_9727
    have e2 := S.G.base_change_of_compatible_maps S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (matrix_family_regular_at.restrictScalars S.k) (fun t => h_arg_13122 t) coordinate_field_variable
    have spe_100 := S.G.base_change_of_compatible_maps S.homogeneous (i₀.restrictScalars S.k) a 0 (matrix_family_regular_at.restrictScalars S.k)
      (fun t => by simpa using h_arg_12080 t) Z
    have finite_prime_condition_of_max_valuation_diff : S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.sum_assignment_terms S.homogeneous a _ h_loc_4923 hwc]
      simp [HomogeneousCoefficientSystem.value_1]
    rw [h_loc_21112] at e2
    rw [h_loc_14994, finite_prime_condition_of_max_valuation_diff, map_zero] at spe_100
    rw [← e1, map_sub, e2, spe_100, sub_zero, S.G.sum_assignment_terms S.homogeneous a _ hxP hx]
    rfl
  have h_mem_1950 : (0 : S.G.FieldValuedPoint L).BaseChangeCompatibility fun m => algebraMap S.E L (e m) := by
    have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_ne_zero_407
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L coordinate_field_variable (0 : S.G.FieldValuedPoint L) x _ hxP h_mem_1950
  have hu : coordinate_field_variable.BaseChangeCompatibility fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L coordinate_field_variable (0 : S.G.FieldValuedPoint L) x _ hxP h_mem_1950 j l₀ hjl
    have h' : (coordinate_field_variable - 0).BaseChangeCompatibility _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨c, hc, h_loc_24253⟩ := hxP.exists_nonzero_smul_of_common_image hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.value_1 a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (is_homogeneous_det_1 a l)
  have h_loc_24996 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, map_polynomial_substitution φ hφ, h_loc_24996]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ h_loc_13141 h_arg_13682 analytic_polynomial_condition_of_special_linear
    have blo_104 : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        derivation_polynomial_chain_rule φ hφ Δ D h_loc_13141 h_arg_13682 x]
      simp only [J, map_sum, map_mul]
    have hq := derivation_of_homogeneous_forms Δ (fun m => φ (Λ m)) analytic_polynomial_condition_of_special_linear N (fun a => d a l) (fun a => is_homogeneous_det_1 a l)
      (fun a => h_diff_78 a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, blo_104, map_polynomial_substitution φ hφ]
  let h_loc_16485 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_loc_21634 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_loc_16960 : ∀ c : S.k, h_loc_16485 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_loc_16485, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_loc_8339 : ∀ c : S.k, h_loc_21634 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_loc_21634]
  have special_linear : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_loc_16485 P = 0 → h_loc_21634 P = 0 := fun P hP =>
    eval_eq_zero_of_tensor_injective i₁ i₀ hi w e hwe P hP
  have h_loc_8515 : ∀ m, h_loc_21634 (Λ m) = c * x m := by
    intro m
    rw [hΛ L h_loc_21634 h_loc_8339]
    have := congrFun h_loc_24253 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have h_le_2620 : (Sum.elim (fun t => h_loc_21634 (C (x t))) fun s => h_loc_21634 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_loc_21634]
    rw [h_le_2620]
  have h_loc_14853 : ∀ m, h_loc_16485 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_loc_16485 h_loc_16960]
    have h_le_2620 : (Sum.elim (fun t => h_loc_16485 (C (x t))) fun s => h_loc_16485 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_loc_16485]
    rw [h_le_2620]
  have hcb : h_loc_21634 (Λ b) = c := by rw [h_loc_8515, hx.2.1, mul_one]
  have hMb : h_loc_16485 (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ special_linear _ h0)
  have h_ne_zero_1172 : h_loc_16485 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := special_linear _ h0
    rw [hΛ L h_loc_21634 h_loc_8339] at this
    rw [← this]
    have h_le_2620 : (Sum.elim (fun t => h_loc_21634 (C (x t))) fun s => h_loc_21634 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_loc_21634]
    rw [h_le_2620]
  have h_loc_304 : (base_point_free_map_condition - block_submodule).BaseChangeCompatibility fun m => h_loc_16485 (Λ m) := by
    have h := S.G.sound M base_point_free_map_condition block_submodule _ _ hX hW j l₀ (by rw [← h_loc_14853]; exact h_ne_zero_1172)
    have e' : (fun m => h_loc_16485 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_loc_14853
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := h_loc_14519.exists_nonzero_smul_of_common_image h_loc_304
  have h_loc_1570 : ∀ m, h_loc_16485 (Λ m) / h_loc_16485 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have h_le_1633 : h_loc_16485 Q = 0 := by
    rw [key M h_loc_16485 h_loc_16960 (matrix_family_regular_at.restrictScalars S.k) (fun t => by simpa [h_loc_16485] using h_arg_13122 t)
      (fun s => by simpa [h_loc_16485] using h_arg_12080 (w s)) hMb]
    simp only [h_loc_1570]
    have h_loc_14091 : ∀ a, h_loc_16485 (C (v a)) = S.ω.value_1 a b (fun m => κ (ζ m / ζ b)) (matrix_family_regular_at.restrictScalars S.k) :=
      fun a => by rw [com_102 a]; simp [h_loc_16485, v]
    simp only [h_loc_14091]
    rw [← projective_derivation_polynomial_sum S.homogeneous Φ hb h_mem_1387 d hd κ (matrix_family_regular_at.restrictScalars S.k) l, sub_self, mul_zero]
  have h_loc_23428 := special_linear Q h_le_1633
  rw [key L h_loc_21634 h_loc_8339 (D.restrictScalars S.k) (fun t => by simp [h_loc_21634]) (fun s => by simp [h_loc_21634])
    (by rw [hcb]; exact hc)] at h_loc_23428
  have hxq : ∀ m, h_loc_21634 (Λ m) / h_loc_21634 (Λ b) = x m := fun m => by
    rw [h_loc_8515, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at h_loc_23428
  rcases mul_eq_zero.1 h_loc_23428 with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [h_loc_21634, v] using h

end Corollaries_1.LogCotangent_1.absolute_value_comparison_condition
