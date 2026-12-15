module
public import Mathlib.RingTheory.Nullstellensatz
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.generating_point_extension_condition
open MvPolynomial HomogeneousCoefficientSystem


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def chart_fiber_condition (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem chart_fiber_aeval (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    chart_fiber_condition ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem chart_fiber_condition.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : chart_fiber_condition ξ y w₁ v₁)
    (h₂ : chart_fiber_condition ξ y w₂ v₂) : chart_fiber_condition ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem chart_fiber_condition.exi_106 {ξ : n → K} {y : n → E} {w : K} {v : E} (h : chart_fiber_condition ξ y w v) :
    chart_fiber_condition ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem chart_fiber_condition.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : chart_fiber_condition ξ y w₁ v₁)
    (h₂ : chart_fiber_condition ξ y w₂ v₂) : chart_fiber_condition ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem chart_fiber_condition.exi_104 {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : chart_fiber_condition ξ y w v) (wed_100 : v ≠ 0) : chart_fiber_condition ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero wed_100 hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ wed_100]⟩

private theorem chart_fiber_aeval_1 {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, chart_fiber_condition ξ y (g m) (u m)) (q : MvPolynomial n E) : chart_fiber_condition ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem exists_chart_fiber_derivative {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, chart_fiber_condition ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v, chart_fiber_condition ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : chart_fiber_condition ξ y (ξ m) (y m) := by simpa using chart_fiber_aeval ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((chart_fiber_aeval ξ y p).mul h₂).add (hX.mul h₁)

private theorem chart_fiber_condition.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, chart_fiber_condition ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : chart_fiber_condition ξ z w v) :
    ∃ v', chart_fiber_condition ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have h_loc_6959 : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ h_loc_6959]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (chart_fiber_aeval_1 hσ a).mul ((chart_fiber_aeval_1 hσ d).exi_104 hy hd)⟩

private theorem normalized_gap_basis_bound [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem mem_aeval_range_of_fiber_condition [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, chart_fiber_condition ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases blo_104 : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := blo_104 ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply blo_104
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, tan_101⟩ := H y
        exact absurd (hy' q hq) tan_101
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem const_self_1 (c : S.G.FieldValuedPoint S.E) : S.const S.E c = c := by
  have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (FieldValuedPoint.base_change_compatible_rep c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact FieldValuedPoint.BaseChangeCompatibility.ext this (FieldValuedPoint.base_change_compatible_rep c)

private theorem exists_disjoint_reindexing (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem galois_map_point_action {P : S.G.FieldValuedPoint K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.projective_chart_condition_1 o ξ)
    (h_loc_17812 : P.BaseChangeCompatibility ξ) {b : S.G.FieldValuedPoint S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value_1 a o ξ D' = τ (S.ω.value_1 a o ξ D) := by
  have h1 := S.G.base_change_of_compatible_maps S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.point_derivation_coordinate_const D' b) a
  change S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.sum_assignment_terms S.homogeneous a (D'.restrictScalars S.k) h_loc_17812 h
  have e2 := S.G.sum_assignment_terms S.homogeneous a (D.restrictScalars S.k) h_loc_17812 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem point_derivation_of_generating_coordinates {P : S.G.FieldValuedPoint K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (combine_arithmetic_bounds : S.ω.projective_chart_condition_1 b ξ) (h_loc_17812 : P.BaseChangeCompatibility ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a))
    {c : S.G.FieldValuedPoint S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := exists_disjoint_reindexing S τ D
  have com_102 : ∀ a, S.ω.value_1 a b ξ D' = S.ω.value_1 a b ξ D := by
    intro a
    have h1 : S.ω.value_1 a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.sum_assignment_terms S.homogeneous a (D.restrictScalars S.k) h_loc_17812 combine_arithmetic_bounds).symm
    rw [galois_map_point_action S combine_arithmetic_bounds h_loc_17812 τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have house_zero_2 : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ combine_arithmetic_bounds ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := com_102 a
    simp only [HomogeneousCoefficientSystem.value_1, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have szp_100 : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact house_zero_2 m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := szp_100 (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem cone_condition_of_prime_windows {P : S.G.FieldValuedPoint K} {ξ : Fin (S.r + 1) → K} (h_loc_17812 : P.BaseChangeCompatibility ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (h_mem_1352 : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.FieldValuedPoint S.E, p.BaseChangeCompatibility y ∧ y b = 1 ∧ p ∈ S.binary_witt_polynomials P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [h_mem_1352])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact h_loc_17812.polynomial_window_estimate S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hρ ⟨b, hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_17812 hp h_mem_1352 hyb).2 hy⟩

private theorem chart_specialization_of_vanishing {P : S.G.FieldValuedPoint K} {ξ : Fin (S.r + 1) → K} (h_loc_17812 : P.BaseChangeCompatibility ξ) {a : S.G.FieldValuedPoint S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.BaseChangeCompatibility α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.FieldValuedPoint S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).BaseChangeCompatibility (fun m => aeval ξ (L m)) ∧ (a + c).BaseChangeCompatibility fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) ξ α hα
  obtain ⟨J, blo_104, hc⟩ := S.exists_joint_measure_of_steps A.val Subtype.val_injective φ
  let h_mem_1825 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_loc_14338 : (fun l => φ (h_mem_1825 l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (blo_104 P a).2 ⟨h_mem_1825, h_loc_17812, by rw [h_loc_14338]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, const_self_1] at h
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (blo_104 _ _).1 hsum
  choose L hL using fun m => (z m).2
  have h_mem_2075 : ∀ m, z m = aeval h_mem_1825 (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply h_mem_1825 A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact coordinate_height_bound_one
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [h_mem_2075 m, comp_aeval_apply, h_loc_14338]
    rw [e]
    exact hz2

private theorem point_derivation_of_constant_coordinates {P : S.G.FieldValuedPoint K} (hP : S.projective_polynomial_condition P) (H : AddSubgroup (S.G.FieldValuedPoint S.E))
    (hH : S.binary_witt_polynomials P = (H : Set (S.G.FieldValuedPoint S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (combine_arithmetic_bounds : S.ω.projective_chart_condition_1 b ξ) (h_loc_17812 : P.BaseChangeCompatibility ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', chart_fiber_condition ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, h_loc_12330⟩ := cone_condition_of_prime_windows S h_loc_17812 combine_arithmetic_bounds.1 combine_arithmetic_bounds.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose nonarchimedean_sum_le_one_mul adjoin_bound_of_polynomial_relation hda h_arg_289 using fun m => hK (D (ξ m))
  obtain ⟨z, hz, h_loc_8439⟩ := normalized_gap_basis_bound (ξ := ξ) (h := ∏ m, adjoin_bound_of_polynomial_relation m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at h_loc_8439
  obtain ⟨g, hg, hzb, h_loc_10879⟩ := cone_condition_of_prime_windows S h_loc_17812 combine_arithmetic_bounds.1 combine_arithmetic_bounds.2.1 hz
  have hDz : ∀ m, ∃ v', chart_fiber_condition ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (nonarchimedean_sum_le_one_mul m) / aeval z (adjoin_bound_of_polynomial_relation m), nonarchimedean_sum_le_one_mul m, adjoin_bound_of_polynomial_relation m, h_loc_8439 m (Finset.mem_univ m), h_arg_289 m,
      div_mul_cancel₀ _ (h_loc_8439 m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.point_subgroup P := by
    rw [S.mem_point_subgroup_iff]
    intro q hq
    rw [hH] at hq h_loc_12330 h_loc_10879 ⊢
    exact H.add_mem hq (H.sub_mem h_loc_12330 h_loc_10879)
  obtain ⟨T, hT⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S hP
  let c : S.point_subgroup P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have h_mem_1886 : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have h_loc_25163 : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, coefficient_norm_4, hL2⟩ := chart_specialization_of_vanishing S h_loc_17812 hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, h_loc_4062⟩ := hp.exists_nonzero_smul_of_common_image hL2
  have h_ne_zero_1086 : aeval z (L b) ≠ 0 := by
    have h := congrFun h_loc_4062 b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have h_loc_15154 : (P + S.const K (p - g)).BaseChangeCompatibility fun m => τ (ξ m) := by
    rw [← h_mem_1886]
    exact S.G.base_change_compatibility_map S.homogeneous _ h_loc_17812
  obtain ⟨w, -, hwe⟩ := coefficient_norm_4.exists_nonzero_smul_of_common_image h_loc_15154
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, combine_arithmetic_bounds.2.1, map_one] at h
    exact h.symm
  have h_loc_16258 : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have h_loc_12027 : ∃ v', chart_fiber_condition ξ z (τ (D (ξ l))) v' := by
    rw [← point_derivation_of_generating_coordinates S combine_arithmetic_bounds h_loc_17812 hgen D v hD τ h_mem_1886, h_loc_16258, Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := exists_chart_fiber_derivative D hDz (L l)
    obtain ⟨v₂, h₂⟩ := exists_chart_fiber_derivative D hDz (L b)
    have hi := (chart_fiber_aeval ξ z (L b)).exi_104 hz h_ne_zero_1086
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((chart_fiber_aeval ξ z (L l)).mul ((hi.mul hi).exi_106.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := chart_specialization_of_vanishing S h_loc_17812 hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', h_loc_8730⟩ := hg.exists_nonzero_smul_of_common_image hM2
  have h_loc_24619 : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun h_loc_8730 m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have h_loc_19902 : (P + S.const K (-(p - g))).BaseChangeCompatibility fun m => σ (ξ m) := by
    rw [← h_loc_25163]
    exact S.G.base_change_compatibility_map S.homogeneous _ h_loc_17812
  obtain ⟨w', -, h_arg_14415⟩ := hM1.exists_nonzero_smul_of_common_image h_loc_19902
  have h_loc_3427 : w' * aeval ξ (M b) = 1 := by
    have h := congrFun h_arg_14415 b
    simp only [Pi.smul_apply, smul_eq_mul, combine_arithmetic_bounds.2.1, map_one] at h
    exact h.symm
  have h_loc_19032 : ∀ m, chart_fiber_condition ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun h_arg_14415 m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [h_loc_24619, hzb, mul_one]; exact hu'
    have spe_100 : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [h_loc_24619, h_loc_24619, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show chart_fiber_condition ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left h_loc_3427, mul_comm, spe_100]
    exact (chart_fiber_aeval ξ y (M m)).mul ((chart_fiber_aeval ξ y (M b)).exi_104 hy hMb)
  obtain ⟨v₀, h₀⟩ := h_loc_12027
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) h_loc_19032
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem point_derivation_descent {P : S.G.FieldValuedPoint K} (hP : S.projective_polynomial_condition P) (H : AddSubgroup (S.G.FieldValuedPoint S.E))
    (hH : S.binary_witt_polynomials P = (H : Set (S.G.FieldValuedPoint S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.BaseChangeCompatibility x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have h_loc_17812 : P.BaseChangeCompatibility ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have h_mem_1352 : ξ b = 1 := div_self hxb
  have combine_arithmetic_bounds : S.ω.projective_chart_condition_1 b ξ := ⟨hb, h_mem_1352, fun i => h_loc_17812.polynomial_window_estimate S.homogeneous i⟩
  have hgen := SmoothHomogeneousPresentation.projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders S hP h_loc_17812 h_mem_1352
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact mem_aeval_range_of_fiber_condition fun y hy => point_derivation_of_constant_coordinates S hP H hH D v hD combine_arithmetic_bounds h_loc_17812 hgen l hy

end Corollaries_1.LogCotangent_1.generating_point_extension_condition
