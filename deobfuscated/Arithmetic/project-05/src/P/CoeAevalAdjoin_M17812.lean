module
public import P.LinearIndependentOfLocalMatrix_M86413
public import P.DerivationVanishesOfEmptySupport_M10844
public import P.AlgOfSizeCoord_M12867

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.smooth_presentation_comparison
open MvPolynomial Module

variable (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def adjoined_coordinates : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem coe_aeval_adjoin_2 (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (adjoined_coordinates S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem derivation_mem_adjoin (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem projective_chart_derivation (h_loc_4848 : projective_chart_derivation_formula) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.normalized_at o₁ ζ)
    {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} (combine_arithmetic_bounds : S.ω.projective_chart_condition_1 o ξ) (hP : P.BaseChangeCompatibility ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (h_loc_21805 : ∀ i, S.point_derivation_coordinate (D i) P = fun a => algebraMap S.E Ω (e i a)) (h_loc_18474 : ∀ i, ∀ x ∈ k', D i x = 0)
    (hlo_136 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.point_derivation_coordinate D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.stable_under_base_changed_endomorphism f).GeneratingPointData o (adjoined_coordinates S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (adjoined_coordinates S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let coordinate_values := adjoined_coordinates S k' ξ
  have exi_115 := coe_aeval_adjoin_2 S k' ξ f hf
  have h_le_115 : (S.ω.stable_under_base_changed_endomorphism f).projective_chart_condition_1 o coordinate_values :=
    ⟨combine_arithmetic_bounds.1, Subtype.ext combine_arithmetic_bounds.2.1, fun i => Subtype.ext ((exi_115 (S.ρ i)).trans (combine_arithmetic_bounds.2.2 i))⟩
  obtain ⟨d, hd⟩ := h_loc_4848 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have h_ne_zero_305 : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ combine_arithmetic_bounds ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have wed_100 : S.ω.value_1 a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (h_loc_21805 i) a, point_derivation_coordinate_eq_sum S combine_arithmetic_bounds hP]
        rfl
      rw [wed_100]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← exi_115]
      exact (aeval coordinate_values (map f (d a l))).2
  have h_loc_18421 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    derivation_mem_adjoin S k' ξ (D i) (h_loc_18474 i) (h_ne_zero_305 i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, h_loc_18421 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, h_loc_18474 i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have h_loc_302 : ∀ (E : Derivation k' K' K') a,
      (((S.ω.stable_under_base_changed_endomorphism f).value_1 a o coordinate_values E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (coordinate_values l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.stable_under_base_changed_endomorphism f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have h_loc_15145 : ∀ p, ((aeval coordinate_values (map f p) : K') : Ω) = aeval ξ p := exi_115
    unfold HomogeneousCoefficientSystem.value_1
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, h_loc_15145]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have h_loc_10732 : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have h_le_2290 : ∀ i a, (S.ω.stable_under_base_changed_endomorphism f).value_1 a o coordinate_values (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [h_loc_302, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (coordinate_values l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← point_derivation_coordinate_eq_sum S combine_arithmetic_bounds hP (D i) a, h_loc_21805 i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.stable_under_base_changed_endomorphism f).value_1 a o coordinate_values E
      map_add' := fun E E' => by
        funext a
        simp [HomogeneousCoefficientSystem.value_1, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [HomogeneousCoefficientSystem.value_1, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (h_le_2290 i (σ j)).trans ?_
      rw [h_loc_10732]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have h_loc_22266 : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h_mem_1513 : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, h_le_6526⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := k') (C := K') (K := Ω) E
    have h_loc_21589 : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact IntegralExtensions_2.derivation_zero_of_algebraic_3 (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) h_loc_21589
    have h_mem_390 : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have h_loc_3873 : ∀ s, S.point_derivation_coordinate D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [point_derivation_coordinate_eq_sum S combine_arithmetic_bounds hP]
      refine Eq.trans ?_ (h_loc_302 E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (h_le_6526 (coordinate_values l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [h_mem_1513]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (hlo_136 D' h_mem_390)
      rw [hD', h_loc_22266] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := h_le_6526 x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [h_loc_3873]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range coordinate_values) = ⊤ :=
    compositum_tower_compatibility K'.val coordinate_values fun z => z.2
  have h_loc_5482 := HomogeneousCoefficientSystem.projective_addition_of_nonvanishing h_loc_4848 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o coordinate_values
    h_le_115
  have h_le_85 : ∀ i a, (S.ω.stable_under_base_changed_endomorphism f).value_1 a o coordinate_values (Basis.mk hli commuting_matrix_polynomial_relation i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact h_le_2290 i a
  have hreg : ∀ b, (S.ω.stable_under_base_changed_endomorphism f).Λ b = ∅ → ∀ i l,
      Basis.mk hli commuting_matrix_polynomial_relation i (coordinate_values l / coordinate_values b) ∈ Algebra.adjoin k' (Set.range fun j => coordinate_values j / coordinate_values b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact h_loc_5482 (R i) (fun a => ⟨e' i a, (h_le_2290 i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, h_loc_10732] using this
  exact ⟨⟨h_le_115, hadj, n, Basis.mk hli commuting_matrix_polynomial_relation, e', hind, h_le_85, hreg⟩, σ, h_loc_10732, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end Corollaries_1.LogCotangent_1.smooth_presentation_comparison
