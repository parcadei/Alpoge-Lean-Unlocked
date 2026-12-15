import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace nat_field_condition

open w_arith.V.SchemeSetting_1

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem differential_wedge_cons (p : ℕ) (a : K) (w : Fin p → K) :
    wedgeD_1 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold wedgeD_1
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem wedge_cons_eq_zero_of_differential_zero (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    wedgeD_1 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [differential_wedge_cons]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem wedge_d_cons_eq_smul (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    wedgeD_1 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • wedgeD_1 L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • wedgeD_1 L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [differential_wedge_cons, differential_wedge_cons, differential_wedge_cons, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem differential_eq_zero_of_algebraic [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem weighted_wedge_sum_eq_zero {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold gram_form_eq_quadratic_of_sum
  exact Finset.sum_eq_zero fun a _ => by rw [wedge_cons_eq_zero_of_differential_zero p s (y a) h, smul_zero]

theorem homogenize_mul_1 {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    gram_form_eq_quadratic_of_sum L (fun a => u * c a) y = u • gram_form_eq_quadratic_of_sum L c y := by
  simp [gram_form_eq_quadratic_of_sum, Finset.smul_sum, mul_smul]

end

theorem mem_of_pow_mem_1 {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end nat_field_condition

namespace nat_field_condition

open w_arith.V.SchemeSetting_1

theorem ten_variable_degree_induction {h_loc_19327 K K' : Type} [Field h_loc_19327] [CharZero h_loc_19327] [Field K] [Algebra h_loc_19327 K] [Field K']
    [Algebra h_loc_19327 K'] [Algebra K K'] [IsScalarTower h_loc_19327 K K'] [Algebra.IsAlgebraic K K']
    (trdeg : derivation_intermediate_valuation_condition) (matrix_submodule_structure : explicit_finite_place_condition) (dual : Dual) (extend : bombieri_lang_height_hypothesis)
    (hX : Nonempty (ProjectiveImageCriterion h_loc_19327 K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : gram_form_eq_quadratic_of_sum h_loc_19327 (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    gram_form_eq_quadratic_of_sum h_loc_19327 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg h_loc_19327 K hX
  obtain ⟨D, hD⟩ := (dual h_loc_19327 K n z).1 hz
  have hz' : IsTranscendenceBasis h_loc_19327 (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual h_loc_19327 K' n _).1 hz'
  have ring_hom_ext_of_surjective_mod : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend h_loc_19327 K h_loc_19327 K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply h_loc_19327 K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have h_loc_8800 : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (row_100 (D ∘ J) v) = row_100 (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold row_100
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [ring_hom_ext_of_surjective_mod]
  have h0 : gram_form_eq_quadratic_of_sum h_loc_19327 (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [gram_form_eq_quadratic_of_sum]
  have hK' := ((matrix_submodule_structure h_loc_19327 K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((matrix_submodule_structure h_loc_19327 K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, h_loc_8800, Fin.comp_cons]
      rfl)
  rw [key]
  simp [gram_form_eq_quadratic_of_sum]

theorem period_chart_integrality_of_transport {h_loc_19327 K K' : Type} [Field h_loc_19327] [Field K] [Algebra h_loc_19327 K] [Field K']
    [Algebra h_loc_19327 K'] [Algebra K K'] [IsScalarTower h_loc_19327 K K'] (root : LocalPeriodChart) (transport : matrix_family_continuity_condition)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (exh_100 : ∀ O : ValuationSubring K, (∀ a : h_loc_19327, algebraMap h_loc_19327 K a ∈ O) →
      regular_pluriform_at O (exists_branched_fibers_and_pullback (m + 1) (gram_form_eq_quadratic_of_sum h_loc_19327 c y) g))
    (O' : ValuationSubring K') (h_loc_12522 : ∀ a : h_loc_19327, algebraMap h_loc_19327 K' a ∈ O') :
    is_regular_differential O' (gram_form_eq_quadratic_of_sum h_loc_19327 (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : h_loc_19327, algebraMap h_loc_19327 K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact h_loc_12522 a
  obtain ⟨t1, c1, mixed_anticommutator_eq_scaled_delta, hc1, he⟩ := root h_loc_19327 K p m (O'.comap φ) (gram_form_eq_quadratic_of_sum h_loc_19327 c y) g hg (exh_100 _ hO)
  have ht := transport h_loc_19327 K h_loc_19327 K' φ p t t1 c y (fun a => c1 a / ∏ i, mixed_anticommutator_eq_scaled_delta a i) mixed_anticommutator_eq_scaled_delta
    (fun a => ⟨a, IsScalarTower.algebraMap_apply h_loc_19327 K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (mixed_anticommutator_eq_scaled_delta a i), fun a => ?_, ?_⟩
  · apply mem_of_pow_mem_1 _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [homogenize_mul_1]
    change u • gram_form_eq_quadratic_of_sum h_loc_19327 (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← homogenize_mul_1]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end nat_field_condition

namespace nat_field_condition

open w_arith.V.SchemeSetting_1

theorem wedge_sum_scalar_comparison {h_loc_19327 K Ω : Type} [Field h_loc_19327] [Field K] [Algebra h_loc_19327 K] [Field Ω] [Algebra K Ω]
    [Algebra h_loc_19327 Ω] [IsScalarTower h_loc_19327 K Ω] (X : ProjectiveImageCriterion h_loc_19327 K) (tendsto_inv_pow_at_top_zero h_loc_2974 : Ω) (hr : tendsto_inv_pow_at_top_zero ≠ 0)
    (hσ : h_loc_2974 ≠ 0) : Nonempty (ProjectiveImageCriterion h_loc_19327 (IntermediateField.adjoin K ({tendsto_inv_pow_at_top_zero, h_loc_2974} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({tendsto_inv_pow_at_top_zero, h_loc_2974} : Set Ω)
  let r : E := ⟨tendsto_inv_pow_at_top_zero, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_loc_2974, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have h_loc_17434 : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin h_loc_19327 (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin h_loc_19327 (Set.range X.x) :=
        X.integral_comparison_eq ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom h_loc_19327 K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({tendsto_inv_pow_at_top_zero, h_loc_2974} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have h_le_1793 : r ∈ A := IntermediateField.subset_adjoin h_loc_19327 _ ⟨_, hxr⟩
      have h_loc_12459 : σ ∈ A := IntermediateField.subset_adjoin h_loc_19327 _ ⟨_, h_loc_17434⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, h_le_1793, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, h_loc_12459, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', lie_bracket_eq_zero_of_ne, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ lie_bracket_eq_zero_of_ne

end nat_field_condition

namespace nat_field_condition

open w_arith.V.SchemeSetting_1

section

variable {h_loc_19327 E : Type} [Field h_loc_19327] [Field E] [Algebra h_loc_19327 E]

theorem wedge_vanishing_of_scaled_sums {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, wedgeD_1 h_loc_19327 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, wedgeD_1 h_loc_19327 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    gram_form_eq_quadratic_of_sum h_loc_19327 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD_1 h_loc_19327 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • wedgeD_1 h_loc_19327 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • wedgeD_1 h_loc_19327 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => wedge_d_cons_eq_smul p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • gram_form_eq_quadratic_of_sum h_loc_19327 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← homogenize_mul_1]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem gram_form_fin_cons {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : gram_form_eq_quadratic_of_sum h_loc_19327 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    gram_form_eq_quadratic_of_sum h_loc_19327 c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD_1 h_loc_19327 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • wedgeD_1 h_loc_19327 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [wedge_d_cons_eq_smul p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold gram_form_eq_quadratic_of_sum at h ⊢
  calc ∑ a, c a • wedgeD_1 h_loc_19327 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • wedgeD_1 h_loc_19327 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end nat_field_condition

namespace nat_field_condition

open w_arith.V.SchemeSetting_1

theorem prime_specialization_of_uniformizer {h_loc_19327 K : Type} [Field h_loc_19327] [Algebra h_loc_19327 ℂ] [CharZero h_loc_19327] [Field K] [Algebra h_loc_19327 K]
    (trdeg : derivation_intermediate_valuation_condition) (matrix_submodule_structure : explicit_finite_place_condition) (dual : Dual) (transport : matrix_family_continuity_condition) (extend : bombieri_lang_height_hypothesis)
    (root : LocalPeriodChart) (finite_place_valuation_condition_1 : ideal_valuation_condition_5) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (ProjectiveImageCriterion h_loc_19327 K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (exh_100 : ∀ O : ValuationSubring K, (∀ a : h_loc_19327, algebraMap h_loc_19327 K a ∈ O) →
      regular_pluriform_at O (exists_branched_fibers_and_pullback (m + 1) (gram_form_eq_quadratic_of_sum h_loc_19327 c y) f) ∧
        regular_pluriform_at O (exists_branched_fibers_and_pullback (m + 1) (gram_form_eq_quadratic_of_sum h_loc_19327 c y) (s * f))) :
    gram_form_eq_quadratic_of_sum h_loc_19327 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨tendsto_inv_pow_at_top_zero, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨h_loc_2974, h_le_6533⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have h_ne_zero_272 : tendsto_inv_pow_at_top_zero ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have h_ne_zero_797 : h_loc_2974 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at h_le_6533
    exact hs h_le_6533
  set E := IntermediateField.adjoin K ({tendsto_inv_pow_at_top_zero, h_loc_2974} : Set (AlgebraicClosure K))
  have h_loc_3054 : Nonempty (ProjectiveImageCriterion h_loc_19327 E) := wedge_sum_scalar_comparison hX.some tendsto_inv_pow_at_top_zero h_loc_2974 h_ne_zero_272 h_ne_zero_797
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨tendsto_inv_pow_at_top_zero, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_loc_2974, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext h_le_6533
  have hr1 : r ≠ 0 := fun h => h_ne_zero_272 (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := finite_place_valuation_condition_1 h_loc_19327 E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) h_loc_3054
    (fun O' h_loc_12522 => period_chart_integrality_of_transport root transport c y f r hf hr (fun O hO => (exh_100 O hO).1) O' h_loc_12522)
  have h2 := finite_place_valuation_condition_1 h_loc_19327 E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) h_loc_3054
    (fun O' h_loc_12522 => period_chart_integrality_of_transport root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (exh_100 O hO).2) O' h_loc_12522)
  have h3 := wedge_vanishing_of_scaled_sums σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply ten_variable_degree_induction (K' := E) trdeg matrix_submodule_structure dual extend hX c y s
  exact gram_form_fin_cons m σ (φ s) hσ _ _ h3

end nat_field_condition

theorem nat_field_condition : field_characteristic_condition := by
  intro trdeg matrix_submodule_structure dual transport extend root abs_value_valuation_data finite_place_valuation_condition_1 L K _ _ _ _ p m t c y f s
    hX hf exh_100
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact nat_field_condition.weighted_wedge_sum_eq_zero c y s (nat_field_condition.differential_eq_zero_of_algebraic hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := abs_value_valuation_data L K p (gram_form_eq_quadratic_of_sum L c y) f fun O hO => (exh_100 O hO).1
      have h2 := abs_value_valuation_data L K p (gram_form_eq_quadratic_of_sum L c y) (s * f) fun O hO => (exh_100 O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact nat_field_condition.prime_specialization_of_uniformizer trdeg matrix_submodule_structure dual transport extend root finite_place_valuation_condition_1 c y f s hX hf hs0
    exh_100

end w_arith.uniform_bombieri_lang
