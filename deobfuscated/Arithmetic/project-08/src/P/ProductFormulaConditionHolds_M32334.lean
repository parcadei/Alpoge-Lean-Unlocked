module
public import P.AlgOfSizeMono_M65741
public import P.Jump_M35996
public import P.SumSmulDerivationApply_M64585

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.V.bombieri_lang_height_hypothesis w_arith.V.bombieri_lang_height_hypothesis.valuation_ring_coordinates w_arith.V.weighted_order_bound FieldExtensionData jacobian_norm_or_unit_coordinates.Fra_100
open w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.Local_1 (rational_absolute_value rational_absolute_value_eq_place rational_place_norm_nonneg_1)
open w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.FieldPolynomialExtensions (sum_smul_derivation_apply_3 algebraic_independent_of_derivations_1)

theorem product_formula_condition_holds : product_formula_condition_2 := by
  intro dual ext lift exists_integral_tuple_of_valuation_bounds G G' hL hS hC hE hV X g b J ξ D t hR h_mem_640 hme_109 hξ ht ht' w
  classical
  obtain ⟨hAdd, h_loc_22492, -, -, -, -, -, h_loc_4808, -⟩ := hS
  have hG : Num_100 G := hL.1
  obtain ⟨log_height_le_of_size_bound, -, -, hgen⟩ := hR
  let E₀ : FinitelyIndexedField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := log_height_le_of_size_bound.indep }
  have hcard := log_height_le_of_size_bound.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have h_mem_1352 : IsTranscendenceBasis X.κ ξ :=
    (algebraic_independent_of_derivations_1 X.κ h_mem_640).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have exists_strip_exp_power : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have h_loc_9611 : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.iterate_le_size_add_mul h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → Alg_102 (G^[k] g) X.y x → Alg_102 (G^[k'] g) X.y x :=
    fun h hx => alg_111 (h_loc_9611 h) hx
  have h_loc_7099 : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → Alg_102 (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (alg_111 (hL.le le_rfl hk) hx)
  have house_zero_2 : ∀ {k : ℕ}, 1 ≤ k → Alg_102 (G^[k] g) X.y 0 := fun hk =>
    zero_alg_of_size ((show 1 ≤ G^[1] g from (hG.add_two_le_majorant_1 g).trans' (by omega)).trans (h_loc_9611 hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, Alg_102 (G^[k] g) X.y x → Alg_102 (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [exists_strip_exp_power] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, Alg_102 (G^[k] g) X.y x → Alg_102 (G^[k] g) X.y x' →
      Alg_102 (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [exists_strip_exp_power] at h
  have height_ratio_le : ∀ {k : ℕ} {x x' : X.K}, Alg_102 (G^[k] g) X.y x → Alg_102 (G^[k] g) X.y x' →
      Alg_102 (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have hlo_117 : ∀ j i, Alg_102 (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [log_height_le_of_size_bound.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change Alg_102 _ _ (D j (X.c (X.j k)))
      rw [h_mem_640.1 j _ hc]
      exact house_zero_2 le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (hme_109.2.2 j i)
  have hne_103 : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → Alg_102 (G^[k] g) X.y x →
      Alg_102 (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := h_loc_4808 E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.le_iterate_of_growth k g), hyg.trans (hG.le_iterate_of_growth k g),
      fun i => hmono hk (hlo_117 j i)⟩ hx
    rwa [exists_strip_exp_power] at h
  have h_loc_2086 : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, Alg_102 (G^[1] g) X.y (u k)) →
      Alg_102 (G^[5] g) X.y (der_108 (D ∘ B) u) := by
    intro u B hu
    have h_loc_576 : ∀ a i, Alg_102 (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      height_ratio_le (hne_103 (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (h_loc_22492 E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.le_iterate_of_growth 4 g))) fun a i => h_loc_576 a i
    rwa [exists_strip_exp_power] at h
  obtain ⟨h_le_1191, h_loc_15751⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.le_iterate_of_growth 1 g))
  have h_finite_95 : {f : X.K | f ∈ adjoin_coordinates X.κ t ∧ f ≠ 0 ∧ Alg_102 (G^[1] g) X.y f}.Finite :=
    h_le_1191.subset fun f hf => hf.2.2
  let h_loc_14119 : Finset X.K := h_finite_95.toFinset
  have h_iff_43 : ∀ f, f ∈ h_loc_14119 ↔ f ∈ adjoin_coordinates X.κ t ∧ f ≠ 0 ∧ Alg_102 (G^[1] g) X.y f := fun f =>
    h_finite_95.mem_toFinset
  have h_le_5437 : Fintype.card h_loc_14119 ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ h_finite_95, ← exists_strip_exp_power]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) h_le_1191).trans h_loc_15751
  have exc_101 : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, der_108 (D ∘ B₀) t ≠ 0 := by
    obtain ⟨AnalyticParametrization, h_subset_135, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨h_arg_2830, h_loc_21463⟩ := dual X.K X.κ AnalyticParametrization Subtype.val hBs
    have h_loc_9617 : ∀ k l, h_arg_2830 ⟨t k, h_subset_135 ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := h_loc_21463.2 ⟨t k, h_subset_135 ⟨k, rfl⟩⟩ ⟨t l, h_subset_135 ⟨l, rfl⟩⟩
      by_cases exists_compatible_local_transform : k = l
      · subst exists_compatible_local_transform
        simpa using h
      · have eva_108 : (⟨t k, h_subset_135 ⟨k, rfl⟩⟩ : AnalyticParametrization) ≠ ⟨t l, h_subset_135 ⟨l, rfl⟩⟩ :=
          fun e => exists_compatible_local_transform (ht.injective (congrArg Subtype.val e))
        simpa [exists_compatible_local_transform, eva_108] using h
    have h := alternating_galois_sum_identity X.κ ext h_mem_1352 h_mem_640 (L := X.K) (fun k => h_arg_2830 ⟨t k, h_subset_135 ⟨k, rfl⟩⟩)
      (fun k => h_loc_21463.1 _) t
    have hdiag : (Matrix.of fun a i => h_arg_2830 ⟨t a, h_subset_135 ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, h_loc_9617, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (exc_101 i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have h_mem_265 : ∀ k, t k ∈ h_loc_14119 := fun k => (h_iff_43 _).2 ⟨(le_sup_right : _ ≤ adjoin_coordinates X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), exc_101 k, hmono (Nat.zero_le 1) (ht' k)⟩
  have h_loc_5613 : ∀ u : Fin b → X.K, (∀ k, u k ∈ h_loc_14119) →
      der_108 (D ∘ B₀) u ∈ X.z.A ∧ (der_108 (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := h_loc_2086 u B₀ fun k => ((h_iff_43 _).1 (hu k)).2.2
    ⟨h_loc_7099 (by norm_num) h, h_loc_7099 (by norm_num) (hinv h)⟩
  let transform_germ_unique : (Fin b → h_loc_14119) → ℚ := fun σ => X.z.val (der_108 (D ∘ B₀) fun k => (σ k : X.K))
  have hj : transform_germ_unique ≠ 0 := by
    intro h
    exact specialization_bound_of_alg_size X.z (h_loc_5613 t h_mem_265).1 (h_loc_5613 t h_mem_265).2 hB₀ (congrFun h fun k => ⟨t k, h_mem_265 k⟩)
  obtain ⟨σ, h_le_6533, hσ⟩ := exists_integral_tuple_of_valuation_bounds ℚ h_loc_14119 (rational_absolute_value w) b (fun f => X.z.val (f : X.K)) transform_germ_unique hj
  let h_loc_19901 : Fin b → X.K := fun k => (σ k : X.K)
  have h_mem_2039 : ∀ k, h_loc_19901 k ∈ h_loc_14119 := fun k => (σ k).2
  have h_le_4907 : ∀ k, h_loc_19901 k ≠ 0 := fun k => ((h_iff_43 _).1 (h_mem_2039 k)).2.1
  have h_loc_12675 : ∀ a (f : h_loc_14119), (fun k => (Function.update σ a f k : X.K)) = Function.update h_loc_19901 a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [h_loc_19901]
    · simp [h_loc_19901, Function.update_of_ne hk]
  have h_loc_24061 : ∀ a (f : h_loc_14119) k, Function.update h_loc_19901 a (f : X.K) k ∈ h_loc_14119 := by
    intro a f k
    rw [← h_loc_12675]
    exact (Function.update σ a f k).2
  have h_ne_zero_164 : der_108 (D ∘ B₀) h_loc_19901 ≠ 0 := fun h => h_le_6533 (by
    change X.z.val (der_108 (D ∘ B₀) h_loc_19901) = 0
    rw [h, place_val_zero])
  let r : Fin b → h_loc_14119 → X.K := fun a f => der_108 (D ∘ B₀) (Function.update h_loc_19901 a (f : X.K)) / der_108 (D ∘ B₀) h_loc_19901
  have h_loc_23362 : ∀ a f, Alg_102 (G^[7] g) X.y (r a f) := fun a f =>
    height_ratio_le (h_loc_2086 _ B₀ fun k => ((h_iff_43 _).1 (h_loc_24061 a f k)).2.2) (h_loc_2086 h_loc_19901 B₀ fun k => ((h_iff_43 _).1 (h_mem_2039 k)).2.2)
  have h_loc_20243 : ∀ a f, rational_absolute_value w (X.z.val (r a f)) =
      rational_absolute_value w (transform_germ_unique (Function.update σ a f)) / rational_absolute_value w (transform_germ_unique σ) := by
    intro a f
    rw [val_aeval_div X.z (h_loc_5613 _ (h_loc_24061 a f)).1 (h_loc_5613 h_loc_19901 h_mem_2039).1 (h_loc_5613 h_loc_19901 h_mem_2039).2, map_div₀]
    simp only [transform_germ_unique, h_loc_12675]
    rfl
  have h_lt_839 : 0 < rational_absolute_value w (transform_germ_unique σ) := (rational_absolute_value w).pos h_le_6533
  have h_le_7653 : ∀ a f, rational_absolute_value w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [h_loc_20243, div_le_one h_lt_839]
    exact (hσ a f).1
  have h_lt_771 : ∀ a (f : h_loc_14119), rational_absolute_value w (X.z.val (f : X.K)) = 1 → rational_absolute_value w (X.z.val (h_loc_19901 a)) ≠ 1 →
      rational_absolute_value w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [h_loc_20243, div_lt_one h_lt_839]
    exact (hσ a f).2 h1 h2
  let fin_100 : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (h_loc_19901 i) / h_loc_19901 i
  let compatible_differential_systems : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, fin_100⁻¹ a c • D (B₀ c)
  have h_loc_18421 : ∀ a y, compatible_differential_systems a y / y = der_108 (D ∘ B₀) (Function.update h_loc_19901 a y) / der_108 (D ∘ B₀) h_loc_19901 := by
    intro a y
    have h1 : compatible_differential_systems a y / y = Matrix.mulVec fin_100⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [compatible_differential_systems, sum_smul_derivation_apply_3, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [der_108]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [fin_100]
    · simp [hi, fin_100]
  have h_mem_95 : ∀ a, ∀ x ∈ X.κ, compatible_differential_systems a x = 0 := by
    intro a x hx
    simp only [compatible_differential_systems, sum_smul_derivation_apply_3]
    exact Finset.sum_eq_zero fun c _ => by rw [h_mem_640.1 _ x hx, mul_zero]
  have h_loc_5133 : ∀ a i, compatible_differential_systems a (h_loc_19901 i) = if a = i then h_loc_19901 i else 0 := by
    intro a i
    have h := h_loc_18421 a (h_loc_19901 i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self h_ne_zero_164] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (h_le_4907 a)).1 h
    · have hz : der_108 (D ∘ B₀) (Function.update h_loc_19901 a (h_loc_19901 i)) = 0 := by
        simp only [der_108]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (h_le_4907 i)
  choose auxiliary_matrix_minor h_loc_21879 using fun a => lift X.K (compatible_differential_systems a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have h_loc_16414 : gen c' = (adjoin_coordinates X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [adjoin_coordinates, log_height_le_of_size_bound.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_mem_2208 : ∀ y ∈ adjoin_coordinates X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [h_loc_16414]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have h_exists_143 : ∀ f ∈ gen c', ∃ f' ∈ adjoin_coordinates X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [h_loc_16414] at hf
    exact (IntermediateField.mem_map _).1 hf
  let matrix_regularity : FinitelyIndexedField :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := log_height_le_of_size_bound.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed matrix_regularity.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have h_loc_7975 : ∀ {k : ℕ} {x : X.K}, Alg_102 k matrix_regularity.y (algebraMap X.K M x) ↔ Alg_102 k X.y x :=
    algebraic_size_invariant_under_equivalence (algebraMap X.K M) (algebraMap X.K M).injective
  have map_product_le_add_degree_1 : matrix_regularity.Inv_100 g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => h_loc_7975.2 (by
    cases o with
    | inl k => exact log_height_le_of_size_bound.size.1 k
    | inr k => exact ht' k)⟩
  have h_loc_9143 : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : h_loc_14119), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (der_108 (D ∘ B) h_loc_19901))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (der_108 (D ∘ B) h_loc_19901)) := by
    intro O hQ S hr
    have hbound : ∀ a, derivation_size_condition matrix_regularity O (S a) (auxiliary_matrix_minor a) (gen c') (G g) := by
      intro a f hf pairing_sub_left
      obtain ⟨f', hf', rfl⟩ := h_exists_143 f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have h_mem_395 : f' ∈ h_loc_14119 := (h_iff_43 f').2 ⟨hf', h0, h_loc_7975.1 pairing_sub_left⟩
        have heq : auxiliary_matrix_minor a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', h_mem_395⟩) := by
          rw [h_loc_21879, ← map_div₀, h_loc_18421]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', h_mem_395⟩).1
        · rw [heq]
          exact (hr a ⟨f', h_mem_395⟩).2 hs hu
    choose D'' h_loc_19329 noe_100 using fun a => hE matrix_regularity O g (X.γ ⊕ Fin b) c' hQ map_product_le_add_degree_1 (S a) (auxiliary_matrix_minor a) (hbound a)
    refine extend_derivation_family X.κ ext h_mem_1352 h_mem_640 O h_loc_19901 h_le_4907 S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [h_loc_19329 a _ (h_mem_2208 x ((le_sup_left : X.κ ≤ adjoin_coordinates X.κ t) hx)), h_loc_21879, h_mem_95 a x hx, map_zero]
    · rw [h_loc_19329 a _ (h_mem_2208 _ ((h_iff_43 _).1 (h_mem_2039 i)).1), h_loc_21879, h_loc_5133]
      split_ifs <;> simp
    · exact noe_100 a _ (Set.mem_univ _) (h_loc_7975.2 (hξ j))
  have h_loc_1081 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, Alg_102 (G^[7] g) X.y (a i)) → E₀.Inv_100 (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.le_iterate_of_growth 7 g), hc, hs⟩
  have h_le_5071 : Fintype.card (Fin b × h_loc_14119) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.mat_101 (hbs.trans (hsg.trans (hG.le_iterate_of_growth 2 g))) h_le_5437
  have h_le_1152 : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.pow_le_span_bounded_monomials (i := 0) hsg (hbs.trans hsg)
  have h_loc_9602 : ∀ B : Fin b → Fin X.s, Alg_102 (G^[7] g) X.y (der_108 (D ∘ B) h_loc_19901) := fun B =>
    hmono (by norm_num) (h_loc_2086 h_loc_19901 B fun k => ((h_iff_43 _).1 (h_mem_2039 k)).2.2)
  have h_loc_8611 : point_complexity_bound (G (G^[7] g)) E₀.y X.z := fun f hf => h_loc_7099 (k := 8) (by norm_num) (by rwa [exists_strip_exp_power] at hf)
  obtain ⟨N, h_le_6503, h_le_1119, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × h_loc_14119) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => der_108 (D ∘ B) h_loc_19901) (h_loc_1081 _ (h_le_5071.trans (h_loc_9611 (by norm_num))) fun p => h_loc_23362 p.1 p.2)
    (h_loc_1081 _ (h_le_1152.trans (h_loc_9611 (by norm_num))) h_loc_9602)
    (fun O hQ hO => (h_loc_9143 O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (rational_absolute_value w) h_loc_8611 fun p => h_le_7653 p.1 p.2
  simp only [rational_absolute_value_eq_place] at hB₁
  have h_le_6531 : (1 : ℝ) ≤ G' g := by
    have h := (hG.add_le_iterate_succ_of_le_iterate_2 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have h_le_7716 : 1 ≤ (G' g : ℝ) * rational_place_norm w (X.z.val (der_108 (D ∘ B₁) h_loc_19901)) := by
    have exists_bounded_automorphy_factor_1 : etale_solution_of_coarsening (rational_absolute_value w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ etale_solution_of_coarsening (rational_absolute_value w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.add_two_le_majorant_1 (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold etale_solution_of_coarsening
      split_ifs <;> constructor <;> linarith
    have height_bound_prod : (N : ℝ) * etale_solution_of_coarsening (rational_absolute_value w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.mat_101 (i := 8) (exists_strip_exp_power 7 ▸ h_le_6503) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have h_loc_9582 : (G (G^[7] g) : ℝ) = G^[8] g := by rw [exists_strip_exp_power]
      calc (N : ℝ) * etale_solution_of_coarsening (rational_absolute_value w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left exists_bounded_automorphy_factor_1.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [h_loc_9582]
        _ ≤ G' g := h'
    have h1 := one_le_nat_mul_rational_place_norm h_le_1119 w
    have hj0 := rational_place_norm_nonneg_1 w (X.z.val (der_108 (D ∘ B₁) h_loc_19901))
    calc (1 : ℝ) ≤ N * rational_place_norm w N := h1
      _ ≤ N * (etale_solution_of_coarsening (rational_absolute_value w) (G (G^[7] g) : ℝ) * rational_place_norm w (X.z.val (der_108 (D ∘ B₁) h_loc_19901))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * etale_solution_of_coarsening (rational_absolute_value w) (G (G^[7] g) : ℝ) * rational_place_norm w (X.z.val (der_108 (D ∘ B₁) h_loc_19901)) := by ring
      _ ≤ G' g * rational_place_norm w (X.z.val (der_108 (D ∘ B₁) h_loc_19901)) := mul_le_mul_of_nonneg_right height_bound_prod hj0
  have h_loc_25000 : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ rational_place_norm w (X.z.val (der_108 (D ∘ B₁) h_loc_19901)) := by
    intro q hw hq
    subst hw
    have h_loc_21562 : N < q := lt_of_le_of_lt (by rw [exists_strip_exp_power] at h_le_6503; exact hL.le h_le_6503 (by norm_num)) hq
    rw [show etale_solution_of_coarsening (rational_absolute_value (some q)) (G (G^[7] g) : ℝ) = 1 by simp [etale_solution_of_coarsening, rational_prime_abs_is_nonarchimedean q], one_mul,
      rational_place_norm_eq_one h_le_1119 h_loc_21562] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, rational_place_norm w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, rational_place_norm w (X.z.val (der_108 (D ∘ B) h_loc_19901)) ≤ 1) →
      ∀ a₀, rational_place_norm w (X.z.val (h_loc_19901 a₀)) ≠ 1 → False := by
    intro q hw hq h_loc_24173 h_loc_20536 a₀ ha₀
    have h_mem_2277 : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨h_loc_7099 (k := 0) (by norm_num) (hξ j), h_loc_7099 (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have h_loc_22529 : ∀ f : h_loc_14119, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((h_iff_43 _).1 f.2).2.2
      ⟨h_loc_7099 (by norm_num) h, h_loc_7099 (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × h_loc_14119) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => der_108 (D ∘ B) h_loc_19901)
    let b₂ : (Fin b × h_loc_14119) ⊕ h_loc_14119 → X.K :=
      Sum.elim (fun p => if rational_place_norm w (X.z.val (h_loc_19901 p.1)) ≠ 1 ∧ rational_place_norm w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if rational_place_norm w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < rational_place_norm w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have h_loc_24499 : Fintype.card ((Fin b × h_loc_14119) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have h_le_7763 : X.s ≤ G^[3] g := hsg.trans (hG.le_iterate_of_growth 3 g)
      exact (hG.lev_100 (h_le_5071.trans (h_loc_9611 (by norm_num))) (hG.lev_100 (hG.lev_100 h_le_7763 h_le_7763)
        (h_le_1152.trans (h_loc_9611 (by norm_num))))).trans (h_loc_9611 (by norm_num))
    have h_loc_13642 : Fintype.card ((Fin b × h_loc_14119) ⊕ h_loc_14119) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.lev_100 h_le_5071 (h_le_5437.trans (h_loc_9611 (by norm_num)))).trans (h_loc_9611 (by norm_num))
    have hsA : ∀ i, Alg_102 (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_loc_23362 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact h_loc_9602 B
    have hsB : ∀ i, Alg_102 (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change Alg_102 _ _ (ite _ _ _)
        split_ifs
        · exact h_loc_23362 a f
        · exact house_zero_2 (by norm_num)
      · have h := ((h_iff_43 _).1 f.2).2.2
        change Alg_102 _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact house_zero_2 (by norm_num)
    have h_le_8489 : ∀ i, rational_absolute_value w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_le_7653 a f
      · exact (h_loc_24173 j).le
      · change rational_place_norm w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [map_inv_of_mem X.z (h_mem_2277 j).1 (h_mem_2277 j).2, ← rational_absolute_value_eq_place, map_inv₀, rational_absolute_value_eq_place, h_loc_24173 j, inv_one]
      · exact h_loc_20536 B
    have com_102 : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : h_loc_14119, O.valuation (algebraMap X.K M f) = 1 → rational_place_norm w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra eva_108
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne eva_108 with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have h_mem_1303 : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (h_mem_1352.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (h_mem_1352.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (h_loc_9143 O hQ (fun a => rational_place_norm w (X.z.val (h_loc_19901 a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ h_mem_1303
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, h_loc_24790, h_arg_11903, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (h_loc_1081 _ h_loc_24499 hsA) (h_loc_1081 _ h_loc_13642 hsB) com_102
      ℚ X.z (rational_absolute_value w) h_loc_8611 h_le_8489
    subst hw
    have h_loc_21562 : N₂ < q := lt_of_le_of_lt (by rw [exists_strip_exp_power] at h_loc_24790; exact hL.le h_loc_24790 (by norm_num)) hq
    rw [show etale_solution_of_coarsening (rational_absolute_value (some q)) (G (G^[7] g) : ℝ) = 1 by simp [etale_solution_of_coarsening, rational_prime_abs_is_nonarchimedean q], one_mul,
      rational_absolute_value_eq_place, rational_place_norm_eq_one h_arg_11903 h_loc_21562, rational_absolute_value_eq_place] at hk
    have h_loc_18716 : rational_place_norm (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change rational_place_norm _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact h_lt_771 a f hc.2 hc.1
        · rw [place_val_zero]
          simp [rational_place_norm]
      · change rational_place_norm _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [map_inv_of_mem X.z (h_loc_22529 f).1 (h_loc_22529 f).2, ← rational_absolute_value_eq_place, map_inv₀, rational_absolute_value_eq_place]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [place_val_zero]
          simp [rational_place_norm]
    exact not_le.2 h_loc_18716 hk
  have h_loc_21611 : ∀ k, h_loc_19901 k ∈ adjoin_coordinates X.κ t ∧ Alg_102 (G' g) X.y (h_loc_19901 k) := fun k =>
    ⟨((h_iff_43 _).1 (h_mem_2039 k)).1, alg_111 (hL.le le_rfl (by norm_num)) ((h_iff_43 _).1 (h_mem_2039 k)).2.2⟩
  by_cases h_mem_2233 : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, rational_place_norm w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < rational_place_norm w (X.z.val (der_108 (D ∘ B) h_loc_19901))
  · obtain ⟨q, hw, hq, h_loc_24173, B, hB⟩ := h_mem_2233
    exact ⟨h_loc_19901, B, h_loc_21611, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨h_loc_19901, B₁, h_loc_21611, h_le_7716, fun q hw hq => ⟨h_loc_25000 q hw hq, fun h_loc_24173 => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq h_loc_24173 (fun B => not_lt.1 fun h => h_mem_2233 ⟨q, hw, hq, h_loc_24173, B, h⟩) a₀ ha₀

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
