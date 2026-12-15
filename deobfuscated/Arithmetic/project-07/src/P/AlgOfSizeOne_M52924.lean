module
public import P.FiniteSetLogBound_M32997
public import P.Jump_M35996
public import P.PlaceValZero_M27932
public import P.EffectiveFormBoundMono_M04155
public import P.AlgOfSizeMono_M85850
public import P.AlgOfSizeMono_M83234
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101.specialized_height_estimate
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V.EffectiveForm_1
open Fintype (card)

theorem aev_103 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem alg_108 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : Alg_102 g y x) : Alg_102 g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aev_103, he, map_zero]

theorem alg_101 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : Alg_102 g (fun i => f (y i)) (f x)) : Alg_102 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aev_103] at he
  rw [he, map_zero]

theorem alg_109 {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : Alg_102 g y' x) :
    Alg_102 g y x := by
  obtain ⟨H, hH, hb, exi_115⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2.bounded_rename_of_le (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact exi_115

theorem alg_106 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : Alg_102 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, bombieri_lang_height_conjecture_1.bounded_add_2 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    (bombieri_lang_height_conjecture_1.bounded_neg (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, bombieri_lang_height_conjecture_1.bounded_add_2 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    (bombieri_lang_height_conjecture_1.bounded_int_const (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem coo_100 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : der_108 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold der_108
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem lin_105 {G : ℕ → ℕ} (hG : Num_100 G) (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, Alg_102 g E.y (A m j)) (hb : ∀ m, Alg_102 g E.y (b m))
    (hme_100 : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, Alg_102 (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := hme_100
  obtain ⟨r, f, e, dif_105, hlo_136⟩ := Pol_100.linear_system_solution_quot_size_bound.exi_129 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' h_le_515
    by_contra eva_108
    exact dif_105 (Matrix.det_zero_of_column_eq eva_108 fun i => by simp [M, h_le_515])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have height_bihomogeneous_le : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ dif_105]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have h_mem_2024 : ∀ k₁ k₂, Alg_102 g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, Alg_102 g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact h_mem_2024 k₁ k₂
      have com_102 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [com_102]
      have hd := (hR E g (Fin r)).2 M hcard h_mem_2024
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (h_mem_1466 E (G g) _ _ hd hd).2.2.2.1
      have hn' := Pol_100.linear_system_solution_quot_size_bound.alg_111 (Pol_100.linear_system_solution_quot_size_bound.lem_100 hG (G g)) hn
      exact (h_mem_1466 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact Pol_100.linear_system_solution_quot_size_bound.zero_alg_of_size _ (by have := hG.add_two_le_majorant_1 (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hlo_136 m)
    have coefficient_linear_map_3 : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [coefficient_linear_map_3, ← hc', coefficient_linear_map_3]
    simp only [height_bihomogeneous_le, hc']

theorem alg_102 {G : ℕ → ℕ} (hG : Num_100 G) (hD : Pol_100.pol_104 G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, Alg_102 g y (y' j)) {f : K} (hf : Alg_102 (G g) y' f) : Alg_102 (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have h_mem_1163 : ∀ v ∈ t, Alg_102 g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact Pol_100.Sub_100.alg_111 (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (alg_106 y i)
  obtain ⟨u, finite_family_of_valuation_bound, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v wed_100
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have h_mem_1598 : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨h_mem_1598, Set.insert_subset wed_100 hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := Pol_100.Sub_100.car_101 hy hind fun v =>
    Pol_100.Sub_100.is_algebraic_adjoin_of_alg_of_size hy (h_mem_1163 v (hut v.2))
  let Con_100 : FinitelyIndexedField := { K := K, τ := τ, y := y, indep := hy }
  let der_111 : FinitelyIndexedField := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have h_loc_99 : ∀ i, Alg_102 (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD Con_100 g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact h_mem_1163 _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact h_mem_1163 _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : Alg_102 (G g) ((↑) : u → K) f :=
    alg_109 (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, finite_family_of_valuation_bound ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have h_le_7478 : g ≤ G g := by have := hG.add_two_le_majorant_1 g; omega
  refine hD der_111 (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact h_loc_99 i
  · have hle := Pol_100.Sub_100.car_101 hind hi fun o => by
      cases o with
      | none => exact Pol_100.Sub_100.is_algebraic_adjoin_of_alg_of_size hind hfu
      | some i => exact Pol_100.Sub_100.is_algebraic_adjoin_of_alg_of_size hind (h_loc_99 i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end w_arith.V.EffectiveHeightBounds.Moc_101.specialized_height_estimate

namespace w_arith.V.EffectiveHeightBounds.Moc_101
open AbcStatement_1 NumberField Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound.Moc_101 specialized_height_estimate
open w_arith.V.weighted_order_bound.Moc_101.num_104 (transcendence_basis_place_bound algebraic_independence_base_change_1 exists_common_number_field intermediate_field_span_transfer
  restrict_field_valued_point_1 restrict_field_point_apply)
open Fintype (card)

theorem num_102 : num_104 := by
  intro dual ext compare G G' hL h_loc_23921 hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n aev_100 B _ u hX over_object hgen hcard
    hxs hus hjs
  classical
  obtain ⟨h_mem_1466, hR, hlo_138, -, har_101, -, -, h_loc_4808, -, -, -, -⟩ := h_loc_23921
  have hG : Num_100 G := hL.1
  have h_le_3549 : ∀ b, b ≤ G b := fun b => by have := hG.add_two_le_majorant_1 b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_loc_16413 : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i wed_100 hi => hL.le wed_100 hi
  have hXs : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hX
  have h_loc_6257 := hXs.card_le
  set pol_105 : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with h_mem_1528
  have hlo_130 : AlgebraicIndependent ℚ pol_105 :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let uni_109 : FinitelyIndexedField := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := pol_105, indep := hlo_130 }
  have hcs : ∀ k, Alg_102 g pol_105 (algebraMap X.K K₁ (X.c k)) := fun k =>
    alg_108 (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let weierstrass_coordinate_data : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let h_loc_11377 : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have h_loc_22848 : IntermediateField.adjoin ℚ (Set.range (Sum.elim weierstrass_coordinate_data h_loc_11377)) = ⊤ := by
    have is_unit_of_matrix_base_change : (IntermediateField.adjoin ℚ (Set.range (Sum.elim weierstrass_coordinate_data h_loc_11377))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have wed_100 : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim weierstrass_coordinate_data h_loc_11377))).map M.val := by
      rw [is_unit_of_matrix_base_change]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp wed_100
    rwa [show w = v from Subtype.ext hwv] at hw
  let hlo_129 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range weierstrass_coordinate_data)
  have h_loc_12624 : IntermediateField.adjoin hlo_129 (Set.range h_loc_11377) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, h_loc_22848]
  have : Algebra.IsAlgebraic (Algebra.adjoin hlo_129 (Set.range h_loc_11377)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h_loc_12624, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨residue_parameter_endomorphism, htS, h_le_3715⟩ := exists_isTranscendenceBasis_subset (R := hlo_129) (Set.range h_loc_11377)
  have : Finite residue_parameter_endomorphism := ((Set.finite_range h_loc_11377).subset htS).to_subtype
  let n' := Nat.card residue_parameter_endomorphism
  let logarithmic_error_bound_1 : Fin n' ≃ residue_parameter_endomorphism := (Finite.equivFin residue_parameter_endomorphism).symm
  have hpre : ∀ k, ∃ l, h_loc_11377 l = (logarithmic_error_bound_1 k : M) := fun k => htS (logarithmic_error_bound_1 k).2
  choose t exists_spanning_coordinates using hpre
  let YT : Fin n' → M := fun k => h_loc_11377 (t k)
  have h_loc_12477 : IsTranscendenceBasis hlo_129 YT := by
    have h := h_le_3715.comp_equiv logarithmic_error_bound_1
    convert h using 1
    funext k
    exact exists_spanning_coordinates k
  have h_le_155 : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => h_loc_12477.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim weierstrass_coordinate_data h_loc_11377))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h_loc_22848, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨rin_100, htY, h_loc_2453⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim weierstrass_coordinate_data h_loc_11377))
  have h_finite_135 : rin_100.Finite := (Set.finite_range _).subset htY
  let _ : Fintype rin_100 := h_finite_135.fintype
  have h_le_2709 : card rin_100 ≤ card X.γ + card μ := by
    have h_loc_17372 : ∀ v : rin_100, ∃ q, Sum.elim weierstrass_coordinate_data h_loc_11377 q = v := fun v => htY v.2
    choose σ hσ using h_loc_17372
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have h_mem_597 : ∀ v ∈ Set.range (Sum.elim weierstrass_coordinate_data h_loc_11377), Alg_102 g pol_105 (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let h_loc_3066 : rin_100 → K₁ := fun v => ((v : M) : K₁)
  have hlo_112 : AlgebraicIndependent ℚ h_loc_3066 := h_loc_2453.1.map' (f := M.val) Subtype.val_injective
  have hA1 := h_le_3549 g
  have hA2 := h_le_3549 (G g)
  have hB1 := h4 g
  have submodule_independence := h4 (G g)
  have hlo_153 : ∀ v : M, Alg_102 (G g) pol_105 (v : K₁) → Alg_102 (G (G g)) ((↑) : rin_100 → M) v := by
    intro v wed_100
    refine alg_101 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine hlo_138 uni_109 (G g) (Option rin_100) (fun o => o.elim (v : K₁) h_loc_3066)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact wed_100
      · exact Pol_100.Sub_100.alg_111 hA1 (h_mem_597 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option rin_100 => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := h_loc_2453.isAlgebraic
      exact (h_loc_2453.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨Ana_100, h_loc_12185, h_le_7812⟩ := dual M hlo_129 n' YT h_loc_12477
  let Y : FieldWithFinitelyGeneratedSubfield :=
    { K := M, κ := hlo_129, local_field_condition_5 := IntermediateField.fg_adjoin_of_finite (Set.finite_range weierstrass_coordinate_data)
      fg := ⟨Finset.univ.image h_loc_11377, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact h_loc_12624⟩
      s := n', T := YT, basis := h_loc_12477, D := Ana_100, vertical := h_loc_12185, dual := h_le_7812 }
  have h_loc_10313 : Sized_1 (G (G g)) Y ((↑) : rin_100 → M) weierstrass_coordinate_data h_loc_11377 :=
    { indep := h_loc_2453.1
      base := rfl
      top := h_loc_22848
      card_le := by show card rin_100 + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => hlo_153 _ (Pol_100.Sub_100.alg_111 hA1 (hcs k)),
        fun l => hlo_153 _ (Pol_100.Sub_100.alg_111 hA1 (hxs l)),
        fun k => hlo_153 _ (Pol_100.Sub_100.alg_111 hA1 (hxs (t k)))⟩ }
  have h_loc_24636 : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := exists_common_number_field (algebraMap M K₁) ι fun p => ⟨⟨ι p, h_loc_24636 p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have hlo_161 : ∀ a i, Alg_102 (G (G g)) ((↑) : rin_100 → M) (ι' (u a i)) := fun a i =>
    hlo_153 _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                  exact Pol_100.Sub_100.alg_111 hA1 (hus a i))
  have hlo_147 : ∀ a, der_108 aev_100 (u a) ≠ 0 ∧ Alg_102 (G (G g)) ((↑) : rin_100 → M) (ι' (der_108 aev_100 (u a))) := fun a =>
    ⟨(hjs a).1, hlo_153 _ (by rw [show ((ι' (der_108 aev_100 (u a)) : M) : K₁) = ι (der_108 aev_100 (u a)) from hι' _]
                              exact Pol_100.Sub_100.alg_111 hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, h_arg_2137, h_arg_8661, hC⟩ := hcon (G (G g)) Y rin_100 X.γ μ ((↑) : rin_100 → M) weierstrass_coordinate_data h_loc_11377 h_loc_10313 K₀ hfg ι' n aev_100
    (x ∘ t) hT B u (by omega) hlo_161 hlo_147
  have complex_derivative_eq := h_le_3549 (G (G g))
  have matrix_differential_eq := h_le_3549 (G (G (G g)))
  have matrix_submodule_law := h_le_3549 (G (G (G (G g))))
  have h_mem_1641 : ∀ f ∈ 𝒢, Alg_102 (G (G (G (G g)))) pol_105 (f : K₁) := by
    intro f hf
    have h1 : Alg_102 (G (G (G g))) h_loc_3066 (f : K₁) := alg_108 (algebraMap M K₁) (h𝒢.2 f hf)
    exact alg_102 hG hlo_138 hlo_130 hlo_112 (g := G (G g)) (by omega)
      (fun v => Pol_100.Sub_100.alg_111 (by omega) (h_mem_597 _ (htY v.2))) h1
  have h_loc_14236 : hlo_129.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [over_object.1, hXs.base]
    simp only [hlo_129, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_exists_105 : ∀ c ∈ hlo_129, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ hlo_129.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [h_loc_14236] at h
    exact (IntermediateField.mem_map _).mp h
  have hme_105 : ∀ a, ∀ c ∈ hlo_129, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := h_exists_105 c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (Ana_100 l v) :=
    fun a v => transcendence_basis_place_bound ext (algebraMap M K₁) hlo_129 YT h_loc_12477 Ana_100 h_loc_12185 h_le_7812 (𝒯.D a) (hme_105 a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := intermediate_field_span_transfer (algebraMap M K₁) hlo_129 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := h_exists_105 c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← h_loc_14236] at hc
        exact (IntermediateField.mem_map _).mp hc) h_loc_12477.1
    have h_loc_24996 : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [h_loc_24996] at hind
    exact algebraic_independence_base_change_1 ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // der_108 Ana_100 (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let fin_100 : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (Ana_100 l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have dif_105 : ∀ p : B', (fin_100 p).det = algebraMap M K₁ (der_108 Ana_100 (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [der_108, RingHom.map_det]
    rfl
  have h_loc_22921 : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * fin_100 p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [fin_100, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have hlo_117 : ∀ a, uni_109.Inv_100 (G g) (fun i => 𝒯.D a (uni_109.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [over_object.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (uni_109.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact Pol_100.linear_system_solution_quot_size_bound.zero_alg_of_size _ (by omega)
    · have h1 : 𝒯.D a (uni_109.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [over_object.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact Pol_100.Sub_100.alg_111 (by omega) (alg_103 _)
      · exact Pol_100.linear_system_solution_quot_size_bound.zero_alg_of_size _ (by omega)
  have hderiv : ∀ a v, Alg_102 (G g) pol_105 v → Alg_102 (G (G g)) pol_105 (𝒯.D a v) := fun a v wed_100 =>
    h_loc_4808 uni_109 (G g) (𝒯.D a) v (hlo_117 a) wed_100
  have h_loc_14908 : ∀ (p : B') k l, Alg_102 (G (G (G (G (G (G g)))))) pol_105 (fin_100 p l k) := by
    intro p k
    have hu0 : Alg_102 g pol_105 (u'' p k) := hus _ _
    have hb : ∀ a, Alg_102 (G (G (G g))) pol_105 (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (Pol_100.Sub_100.alg_111 hA1 hu0)
      have h2 := (h_mem_1466 uni_109 g _ _ hu0 hu0).2.2.2.1
      exact (h_mem_1466 uni_109 (G (G g)) _ _ h1 (Pol_100.Sub_100.alg_111 hA2 h2)).2.1
    have hN : ∀ a l, Alg_102 (G (G (G g))) pol_105 (𝒯.D a (ι (x (t l)))) := fun a l =>
      Pol_100.Sub_100.alg_111 complex_derivative_eq (hderiv a _ (Pol_100.Sub_100.alg_111 hA1 (hxs _)))
    obtain ⟨c, h_arg_13278, h_arg_9784⟩ := lin_105 hG h_mem_1466 hR uni_109 (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => fin_100 p l k, fun a => (h_loc_22921 p k a).symm⟩
    have heq : ∀ l, fin_100 p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => fin_100 p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, fin_100 p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * fin_100 p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (h_loc_22921 p k a).symm.trans (h_arg_9784 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact h_arg_13278 l
  refine ⟨n', B', inferInstance, t, u'', fin_100, h_le_155, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => h_loc_22921 p k a⟩⟩, ?_⟩
  · rw [dif_105]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (coo_100 (hjs p.1.1).1 _)
  · exact Pol_100.Sub_100.alg_111 (h_loc_16413 6 le_rfl (by norm_num)) (h_loc_14908 p k l)
  intro F _ _ z hz a b
  have h_analytic_18 : ∀ v, Alg_102 (G' g) pol_105 v → v ∈ z.A := fun v wed_100 => hz v wed_100
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → Alg_102 k pol_105 v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v height_cons_one_le_sum wed_100 hk
    have hinv := (h_mem_1466 uni_109 k v v wed_100 wed_100).2.2.2.1
    have hmem := h_analytic_18 v (Pol_100.Sub_100.alg_111 ((h_le_3549 k).trans hk) wed_100)
    exact ⟨hmem, (GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2.map_inv_of_mem z hmem (h_analytic_18 _ (Pol_100.Sub_100.alg_111 hk hinv)) height_cons_one_le_sum).1⟩
  have h_le_7143 : G g ≤ G' g := h_loc_16413 1 le_rfl (by norm_num)
  let blo_106 := restrict_field_valued_point_1 (algebraMap M K₁) z
  have h_loc_3798 : ∀ v, blo_106.val v = z.val (algebraMap M K₁ v) := restrict_field_point_apply _ z
  have hme_101 : ∀ f ∈ 𝒢, f ∈ blo_106.A := fun f hf =>
    h_analytic_18 _ (Pol_100.Sub_100.alg_111 (h_loc_16413 4 le_rfl (by norm_num)) (h_mem_1641 f hf))
  obtain ⟨hψ, h_loc_3471⟩ := hC F blo_106 hme_101
  have hj : ∀ β, z.val (ι (der_108 aev_100 (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 h_le_7143).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (coo_100 (hjs β).1 i)) (hus β i) h_le_7143).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (der_108 aev_100 (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (fin_100 β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (blo_106.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (blo_106.val c) ≤ m := fun c hc => by
        rw [h_loc_3798]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, intertwine_transformed_operator⟩ := h_loc_3471 w m hm hS β
      have eva_108 : der_108 Ana_100 (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact num_104.place_val_zero blo_106)
      have h_loc_2086 : blo_106.val (ι' (der_108 aev_100 (u β))) = z.val (ι (der_108 aev_100 (u β))) := by rw [h_loc_3798, hι']
      have hdet' : blo_106.val (der_108 Ana_100 (ι' ∘ u β ∘ e)) = z.val (fin_100 ⟨(β, e), eva_108⟩).det := by
        rw [h_loc_3798, dif_105]
      refine ⟨⟨(β, e), eva_108⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [h_loc_2086, hdet'] at he1
        exact he1
      · have h2 := intertwine_transformed_operator hw
        rw [h_loc_2086, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with aev_102
  have hne_108 : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hme_104 : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    h_analytic_18 _ (Pol_100.Sub_100.alg_111 (hA1.trans h_le_7143) (hcs k))
  have h_loc_19600 : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have h_loc_14696 := h_mem_1641 c (h_arg_8661 hc)
    have hlo_155 : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ hlo_129.map M.val := (IntermediateField.mem_map _).mpr ⟨c, h_arg_2137 c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, tan_101, hpq⟩ := har_101 uni_109 (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => Pol_100.Sub_100.alg_111 (by omega) (hcs k)⟩ h_loc_14696 hlo_155
    have hlo_159 : Alg_102 (G (G (G (G (G (G g)))))) pol_105 (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR uni_109 (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => Pol_100.Sub_100.alg_111 (by omega) (hcs k))
        ⟨q, 1, hq, GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2.bounded_of_variable_or_constant _, by simp, by simp⟩
    obtain ⟨hlo_100, hqv⟩ := hnz _ _ tan_101 hlo_159 (h_loc_16413 7 le_rfl (by norm_num))
    have h_loc_24499 : (c : K₁) ∈ z.A := h_analytic_18 _ (Pol_100.Sub_100.alg_111 (h_loc_16413 4 le_rfl (by norm_num)) h_loc_14696)
    obtain ⟨-, h_mem_2429⟩ := GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2.place_aeval z _ hme_104 q
    obtain ⟨-, h_loc_15763⟩ := GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2.place_aeval z _ hme_104 p
    have hlo_142 : Quo_100 (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← h_mem_2429]; exact hqv, ?_⟩
      rw [← h_mem_2429, ← h_loc_15763, ← GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2.residue_congr_mul z hlo_100 h_loc_24499, hpq]
    exact hquot _ F X.γ _ _ hlo_142
  have h_loc_14249 : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card h_arg_8661).trans h𝒢.1
  have h_ne_zero_173 : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ h_loc_19600
  have log_height_nat_cast_le_finrank_mul : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have abv_100 : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.mat_101 h3 abv_100
    exact h_loc_16413 8 (hG.lev_100 (hG.up h3 (by norm_num)) hm) (by norm_num)
  have hlo_102 : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right h_loc_14249 h_ne_zero_173))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast log_height_nat_cast_le_finrank_mul) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlo_102 (Nat.cast_nonneg _))

end w_arith.V.EffectiveHeightBounds.Moc_101
