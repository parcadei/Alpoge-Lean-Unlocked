module
public import P.FiniteSetLogBound_M32997
public import P.Jump_M35996
public import P.PolynomialSizeSumLe_M91104
public import P.HeightMulLe_M99787

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101
open AbcStatement_1 NumberField Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound.Moc_101 w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : FieldValuedPoint K L)

private theorem val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem residue_congr_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z (z.A.mul_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_mul]
  rfl

private theorem has_value_at_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z (z.A.add_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_add]
  rfl

private theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, val_eq_hom_of_mem z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have period_pairing_add_left_1 : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, has_value_at_add z period_pairing_add_left_1 hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem det_mem_and_map_1 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have dif_105 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := dif_105 ▸ SetLike.coe_mem _
  rw [val_eq_hom_of_mem z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext dif_105, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, val_eq_hom_of_mem z (h i j)]

private theorem specialization_bound_of_alg_size {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := residue_congr_mul z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, val_eq_hom_of_mem z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section CommonModulusApproximation_1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : Alg_102 e y x) : Alg_102 e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem alg_108 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : Alg_102 e y x) : Alg_102 e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h_loc_24996 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_loc_24996, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem alg_of_size_one_of_zero_or_one {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    Alg_102 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (Pol_100.multivariate_relation_1 y 0 0).2.2 0 (by simp)
  · simpa using (Pol_100.multivariate_relation_1 y 0 0).2.2 1 (by simp)

private theorem invariant_siegel_family_of_binary (E : FinitelyIndexedField) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.Inv_100 e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => alg_111 he (alg_of_size_one_of_zero_or_one E.y (hD i))⟩

end CommonModulusApproximation_1

section Linear

private theorem galois_coordinate_change {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : linear_constraint_condition ℓ m Q) (E : τ → σ → F) {galois_coordinate_eq : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, galois_coordinate_eq a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : linear_constraint_condition galois_coordinate_eq m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem weighted_moment_linear_transform {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : weighted_moment_condition N x ℓ f m) (E : τ → σ → F) {galois_coordinate_eq : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, galois_coordinate_eq a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    weighted_moment_condition N x galois_coordinate_eq f m' :=
  ⟨fun v => galois_coordinate_change (h.1 v) E hℓ hm, fun w => galois_coordinate_change (h.2 w) E hℓ hm⟩

private theorem prime_weight_bound_reindex {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : rational_prime_weight_bound E Λ f m) (I : τ → σ) : rational_prime_weight_bound E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_loc_4894, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_loc_4894 (I a), fun φ a => hm φ (I a)⟩

private theorem exists_nonzero_maximal_minor {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have house_zero_2 : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g house_zero_2)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, hlo_136, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, hlo_136, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem eq_zero_of_minor_det_ne_zero {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem eq_zero_of_independent_columns {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section RankLevelSizeBounds

private theorem height_rat_cast_le {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [Corollaries_1.height_int_cast_1, Corollaries_1.height_int_cast_1] at h1
  have hq' : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight₁_eq_log_max q
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = max (q.num.natAbs : ℝ) (q.den : ℝ) := Nat.cast_max _ _
  have hA : Real.log (max |(q.num : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, habs]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max le_rfl hden)
  have hB : Real.log (max |((q.den : ℤ) : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hden]
    exact Real.log_le_log (by linarith) (le_max_right _ _)
  linarith

private def primes_up_to (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem prime_mem_primes_up_to_of_dvd {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ primes_up_to N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem primes_up_to_card_bound (N : ℕ) : paired_integrals_eq_diagonal (primes_up_to N) ≤ ((N + 1) * N : ℕ) := by
  unfold paired_integrals_eq_diagonal
  have hq : ∀ q ∈ primes_up_to N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (primes_up_to N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ primes_up_to N, Real.log (q : ℕ) ≤ ∑ _q ∈ primes_up_to N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (primes_up_to N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end RankLevelSizeBounds

section AffineRatioCover

private def section_field_1 (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) : FinitelyIndexedField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.Sized_1.indep hX }

private def extend_indexed_field (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    FinitelyIndexedField :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.Sized_1.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem derivation_variable_mem_supported (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.Sized_1.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem coordinate_derivative_zero_or_one (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (derivation_variable_mem_supported X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem mapped_coordinate_derivative_zero_or_one (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : Tow_100 X.K K₁ X.s) (hO : DifferentialPointConfiguration X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ derivation_variable_mem_supported X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end AffineRatioCover

section Bounds

private theorem finite_scale_estimate {G : ℕ → ℕ} (hG : Num_100 G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have analytic_at_of_local_condition : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.weight_lt_of_boundary_bound g
  have exists_complementary_rational_matrices : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have continuous_matrix_eq : G g ≤ G^[1] g := le_rfl
  have map_one_intertwine_iff : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.mat_101 (by omega : 4 ≤ G^[2] g) (hG.up analytic_at_of_local_condition (by norm_num))
    exact hG.mat_101 h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.lev_100 hN1 map_one_intertwine_iff
    have a2 : (N + 1) * N ≤ G^[3] g := hG.mat_101 a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.mat_101 (hG.up analytic_at_of_local_condition (by norm_num)) a2
    have evr_100 : n + N ≤ G^[2] g := hG.lev_100 (hG.up analytic_at_of_local_condition (by norm_num)) hN1
    have blm_100 : n + N + c ≤ G^[3] g := hG.lev_100 evr_100 (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.lev_100 a3 (hG.apply_le_iterate_succ blm_100)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.lev_100 s1 (hG.up continuous_matrix_eq (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.mat_101 (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.mat_101 (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.mat_101 exists_complementary_rational_matrices (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.mat_101 continuous_matrix_eq (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.mat_101 e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem height_parameter_estimate_1 {g n N γ L Gg uniform_transform_bound_3 W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + uniform_transform_bound_3 + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (h_loc_14002 : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + uniform_transform_bound_3 + Gg * (1 + S) ≤ J / (g + 1) := by
  have blo_104 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_loc_14002
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have shifted_commutator_sandwich_eq_zero : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg blo_104 hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + uniform_transform_bound_3 + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have mul_106 : (n * m + uniform_transform_bound_3 + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' blo_104]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem log_exp_polynomial_bound : finite_log_bound_of_estimate := by
  classical
  intro h_loc_17611 G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n aev_100 B _ u h_loc_9909 hO hD hgen hcard hx hu hlj
    F _ _ z hz h_loc_16777 a b
  have hG : Num_100 G := hL.1
  obtain ⟨hX, -, g', hg', h_loc_11949, -⟩ := id h_loc_9909
  have h_subset_83 := Field.Sized_1.card_le hX
  have deep : ∀ k ≤ 96, X.Wro_100 G (G^[k] g) J := fun k hk =>
    h_loc_17611 G G' X g _ k J hG (hG.le_iterate_of_growth k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) h_loc_9909
  have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have h_le_5658 : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.iterate_le_size_add_mul (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := extend_indexed_field X hX K₁
  obtain ⟨h_mem_1466, h_loc_22492, -, -, -, -, -, h_loc_4808, -⟩ := hS
  have h_loc_2565 : ∀ {k : ℕ} (y : K₁), k ≤ 4 → Alg_102 (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (alg_111 (hL.le le_rfl (by omega)) hy)
  have h_loc_161 : point_complexity_bound (G g) Y z := fun y hy => hz y (alg_111 (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have h_loc_23896 : ∀ c, E₁.Inv_100 (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    invariant_siegel_family_of_binary E₁ (𝒯.D c) (by have := hG.weight_lt_of_boundary_bound g; omega) (by simp only [E₁, extend_indexed_field]; omega) (mapped_coordinate_derivative_zero_or_one X hX 𝒯 hO c)
  have h_loc_16089 : ∀ c y, Alg_102 (G g) Y y → Alg_102 (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    h_loc_4808 E₁ (G g) (𝒯.D c) y (h_loc_23896 c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n aev_100 B u hX hO hgen hcard hx hu hlj
  have h_le_1832 : n' ≤ g := by omega
  obtain ⟨Φ, N, lie_103, h_loc_18399, h_loc_15553, h_loc_3015, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, h_loc_23654⟩ := hF X (primes_up_to N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨h_loc_15553.1.trans (h_le_5658 (by norm_num)), fun f hf => alg_111 (h_le_5658 (by norm_num)) (h_loc_15553.2 f hf)⟩ h_loc_3015
  let E₀ := section_field_1 X hX
  have mul_pow_add_sq_le : X.ArithmeticScaleConditions (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have add_le_mul_add_div : X.ArithmeticScaleConditions (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact mul_pow_add_sq_le.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact mul_pow_add_sq_le.2.2.2⟩
  have h_loc_2251 : ∀ c, E₀.Inv_100 (G g) fun i => X.D c (E₀.y i) := fun c =>
    invariant_siegel_family_of_binary E₀ (X.D c) (by have := hG.weight_lt_of_boundary_bound g; omega) (by simp only [E₀, section_field_1]; omega) (coordinate_derivative_zero_or_one X hX c)
  have h_mem_1795 : ∀ f ∈ Φ, ∀ c, Alg_102 (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : Alg_102 (G g) E₀.y f := h_loc_15553.2 f hf
    have h2 := h_loc_4808 E₀ (G g) (X.D c) f (h_loc_2251 c) h1
    have h3 := (h_mem_1466 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_mem_1466 E₀ (G (G g)) _ _ h2 h3).2.1
  have mul_vec_mem_target : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    mul_pow_add_sq_le.2.2.2 f (alg_111 (h_le_5658 (by norm_num)) (h_loc_15553.2 f hf))
  have h_mem_814 : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    mul_pow_add_sq_le.2.2.2 _ (alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) (h_mem_1795 f hf c))
  have eq_zero_of_rat_mul_integral : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 add_le_mul_add_div φ (alg_111 (h_le_5658 (by norm_num)) (h_loc_15553.2 φ φ.2))).1 (h_loc_3015 φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => h_loc_16777 f (mul_vec_mem_target f hf)
  have h_le_1494 : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact h_loc_16777 _ (h_mem_814 f hf c)
  have h_loc_6528 : ∀ β k, Alg_102 (G g) Y (u' β k) := fun β k => alg_111 h_le_7478 ((hA β).2 k).2.1
  have h_loc_16227 : ∀ β k, Alg_102 (G g) Y (u' β k)⁻¹ := fun β k =>
    (h_mem_1466 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have h_loc_4851 : ∀ β l k, Alg_102 (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have h_le_1245 : ∀ β, Alg_102 (G^[2] g) Y (A β).det := fun β =>
    (h_loc_22492 E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => h_loc_4851 β l k
  have h_loc_16928 : ∀ β, Alg_102 (G^[3] g) Y (A β).det⁻¹ := fun β => (h_mem_1466 E₁ _ _ _ (h_le_1245 β) (h_le_1245 β)).2.2.2.1
  let IsHypersurfacePresentation : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have h_loc_9617 : ∀ c l, Alg_102 (G^[2] g) Y (IsHypersurfacePresentation c l) := fun c l => h_loc_16089 c _ (alg_111 h_le_7478 (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := exists_nonzero_maximal_minor IsHypersurfacePresentation (eq_zero_of_independent_columns hli)
  have hδ : Alg_102 (G^[3] g) Y (IsHypersurfacePresentation.submatrix I₀ id).det :=
    (h_loc_22492 E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.le_iterate_of_growth 2 g; omega)
      fun i j => h_loc_9617 _ _
  have h_loc_8760 : Alg_102 (G^[4] g) Y (IsHypersurfacePresentation.submatrix I₀ id).det⁻¹ := (h_mem_1466 E₁ _ _ _ hδ hδ).2.2.2.1
  have h_iff_13 : ∀ β l k, A β l k ∈ z.A := fun β l k => h_loc_2565 (k := 1) _ (by norm_num) (h_loc_4851 β l k)
  have h_mem_1504 : ∀ c l, IsHypersurfacePresentation c l ∈ z.A := fun c l => h_loc_2565 _ (by norm_num) (h_loc_9617 c l)
  let ReductionBounds : Matrix (Fin X.s) (Fin n') F := IsHypersurfacePresentation.map z.val
  have hDz : (ReductionBounds.submatrix I₀ id).det ≠ 0 := by
    have h := det_mem_and_map_1 z (IsHypersurfacePresentation.submatrix I₀ id) fun i j => h_mem_1504 _ _
    rw [show ReductionBounds.submatrix I₀ id = (IsHypersurfacePresentation.submatrix I₀ id).map z.val from rfl, ← h]
    exact specialization_bound_of_alg_size z hI₀ (h_loc_2565 _ (by norm_num) hδ) (h_loc_2565 _ le_rfl h_loc_8760)
  let upper_half_plane_twist : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : upper_half_plane_twist.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := upper_half_plane_twist * ReductionBounds
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v wed_100 =>
    eq_zero_of_minor_det_ne_zero hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact wed_100))
  obtain ⟨I, hI⟩ := exists_nonzero_maximal_minor M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, upper_half_plane_twist (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have wed_100 : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, ReductionBounds c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, place_val_linear_combination z _ _ fun l _ => z.A.mul_mem (h_mem_1504 c l) (h_iff_13 β l k)]
      exact Finset.sum_congr rfl fun l _ => residue_congr_mul z (h_mem_1504 c l) (h_iff_13 β l k)
    simp only [ℓ, M, wed_100, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have h_loc_23554 : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, det_mem_and_map_1 z (A β) (h_iff_13 β)]
  have h_le_873 : ∀ β k, weighted_moment_condition N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := parabolic_lie_automorphism_exp_of_nilpotent_ad F z h_loc_161 (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => h_le_1494 φ φ.2 c
    rw [hf, hm] at hx'
    refine weighted_moment_linear_transform hx' (fun i c => upper_half_plane_twist (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, AnalyticLocalSection.row, upper_half_plane_twist, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z h_loc_161 a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (primes_up_to N)
    (paired_integrals_eq_diagonal (primes_up_to N) + J / ((G^[4] g : ℕ) + 1)) lie_103 hI
    (fun β => ⟨specialization_bound_of_alg_size z (hA β).1 (h_loc_2565 _ (by norm_num) (h_le_1245 β)) (h_loc_2565 _ (by norm_num) (h_loc_16928 β)),
      fun k => specialization_bound_of_alg_size z ((hA β).2 k).1 (h_loc_2565 (k := 1) _ (by norm_num) (h_loc_6528 β k))
        (h_loc_2565 (k := 1) _ (by norm_num) (h_loc_16227 β k)), (h_loc_23554 β).symm⟩)
    eq_zero_of_rat_mul_integral (prime_mem_primes_up_to_of_dvd lie_103) (prime_weight_bound_reindex h_loc_23654 I) h_le_873 a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [h_loc_16777 _ (X.mem.1 k)]
            have := h_loc_11949.2 k
            nlinarith [height_rat_cast_le (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨forall_image_iff, h_loc_6489, arithmetic_family_of_base⟩ := finite_scale_estimate hG h_le_1832 h_loc_18399 h_loc_15553.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.iterate_le_size_add_mul le_rfl hg').trans (hL.2 g')
  have h_loc_13875 : 0 < G' g' := by have := hG.add_le_iterate_succ_of_le_iterate_2 99 g; omega
  have key := height_parameter_estimate_1 forall_image_iff (h_loc_6489.trans hW) (arithmetic_family_of_base.trans hW) h_loc_11949.1 h_loc_13875 (primes_up_to_card_bound N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left key hd
  have mul_106 : (finrank ℚ F : ℝ) * (n' * (paired_integrals_eq_diagonal (primes_up_to N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (paired_integrals_eq_diagonal (primes_up_to N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end w_arith.V.EffectiveHeightBounds.Moc_101
