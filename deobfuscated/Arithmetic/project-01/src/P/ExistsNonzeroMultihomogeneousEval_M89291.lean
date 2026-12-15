module
public import P.ConeTangentCoordinates_M52403
public import P.WeightedNormMulLe_M50197
public import P.FiniteFieldCondition_M67187
public import P.ExistsIndependentMinor_M73028
public import P.SumPullbackEqOfBilinearFormEq_M00630
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial Matrix w_arith.V.EffectiveForm_1

namespace evaluation_condition_of_lift

theorem submodule_group_property_1 : matrix_submodule_condition_36 := by
  intro F V _ _ _ _ U m hm h0 aeval_smul_of_homogeneous_2 w hw
  classical
  obtain ⟨b, h_subset_15, hlo_136, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, hlo_136]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact aeval_smul_of_homogeneous_2 _ _ (h_subset_15 x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem pairing_matrix_factorization {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem bounded_finite_coordinate_polynomial {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : polynomial_family_space g τ → κ) (e e' : E) :
    Bounded_1 (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (eval2_pderiv_sum_smul_map t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, Bounded_1 2 (weighted_norm_mul_le t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : Bounded_1 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (bombieri_lang_height_conjecture_holds_1 σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, Bounded_1 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (bombieri_lang_height_conjecture_holds_1 σ σ 1 2 (X v) 0).1 (by norm_num) ((bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 v)
    have h_loc_12064 : ∀ v v', Bounded_1 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 v)
        ((bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 v')
    unfold weighted_norm_mul_le
    split_ifs
    all_goals first | exact h1 | exact (bombieri_lang_height_conjecture_holds_1 σ σ 2 0 0 0).2.1 | exact hX _ | exact h_loc_12064 _ _
  unfold eval2_pderiv_sum_smul_map
  have hq : ∀ j b q, Bounded_1 (Fintype.card τ * 2 + 1)
      ((∏ t, weighted_norm_mul_le t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((bombieri_lang_height_conjecture_holds_1 σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => weighted_norm_mul_le t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (bombieri_lang_height_conjecture_holds_1 σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, Bounded_1 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, weighted_norm_mul_le t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((bombieri_lang_height_conjecture_holds_1 σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have h_le_4109 : (boolean_support t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have qua_113 : ∀ j, Bounded_1 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ boolean_support t₀ t₁, ∑ q : τ → E × E, (∏ t, weighted_norm_mul_le t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((bombieri_lang_height_conjecture_holds_1 σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (boolean_support t₀ t₁) _ fun b _ => hsq j b).1
    exact (bombieri_lang_height_conjecture_holds_1 σ σ _ _ _ 0).1 (by omega) this
  have := ((bombieri_lang_height_conjecture_holds_1 σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => qua_113 j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (bombieri_lang_height_conjecture_holds_1 σ σ _ _ _ 0).1 (by omega) this

theorem exists_nonzero_multihomogeneous_eval {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : symmetric_span_nonsingularity) (hsym : ∀ t, (B t).IsSymm)
    (h_loc_1707 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (weierstrass_root_parameters : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (h_ne_zero_323 : A₀.det ≠ 0) (h_lt_130 : k ≤ g)
    (hk : 0 < k) :
    ∃ p : polynomial_family_space g τ × Fin g → F, eval p (Matrix.of fun i i' => gram_form_eq_quadratic_of_sum H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set block_fractional_action : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with h_loc_7283
  have h_loc_243 : ∀ t, (block_fractional_action t).IsSymm := fun t => by
    show (block_fractional_action t)ᵀ = block_fractional_action t
    exact Matrix.ext fun i i' => by simp [h_loc_7283, h_loc_1707 t (H (I₀ i'))]
  have exists_det_difference_representation : ∀ x : Fin k → F, (∀ t, block_fractional_action t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [h_loc_7283, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => eq_zero_of_dot_product_span H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, weierstrass_root_parameters, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero h_ne_zero_323
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [h_loc_1707, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have h_loc_21557 : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra eva_108
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr eva_108)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have h_loc_22623 : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ h_loc_22623 t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set h_loc_17141 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with h_le_2083
  set h_loc_833 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with h_loc_15456
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      polynomial_family_space g τ × Fin g → F := fun MatrixModules SiegelGeometryCoreHypotheses v =>
    (if v.1.2.2.2 then (if v.1.2.1 then SiegelGeometryCoreHypotheses v.1.1 v.1.2.2.1 else MatrixModules v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then SiegelGeometryCoreHypotheses v.1.1 v.1.2.2.1 else MatrixModules v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ MatrixModules SiegelGeometryCoreHypotheses j i i', eval (pt MatrixModules SiegelGeometryCoreHypotheses) (Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      h_loc_17141 (MatrixModules j) i i' := by
    intro MatrixModules SiegelGeometryCoreHypotheses j i i'
    rw [RingHom.map_det]; simp only [h_le_2083, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [block_dot_product_formula, pt]
  have hβ : ∀ MatrixModules SiegelGeometryCoreHypotheses j i i', eval (pt MatrixModules SiegelGeometryCoreHypotheses) (Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      h_loc_833 (SiegelGeometryCoreHypotheses j) i i' := by
    intro MatrixModules SiegelGeometryCoreHypotheses j i i'
    rw [RingHom.map_det]; simp only [h_loc_15456, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [block_dot_product_formula, pt]
  have is_unit_of_matrix_base_change : ∀ MatrixModules SiegelGeometryCoreHypotheses, (eval (pt MatrixModules SiegelGeometryCoreHypotheses)).mapMatrix (Matrix.of fun i i' => gram_form_eq_quadratic_of_sum H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (h_loc_17141 (MatrixModules j) + if t₁ = t₀ then 0 else h_loc_833 (SiegelGeometryCoreHypotheses j)) := fun MatrixModules SiegelGeometryCoreHypotheses => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold gram_form_eq_quadratic_of_sum; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show boolean_support t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show boolean_support t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨h_arg_681, hmem, dif_105⟩ := hInv F τ k block_fractional_action h_loc_243 exists_det_difference_representation
  by_cases eva_108 : t₁ = t₀
  · have szp_100 : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) eva_108
    letI : Unique τ := ⟨⟨t₀⟩, szp_100⟩
    have h_loc_18534 : ∀ X, h_loc_17141 X = block_fractional_action t₀ := fun X => Matrix.ext fun i i' => by
      simp [h_le_2083, h_loc_7283, Matrix.det_unique, szp_100 default]
    have h_mem_497 : h_arg_681 ∈ Submodule.span F {block_fractional_action t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [szp_100 t]; exact Submodule.subset_span rfl
      · rw [szp_100 t, szp_100 t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h_mem_497
    have hb : (block_fractional_action t₀).det ≠ 0 := by intro h0; apply dif_105; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := is_unit_of_matrix_base_change (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [eva_108, if_true, add_zero, h_loc_18534, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have h_loc_8258 : h_loc_17141 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_le_2083, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [eva_108]
    have h_loc_10657 : h_loc_833 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_loc_15456, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = h_loc_17141 X + h_loc_833 Y} with hU
    have hle : Submodule.span F (Set.range block_fractional_action ∪ {N | ∃ t t' C, N = block_fractional_action t * C * block_fractional_action t' - block_fractional_action t' * C * block_fractional_action t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (matrix_stability F τ g k B (fun i => H (I₀ i)) t₀ h_loc_21557 t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [h_loc_10657, add_zero]⟩
      · refine Submodule.span_mono ?_
          (matrix_span F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm eva_108) hsym h_loc_21557 t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [h_loc_8258, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul h_lt_130 h_lt_130
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have eval2_smul_of_is_homogeneous : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [h_le_2083, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_linear_combination_column t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [eva_108, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [h_loc_15456, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_linear_combination_column t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [eva_108, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have h_loc_9203 : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [h_loc_8258, h_loc_10657, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := submodule_group_property_1 F _ U (g ^ 2) hdim h_loc_9203 eval2_smul_of_is_homogeneous h_arg_681 (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = h_loc_17141 X + h_loc_833 Y := fun j => hu j
    choose MatrixModules SiegelGeometryCoreHypotheses h_arg_5528 using hu'
    refine ⟨pt MatrixModules SiegelGeometryCoreHypotheses, ?_⟩
    have hm := is_unit_of_matrix_base_change MatrixModules SiegelGeometryCoreHypotheses
    rw [RingHom.map_det]
    erw [hm]
    simp only [eva_108, if_false]
    have hs : ∑ j, (h_loc_17141 (MatrixModules j) + h_loc_833 (SiegelGeometryCoreHypotheses j)) = h_arg_681 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (h_arg_5528 j).symm
    rw [hs]; exact dif_105

end evaluation_condition_of_lift

open evaluation_condition_of_lift in
public theorem number_field_polynomial_estimate_holds : evaluation_condition_of_lift := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have h_loc_1707 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [factorial_smul_alternating_expansion, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have wed_100 : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => eq_zero_of_dot_product_span H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have height_bihomogeneous_le : ∀ a, B t₀ a = 0 := fun a => eq_zero_of_dot_product_span H hH _ fun e' => by
        have := congrFun (wed_100 e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (height_bihomogeneous_le a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := finite_field_condition_7 E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have h_ne_zero_323 : A₀.det ≠ 0 := hA
  have h_lt_130 : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr h_ne_zero_323))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have weierstrass_root_parameters : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := eq_zero_of_dot_product_span H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [h_loc_1707 t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [h_loc_1707 t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have h_loc_14439 : Fintype.card (polynomial_family_space g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le h_loc_14439
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (polynomial_family_space g τ × Fin g) F) :=
    Matrix.of fun i i' => gram_form_eq_quadratic_of_sum H B t₀ t₁ (I₀ i) (I₀ i') with h_loc_3537
  set h_loc_7115 := C ((A₀.det)⁻¹ ^ 2) * M₀.det with h_arg_5062
  have stable_subspace_of_commuting_span : ∀ I, factorial_smul_alternating_expansion N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold factorial_smul_alternating_expansion; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have h_loc_5442 : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (polynomial_family_space g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (factorial_smul_alternating_expansion N col I * factorial_smul_alternating_expansion N col I') * h_loc_7115 =
      (Matrix.of fun a b => gram_form_eq_quadratic_of_sum H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [pairing_matrix_factorization (gram_form_eq_quadratic_of_sum H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => gram_expansion_left H B t₀ t₁ I₀ c hleft weierstrass_root_parameters e e')
      (fun e e' => gram_expansion_right H B t₀ t₁ I₀ c hright weierstrass_root_parameters e e') I I']
    beta_reduce
    rw [h_loc_5442, h_loc_5442, h_arg_5062, stable_subspace_of_commuting_span, stable_subspace_of_commuting_span]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ h_ne_zero_323, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, h_loc_3537]; ring
  refine ⟨hk, rename (Prod.map ε id) h_loc_7115, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have h_loc_16655 : h_loc_7115 = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      exists_nonzero_multihomogeneous_eval H B t₀ t₁ ht₁ hInv hsym h_loc_1707 hli hH col I₀ c weierstrass_root_parameters A₀ (fun i j => rfl) h_ne_zero_323 h_lt_130 hk
    apply hp
    have := congrArg (eval p) h_loc_16655
    rw [h_arg_5062, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero h_ne_zero_323))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      det_homogeneous_of_rows _ _ fun i i' => gram_minor_homogeneous H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (polynomial_family_space g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => eval2_pderiv_sum_smul_map t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := ternary_polynomial_condition.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => eval2_pderiv_sum_smul_map t₀ t₁ ε (I a) (I' b))) fun a b => coordinate_factor_degree_condition t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have dif_105 := (bombieri_lang_height_conjecture_holds_1 ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => eval2_pderiv_sum_smul_map t₀ t₁ ε (I a) (I' b)) fun a b => bounded_finite_coordinate_polynomial t₀ t₁ ε (I a) (I' b)
      have co_mul_vec_eq_map_of_real_mul_vec := (bombieri_lang_height_conjecture_holds_1 (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ dif_105 m
      refine (bombieri_lang_height_conjecture_holds_1 (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ co_mul_vec_eq_map_of_real_mul_vec
      rw [Fintype.card_fin]
      have h_loc_19712 := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have h_loc_108 := h_loc_19712.mat_101 hE hE
      have hgg := h_loc_19712.mat_101 hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have ten_101 := h_loc_19712.pow_le_span_bounded_monomials h_loc_108 hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => h_loc_19712.up hx (by norm_num)
      have hX1 := h_loc_19712.third_iterate_lower_bound s
      have h_loc_15211 := h3 _ ten_101
      have hn3 := h3 _ (h_loc_19712.up hn1 (by norm_num))
      have hg3 := h3 _ (h_loc_19712.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have prime_measure_eq_4 : k ≤ G^[3] s := h_lt_130.trans ((show g ≤ s by omega).trans (h_loc_19712.le_iterate_of_growth 3 s))
      have abv_100 : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have h_loc_12064 := h_loc_19712.mat_101 (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have h_loc_20325 := h_loc_19712.mat_101 (h_loc_19712.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) h_loc_12064
      exact hG.le ((Nat.mul_le_mul prime_measure_eq_4 hsum).trans h_loc_20325) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          specialize_option_vars (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (factorial_smul_alternating_expansion N col I * factorial_smul_alternating_expansion N col I') * aeval (specialize_option_vars H ε) h_loc_7115 =
          aeval (specialize_option_vars H ε) (C (factorial_smul_alternating_expansion N col I * factorial_smul_alternating_expansion N col I') * h_loc_7115) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (specialize_option_vars H ε)).mapMatrix (Matrix.of fun a b => gram_form_eq_quadratic_of_sum H B t₀ t₁ (I a) (I' b)) =
          (derivation_coordinate_map H B).mapMatrix (Matrix.of fun a b => eval2_pderiv_sum_smul_map t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, combined_theta_values_eval]
      rw [h3, ← RingHom.map_det]
      simp only [derivation_coordinate_map, RingHom.comp_apply, coeff_map]
      rfl

end w_arith.AbelianHeights_1.GradedOperatorExpansion
