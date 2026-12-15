import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace integral_bound_of_lift

variable {K : Type} [Field K] [CharZero K]

theorem alg_111 {g g' : ℕ} {σ : Type} {τ : σ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g τ x) : Alg_102 g' τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, ((bombieri_lang_height_conjecture_holds_1 _ σ g g' H H).1 h hb), h0⟩

theorem alg_of_size_of_map_1 {K' : Type} [Field K'] (f : K →+* K') {g : ℕ} {σ : Type} {τ : σ → K}
    {x : K} (hx : Alg_102 g (f ∘ τ) (f x)) : Alg_102 g τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  have : f (aeval (fun o : Option σ => o.elim x τ) H) = aeval (fun o : Option σ =>
      o.elim (f x) (f ∘ τ)) H := by
    rw [show (fun o : Option σ => o.elim (f x) (f ∘ τ)) = f.toIntAlgHom ∘ (fun o : Option σ =>
        o.elim x τ) by
      funext o; cases o <;> rfl]
    change f.toIntAlgHom _ = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [h0] at this
  exact f.injective (by rw [this, map_zero])


theorem bounded_mv_polynomial_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem variable_degree_and_coeff_sum_le {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_constant {σ : Type} {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ)
    :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm

theorem bounded_neg_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

theorem bounded_add_succ {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem matrix_bound_mul_1 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_mul_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k *
    g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_sum_and_prod_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s,
    Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded_1 (s.card * g) (∏ i ∈ s, f i) :=
  (bombieri_lang_height_conjecture_holds_1 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem aeval_int_mem_valuation_subring_2 {n : ℕ} (τ : Fin n → K) (P : MvPolynomial (Fin n) ℤ) : aeval τ P ∈ ring τ :=
    by
  show _ ∈ Algebra.adjoin ℚ (Set.range τ)
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem variable_dvd_of_map_dvd {σ κ : Type} [Field κ] [CharZero κ] (l : σ) (c : MvPolynomial σ ℤ)
    (h : (X l : MvPolynomial σ κ) ∣ MvPolynomial.map (algebraMap ℤ κ) c) : (X l : MvPolynomial σ
        ℤ) ∣ c := by
  classical
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero] at h ⊢
  ext m
  have := congrArg (fun p : MvPolynomial σ κ => p.coeff m) h
  by_cases hm : Finsupp.single l 1 ≤ m
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hm]; rfl
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_map] at this
    rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm]
    have h0 : (algebraMap ℤ κ) (c.coeff m) = 0 := by simpa using this
    have : c.coeff m = 0 := by simpa using h0
    simpa using this

theorem top_fg_of_adjoin_eq_top {ι : Type} [Finite ι] (y : ι → K) (hy : gen y = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  refine IntermediateField.fg_def.2 ⟨Set.range y, Set.finite_range y, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, bot_sup_eq,
      IntermediateField.restrictScalars_top]
  exact hy

theorem adjoin_bot_restrict_scalars (s : Set K) :
    (Algebra.adjoin (⊥ : IntermediateField ℚ K) s).restrictScalars ℚ = Algebra.adjoin ℚ s := by
  rw [Algebra.Subalgebra.restrictScalars_adjoin]
  refine sup_eq_right.mpr ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp c.2
  show (c : K) ∈ _
  rw [← hr]; exact Subalgebra.algebraMap_mem _ r

theorem transcendence_basis_update_inv {n : ℕ} {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) := by
  have hind := w_arith.MonotoneChainCompleteness.trace_polynomial_representation.algebraic_independent_update_inv hτ.1 l
  have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsAlgebraic.of_finite _ _
  have h_inj_21 : AlgebraicIndependent (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) :=
    hind.extendScalars _
  refine (h_inj_21.isTranscendenceBasis_iff_isAlgebraic).2 ⟨fun z => ?_⟩
  have h1 : IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) z := hτ.isAlgebraic.isAlgebraic z
  rw [← IntermediateField.isAlgebraic_adjoin_iff,
    ← w_arith.MonotoneChainCompleteness.trace_polynomial_representation.adjoin_update_inv_eq τ l,
        IntermediateField.isAlgebraic_adjoin_iff,
    ← adjoin_bot_restrict_scalars] at h1
  exact h1

theorem modular_matrix_count_bound {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : relative_derivation_pair_condition τ θ W) :
    0 < (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ∧
    (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ W.natDegree ∧
    Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range τ))
        θ)) ≠ 0 ∧
    ∀ x, x = ∑ i : Fin (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) *
      ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
        Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range
            τ)) θ))) := by
  classical
  set L := IntermediateField.adjoin ℚ (Set.range τ) with h_loc_21268
  have h_mem_1985 : ∀ i, τ i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  let φ : MvPolynomial (Fin n) ℤ →+* L := (MvPolynomial.aeval (fun i => (⟨τ i,
      h_mem_1985 i⟩ : L))).toRingHom
  have hφ : (algebraMap L K).comp φ = (aeval τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ]
  have h_mem_374 : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have h_monic_17 : (W.map φ).Monic := hW.1.map φ
  have h_mem_679 : IsIntegral L θ := ⟨W.map φ, h_monic_17, h_mem_374⟩
  have exists_weighted_homogeneous_monic_relation : (minpoly L θ).natDegree ≤ W.natDegree := by
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd L θ h_mem_374) h_monic_17.ne_zero
    rwa [hW.1.natDegree_map] at this
  have htop : IntermediateField.adjoin L {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top,
        eq_top_iff,
      ← hW.2.2.2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rcases o with _ | j
    · show θ ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_right : IntermediateField.adjoin ℚ {θ} ≤ L ⊔ _)
          (IntermediateField.mem_adjoin_simple_self ℚ θ)
    · show τ j ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_left : L ≤ L ⊔ _) (h_mem_1985 j)
  have hadj : Algebra.adjoin L {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_mem_679.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop h_mem_679 hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen h_mem_679 hadj
  have hdim : pb.dim = (minpoly L θ).natDegree := PowerBasis.ofAdjoinEqTop_dim h_mem_679 hadj
  have : FiniteDimensional L K := pb.finite
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  refine ⟨minpoly.natDegree_pos h_mem_679, exists_weighted_homogeneous_monic_relation,
    (Algebra.IsSeparable.isSeparable L θ).aeval_derivative_ne_zero (minpoly.aeval L θ), fun x => ?_⟩
  conv_lhs => rw [← pb.basis.traceDual.sum_repr x]
  refine Fintype.sum_equiv (finCongr hdim) _ _ fun i => ?_
  rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply,
    PowerBasis.coe_basis, hgen, Algebra.smul_def, IntermediateField.algebraMap_apply]
  simp

theorem exists_adjoin_evaluation_lift {n : ℕ} (τ : Fin n → K) : ∃ φ : MvPolynomial (Fin n) ℤ →+*
    IntermediateField.adjoin ℚ (Set.range τ),
    (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K).comp φ = (aeval τ).toRingHom := by
  have h_mem_1985 : ∀ i, τ i ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  refine ⟨(MvPolynomial.aeval (fun i => (⟨τ i,
      h_mem_1985 i⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).toRingHom, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

theorem aeval_option_eq_eval_left_1 {σ A : Type} [CommRing A] (v : Option σ → A) (R : MvPolynomial (Option σ) ℤ) :
    aeval v R = Polynomial.eval₂ (aeval (v ∘ some)).toRingHom (v none) (optionEquivLeft ℤ σ R) := by
  have h : (aeval v).toRingHom =
      (Polynomial.eval₂RingHom (aeval (v ∘ some)).toRingHom (v none)).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · rintro (_ | s) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun f => f R) h

theorem zero_alg_of_size {σ : Type} {τ : σ → K} {b : ℕ} (hb : 1 ≤ b) : Alg_102 b τ 0 :=
  ⟨X none, X_ne_zero _, bounded_mv_polynomial_mono hb (variable_degree_and_coeff_sum_le _), by simp⟩

theorem bounded_elementary_symmetric (N k : ℕ) : Bounded_1 (N + 2 ^ N) (MvPolynomial.esymm (Fin N) ℤ k) := by
  classical
  rw [MvPolynomial.esymm]
  have h := (bounded_sum_and_prod_2 (g := N) (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t ht => by
      have := (bounded_sum_and_prod_2 (g := 1) t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => variable_degree_and_coeff_sum_le i).2
      refine bounded_mv_polynomial_mono ?_ this
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      omega).1
  refine bounded_mv_polynomial_mono ?_ h
  have : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card ≤ 2 ^ N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow N k
  omega

theorem relative_coefficient_height_bound {G : ℕ → ℕ} (h_loc_2020 : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : relative_derivation_pair_condition τ θ W) (h_le_6269 : height_polynomial_bound (G g) W) (j : ℕ) :
    Alg_102 (G^[4] g) τ ((minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff j : K) := by
  classical
  obtain ⟨hpos, exists_weighted_homogeneous_monic_relation, -, -⟩ := modular_matrix_count_bound hW
  obtain ⟨φ, hφ⟩ := exists_adjoin_evaluation_lift τ
  have hN : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ G g :=
      exists_weighted_homogeneous_monic_relation.trans h_le_6269.1
  have h1 : 1 ≤ G^[4] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 4 g; omega
  by_cases hj : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]; simpa using zero_alg_of_size (τ := τ) h1
  rw [not_lt] at hj
  have h_loc_4791 : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  have h_monic_43 := minpoly.monic h_loc_4791
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with h_loc_20177
  set N := P.natDegree with h_loc_22791
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let f : IntermediateField.adjoin ℚ (Set.range τ) →+* AlgebraicClosure K :=
    ι.comp (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K)
  have h_mem_679 : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have hdvd : P.map f ∣ (W.map φ).map f := Polynomial.map_dvd f (minpoly.dvd _ θ h_mem_679)
  have h_loc_5275 : (P.map f).natDegree = N := Polynomial.natDegree_map f
  have hsplit : (P.map f).Splits := IsAlgClosed.splits _
  have hcard : (P.map f).roots.card = N :=
      by rw [← h_loc_5275]; exact Polynomial.splits_iff_card_roots.mp hsplit
  have hcoeff : (P.map f).coeff j = (-1) ^ (N - j) * (P.map f).roots.esymm (N - j) := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits hsplit (by rw [h_loc_5275]; exact hj), h_loc_5275,
      (h_monic_43.map f).leadingCoeff, one_mul]
  let r : Fin (P.map f).roots.toList.length → AlgebraicClosure K := (P.map f).roots.toList.get
  have hr : Multiset.map r Finset.univ.val = (P.map f).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : (P.map f).roots.toList.length = N := by rw [Multiset.length_toList, hcard]
  have hcomp : f.comp φ = (aeval (ι ∘ τ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro i
      have := congrArg (fun h => ι (h (X i))) hφ
      simpa [f] using this
  have scaled_root_bound : ∀ i, W.eval₂ (aeval (ι ∘ τ)).toRingHom (r i) = 0 := fun i => by
    have hmem : r i ∈ (P.map f).roots := by rw [← Multiset.mem_toList]; exact List.get_mem _ _
    have h0 : Polynomial.eval (r i) (P.map f) = 0 :=
        (Polynomial.mem_roots (h_monic_43.map f).ne_zero).1 hmem
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
    rwa [Polynomial.map_map, hcomp, Polynomial.eval_map] at h2
  have hb1 : 2 * G g + 1 ≤ G^[3] g := by
    have h2g : 2 ≤ G^[1] g := by
      have := hG.add_two_le_majorant_1 g; simp only [Function.iterate_one]; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.mat_101 (i := 1) h2g le_rfl
    exact hG.lev_100 h2 (by have := hG.add_le_iterate_succ_of_le_iterate_2 2 g; omega)
  have hrs : ∀ i, Alg_102 (G^[3] g) (ι ∘ τ) (r i) := fun i => by
    refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
    · intro h; apply hW.1.ne_zero
      have := congrArg (optionEquivLeft ℤ (Fin n)) h
      simpa using this
    · refine bounded_mv_polynomial_mono hb1 ((bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) (G g) (G g) 0
        0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_)
      rw [AlgEquiv.apply_symm_apply]; exact h_le_6269
    · rw [aeval_option_eq_eval_left_1, AlgEquiv.apply_symm_apply]
      exact scaled_root_bound i
  have hind : AlgebraicIndependent ℚ (ι ∘ τ) :=
    hτ.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)) (RingHom.injective _)
  let E' : FinitelyIndexedField := { K := AlgebraicClosure K, τ := Fin n, y := ι ∘ τ, indep := hind }
  have hbe : (P.map f).roots.toList.length + 2 ^ (P.map f).roots.toList.length ≤ G^[3] g := by
    rw [hlen]
    have h2 : 2 ^ N ≤ G^[2] g := hG.two_pow_succ_le_of_scale_separation (i := 1) hN
    exact hG.lev_100 (hG.up (i := 1) hN (by norm_num)) h2
  have hq := (h_loc_2020.2.1 E' (G^[3] g) (Fin (P.map f).roots.toList.length)).1 r (ι (P.coeff j : K))
      hrs
    ⟨C ((-1) ^ (N - j)) * MvPolynomial.esymm (Fin (P.map f).roots.toList.length) ℤ (N - j), 1, ?_,
        ?_,
      by simp, ?_⟩
  · rw [← Function.iterate_succ_apply' G 3 g] at hq
    exact alg_of_size_of_map_1 ι hq
  · exact bounded_mv_polynomial_mono (by omega) (matrix_bound_mul_1 (bounded_constant (g := 0) ((-1) ^ (N - j)) (by simp [Int.natAbs_pow]))
      (bounded_elementary_symmetric _ (N - j)))
  · simpa using bounded_constant (σ := Fin (P.map f).roots.toList.length) (g := G^[3] g) 1
      (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · have : ι (P.coeff j : K) = (P.map f).coeff j := by rw [Polynomial.coeff_map]; rfl
    rw [map_one, one_mul, this, hcoeff, map_mul, MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    simp

theorem minpoly_quotient_coeff_eq_sum {L : Type} [Field L] [Algebra L K] {θ : K} (hθ : IsIntegral L θ) (i :
    ℕ) :
    (minpolyDiv L θ).coeff i = ∑ m ∈ Finset.range ((minpoly L θ).natDegree - i),
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m := by
  suffices h : ∀ k i, (minpoly L θ).natDegree - i = k → (minpolyDiv L θ).coeff i =
      ∑ m ∈ Finset.range k,
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m from h _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Finset.sum_range_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := natDegree_minpolyDiv_lt (R := L) hθ
    omega
  | succ k ih =>
    intro i hi
    rw [coeff_minpolyDiv, ih (i + 1) (by omega), Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, show i + 1 + (m + 1) = i + 1 + 1 + m by omega]
    ring

theorem minpoly_derivative_eval_sum {L : Type} [Field L] [Algebra L K] {θ : K} (hpos : 0 < (minpoly L
    θ).natDegree) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly L θ)) =
        ∑ j ∈ Finset.range (minpoly L θ).natDegree,
      ((j : K) + 1) * algebraMap L K ((minpoly L θ).coeff (j + 1)) * θ ^ j := by
  rw [Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_derivative_lt (by omega))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul]
  simp only [map_add, map_natCast, map_one]
  ring

theorem integral_solution_of_inverse_matrices {d g : ℕ} (X : CharZeroCoordinateData d) (hy : X.Inv_100 g X.y) : polynomial_direction_condition_1 g X.τ := by
  refine ⟨X.basis.1, ?_, d + 2, hy.1, X.y, hy.2, X.top⟩
  have hinj : Function.Injective X.T := fun a b h => X.basis.1.injective (by simp [h])
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem mem_of_integral_fraction {n : ℕ} {z : Fin n →
    K} {O : ValuationSubring K} (hO : rationals_and_tuple_mem_valuation_subring O z) {ρ : K}
    (hρ : IsIntegral (ring z) ρ) : ρ ∈ O := by
  let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := fun q => by simpa using hO.1 q }
  have hle : ring z ≤ S := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hO.2 j)
  let φ : ring z →+* O :=
    { toFun := fun a => ⟨a, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : IsIntegral O ρ := IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hρ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]
  exact y.2

theorem integral_of_monic_root {S : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) (hS : ∀ j,
    p.coeff j ∈ S)
    {t : K} (ht : p.eval t = 0) : IsIntegral S t := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap S K)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hS j⟩, rfl⟩) hp
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, ht]⟩

theorem eval_mul_inv_pow_mem_updated_ring {n : ℕ} (τ : Fin n → K) (l : Fin n) (P : MvPolynomial (Fin n) ℤ) (e : ℕ)
    (h : P.degreeOf l ≤ e) (hτ : τ l ≠ 0) :
    aeval τ P * (τ l)⁻¹ ^ e ∈ ring (Function.update τ l (τ l)⁻¹) := by
  classical
  have hmem : ∀ j, j ≠ l → τ j ∈ ring (Function.update τ l (τ l)⁻¹) := fun j hj => by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨j, rfl⟩
    rwa [Function.update_of_ne hj] at this
  have hinv : (τ l)⁻¹ ∈ ring (Function.update τ l (τ l)⁻¹) := by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨l, rfl⟩
    rwa [Function.update_self] at this
  rw [P.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  have dependent_of_height_axioms : a l ≤ e := (monomial_le_degreeOf l ha).trans h
  rw [aeval_monomial, Finsupp.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have h1 : (τ l)⁻¹ ^ e = (τ l)⁻¹ ^ (e - a l) * (τ l)⁻¹ ^ a l := by rw [← pow_add,
      Nat.sub_add_cancel dependent_of_height_axioms]
  have h2 : τ l ^ a l * (τ l)⁻¹ ^ a l = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ, one_pow]
  have key : algebraMap ℤ K (P.coeff a) * (τ l ^ a l * ∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ e
      = algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
          (τ l)⁻¹ ^ (e - a l) := by
    rw [h1]
    linear_combination (algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ (e - a l)) * h2
  rw [key]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (Subalgebra.pow_mem _ hinv _)
  · rw [eq_intCast]; exact intCast_mem _ _
  · exact Subalgebra.prod_mem _ fun j hj =>
      Subalgebra.pow_mem _ (hmem j (Finset.ne_of_mem_erase hj)) _

theorem integral_of_relative_relation {n : ℕ} {τ : Fin n →
    K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : relative_derivation_pair_condition τ θ W) : IsIntegral (ring τ) θ := by
  refine integral_of_monic_root (p := W.map (aeval τ).toRingHom) (hW.1.map _) (fun j => ?_) ?_
  · rw [Polynomial.coeff_map]; exact aeval_int_mem_valuation_subring_2 τ _
  · rw [Polynomial.eval_map]; exact hW.2.1

theorem integral_scaled_at_inverse_coordinate {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : relative_derivation_pair_condition τ θ W) {D : ℕ} (hD : ∀ k,
        (W.coeff k).totalDegree ≤ D) (l : Fin n) (hτ : τ l ≠ 0) :
    IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D) := by
  have hm := hW.1.map (aeval τ).toRingHom
  refine integral_of_monic_root (p := (W.map (aeval τ).toRingHom).scaleRoots ((τ l)⁻¹ ^ D))
    ((Polynomial.monic_scaleRoots_iff _).2 hm) (fun j => ?_) ?_
  · rw [Polynomial.coeff_scaleRoots, hW.1.natDegree_map, Polynomial.coeff_map, ← pow_mul]
    refine eval_mul_inv_pow_mem_updated_ring τ l _ _ ?_ hτ
    by_cases hj : j < W.natDegree
    · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((hD j).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    · rcases (not_lt.mp hj).eq_or_lt with h | h
      · rw [← h, hW.1.coeff_natDegree]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp
  · have h0 : Polynomial.eval₂ (RingHom.id K) θ (W.map (aeval τ).toRingHom) = 0 := by
      rw [← Polynomial.eval, Polynomial.eval_map]; exact hW.2.1
    have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := (τ l)⁻¹ ^ D) h0
    rw [Polynomial.eval, mul_comm]; exact this

theorem integral_at_inverse_chart (h_loc_19178 : FieldExtensionData.valuation_unit_ratio_representation) {d : ℕ} (X : CharZeroCoordinateData d) {x : X.K} (hx : IsIntegral
    (ring X.τ) x)
    (g : ℕ) (h_loc_23654 : ∀ l O, dominant_after_coordinate_inversion X.τ l O → x / X.τ l ^ g ∈ O) (l : Fin X.n) :
    IsIntegral (ring (Function.update X.τ l (X.τ l)⁻¹)) (x / X.τ l ^ g) := by
  classical
  set τ' := Function.update X.τ l (X.τ l)⁻¹ with hτ'
  have hind : AlgebraicIndependent ℚ τ' :=
    w_arith.MonotoneChainCompleteness.trace_polynomial_representation.algebraic_independent_update_inv X.basis.1 l
  by_contra hni
  have h_loc_23738 : ¬ IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range τ')) (x / X.τ
      l ^ g) := by
    intro h; apply hni
    have : IsIntegral ((Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range
        τ')).restrictScalars ℚ)
      (x / X.τ l ^ g) := h
    rwa [adjoin_bot_restrict_scalars] at this
  have hfg := top_fg_of_adjoin_eq_top X.y X.top
  have hbasis := transcendence_basis_update_inv X.basis l
  obtain ⟨q, v, R, B, e, hq, wed_100, h_le_85, hR, hB, -, h_loc_22652, -⟩ := h_loc_19178 X.K ⊥ hfg X.n τ' hbasis _ h_loc_23738
  have h_loc_14013 : ∀ r ∈ R, v r ≤ 1 := fun r hr => h_loc_22652 r ((hB r).2 (isIntegral_algebraMap (x := (⟨r,
      hr⟩ : R))))
  have tangent_size_one_of_height_axioms : ¬ q ∣ 1 := fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  have exists_mvpolynomial_of_bivariate : ∀ p, v (MvPolynomial.aeval τ' p) ≤ 1 := fun p => h_loc_14013 _ ((hR _).2 ⟨p, 1, tangent_size_one_of_height_axioms,
      by simp⟩)
  have hunit : ∀ c, ¬ q ∣ c → v (MvPolynomial.aeval τ' c) = 1 := fun c hc => by
    have hc0 : MvPolynomial.aeval τ' c ≠ 0 := fun h0 => hc (by
      rw [hbasis.1 (h0.trans (map_zero _).symm)]; exact dvd_zero q)
    have h1 := exists_mvpolynomial_of_bivariate c
    have h2 : v (MvPolynomial.aeval τ' c)⁻¹ ≤ 1 :=
      h_loc_14013 _ ((hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hc0]⟩)
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hc0))).1 h2)
  have hequiv := Valuation.isEquiv_valuation_valuationSubring v
  have hC : ∀ r : ℚ, (r : X.K) ∈ v.valuationSubring := fun r => by
    have := exists_mvpolynomial_of_bivariate (MvPolynomial.C (algebraMap ℚ (⊥ : IntermediateField ℚ X.K) r))
    rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply, eq_ratCast] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have h_mem_1937 : ∀ j, τ' j ∈ v.valuationSubring := fun j => by
    have := exists_mvpolynomial_of_bivariate (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have hρ : x / X.τ l ^ g ∈ v.valuationSubring := by
    by_cases h_loc_8304 : q ∣ MvPolynomial.X l
    · refine h_loc_23654 l _ fun h => ⟨⟨hC, h_mem_1937⟩, ?_, fun c _ hc => ?_⟩
      · obtain ⟨r, hr⟩ := h_loc_8304
        have h1 : v (τ' l) ≤ v (MvPolynomial.aeval τ' q) := by
          have : τ' l = MvPolynomial.aeval τ' q * MvPolynomial.aeval τ' r := by
            rw [← map_mul, ← hr, MvPolynomial.aeval_X]
          rw [this, map_mul]; exact mul_le_of_le_one_right' (exists_mvpolynomial_of_bivariate r)
        exact hequiv.lt_one_iff_lt_one.1 (h1.trans_lt h_le_85)
      · obtain ⟨u, hu, h_loc_10071⟩ := MvPolynomial.dvd_X_iff_exists.1 h_loc_8304
        have hqX : q = u • MvPolynomial.X l := by
          rcases h_loc_10071 with h | h
          · exact absurd (h ▸ hu.map MvPolynomial.C) hq.not_isUnit
          · exact h
        have h_loc_24861 : (MvPolynomial.X l : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) ∣ q :=
          ⟨MvPolynomial.C u, by rw [hqX, MvPolynomial.smul_eq_C_mul, mul_comm]⟩
        have hnd : ¬ q ∣ MvPolynomial.map (algebraMap ℤ (⊥ : IntermediateField ℚ X.K)) c :=
          fun hd => hc (variable_dvd_of_map_dvd l c (dvd_trans h_loc_24861 hd))
        have := hunit _ hnd
        rw [MvPolynomial.aeval_map_algebraMap] at this
        exact hequiv.eq_one_iff_eq_one.1 this
    · have hl : v (τ' l) = 1 := by
        have := hunit (MvPolynomial.X l) h_loc_8304
        rwa [MvPolynomial.aeval_X] at this
      have h_loc_16258 : v (X.τ l) = 1 := by
        have : τ' l = (X.τ l)⁻¹ := Function.update_self _ _ _
        rw [this, map_inv₀] at hl; exact inv_eq_one.1 hl
      have h_loc_13692 : x ∈ v.valuationSubring := by
        refine mem_of_integral_fraction (z := X.τ) ⟨hC, fun j => ?_⟩ hx
        by_cases hj : j = l
        · subst hj; exact (v.mem_valuationSubring_iff _).2 h_loc_16258.le
        · have : τ' j = X.τ j := Function.update_of_ne hj _ _
          rw [← this]; exact h_mem_1937 j
      rw [Valuation.mem_valuationSubring_iff] at h_loc_13692 ⊢
      rw [map_div₀, map_pow, h_loc_16258, one_pow, div_one]; exact h_loc_13692
  rw [Valuation.mem_valuationSubring_iff] at hρ
  exact absurd wed_100 (not_lt.mpr hρ)

theorem integral_chart_gluing {n : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) {x θ : K}
    (hx : IsIntegral (ring τ) x) (hθ : IsIntegral (ring τ) θ) {g D : ℕ}
    (hxl : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (x / τ l ^ g))
    (h_loc_14414 : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D)) (i : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℚ, aeval τ P =
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ i) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) ∧ ∀ l, P.degreeOf l ≤ g + i * D := by
  classical
  have h_loc_21958 : ∀ {z : Fin n → K} {ρ : K}, IsIntegral (ring z) ρ → ∀ O : ValuationSubring K,
      (∀ c : ℚ, algebraMap ℚ K c ∈ O) → (∀ i, z i ∈ O) → ρ ∈ O :=
    fun hρ O h1 h2 => mem_of_integral_fraction ⟨fun q => by simpa using h1 q, h2⟩ hρ
  have ht := w_arith.MonotoneChainCompleteness.trace_polynomial_representation.valuation_criterion_of_adjoin hτ
    (L := IntermediateField.adjoin ℚ (Set.range τ)) rfl (h_loc_21958 (hx.mul (hθ.pow i)))
  rw [Algebra.adjoin_range_eq_range_aeval] at ht
  obtain ⟨P, hP⟩ := ht
  refine ⟨P, hP, fun l => ?_⟩
  apply w_arith.MonotoneChainCompleteness.trace_polynomial_representation.scaled_aeval_mem_adjoin hτ l
  have hL' : IntermediateField.adjoin ℚ (Set.range τ) =
      IntermediateField.adjoin ℚ (Set.range (Function.update τ l (τ l)⁻¹)) :=
    (w_arith.MonotoneChainCompleteness.trace_polynomial_representation.adjoin_update_inv_eq τ l).symm
  have hc : (τ l)⁻¹ ^ (g + i * D) ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin ℚ (Set.range τ) (Set.mem_range_self l))) _
  have hf : (x / τ l ^ g) * (θ * (τ l)⁻¹ ^ D) ^ i =
      (⟨_, hc⟩ : IntermediateField.adjoin ℚ (Set.range τ)) • (x * θ ^ i) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, div_eq_mul_inv, ← inv_pow]
    ring
  have := w_arith.MonotoneChainCompleteness.trace_polynomial_representation.valuation_criterion_of_adjoin
    (w_arith.MonotoneChainCompleteness.trace_polynomial_representation.algebraic_independent_update_inv hτ l) hL'
    (h_loc_21958 ((hxl l).mul ((h_loc_14414 l).pow i)))
  rw [hf, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at this
  exact this

theorem relative_generator_size_bound {G : ℕ → ℕ} (h_loc_2020 : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : relative_derivation_pair_condition τ θ W) (h_le_6269 : height_polynomial_bound (G g) W) (hθ : Alg_102 (G g) τ θ) :
    ∃ k ≤ G g, ∃ δ : Fin k → K, (∀ i, Alg_102 (G^[6] g) τ (δ i)) ∧ ∀ x, x = ∑ i : Fin k,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) * δ i := by
  classical
  obtain ⟨hpos, exists_weighted_homogeneous_monic_relation, hD0, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := modular_matrix_count_bound hW
  have h_loc_4791 : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with h_loc_20177
  set N := P.natDegree with h_loc_22791
  have hN : N ≤ G g := exists_weighted_homogeneous_monic_relation.trans h_le_6269.1
  refine ⟨N, hN, fun i => (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
    Polynomial.aeval θ (Polynomial.derivative P), fun i => ?_, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩
  let w : Option (Fin (N + 1)) → K := fun o =>
    o.elim θ fun j => algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff j)
  have h_loc_15306 : 4 * N + 1 ≤ G^[4] g := by
    have a1 : N + N ≤ G^[2] g := hG.lev_100 (i := 1) hN hN
    have a2 : (N + N) + (N + N) ≤ G^[3] g := hG.lev_100 a1 a1
    have a0 : 1 ≤ G^[3] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 3 g; omega
    have a3 : (N + N) + (N + N) + 1 ≤ G^[4] g := hG.lev_100 a2 a0
    omega
  have hw : ∀ o, Alg_102 (G^[4] g) τ (w o) := by
    rintro (_ | j)
    · exact alg_111 (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) hθ
    · exact relative_coefficient_height_bound h_loc_2020 hG hτ hW h_le_6269 j
  let EB : FinitelyIndexedField := { K := K, τ := Fin n, y := τ, indep := hτ }
  have h_loc_17797 : aeval w (∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) *
      X none ^ (j : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) = Polynomial.aeval θ (Polynomial.derivative P) := by
    rw [minpoly_derivative_eval_sum hpos, Finset.sum_range (fun j => ((j : K) + 1) *
      algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (j + 1)) * θ ^ j)]
    simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, w, Option.elim]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have h_loc_4651 : aeval w (∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) =
      (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i := by
    rw [minpoly_quotient_coeff_eq_sum h_loc_4791, Finset.sum_range (fun m => algebraMap
      (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (i + 1 + m)) * θ ^ m)]
    simp only [map_sum, map_mul, map_pow, aeval_X, w, Option.elim]
    rfl
  have hq := (h_loc_2020.2.1 EB (G^[4] g) (Option (Fin (N + 1)))).1 w
    ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
      Polynomial.aeval θ (Polynomial.derivative P)) hw
    ⟨∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ),
      ∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ), ?_, ?_, ?_, ?_⟩
  · rw [← Function.iterate_succ_apply' G 4 g] at hq
    exact alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) hq
  · have := (bounded_sum_and_prod_2 (g := N) (Finset.univ : Finset (Fin (N - i)))
      (fun m : Fin (N - i) => (X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun m _ => bounded_mv_polynomial_mono (by have := m.2; omega) (matrix_bound_mul_1 (variable_degree_and_coeff_sum_le _) (bounded_pow_mul_bound (variable_degree_and_coeff_sum_le none) (m : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact bounded_mv_polynomial_mono (by omega) this
  · have := (bounded_sum_and_prod_2 (g := N + 1 + N) (Finset.univ : Finset (Fin N))
      (fun j : Fin N => (C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun j _ => bounded_mv_polynomial_mono (by have := j.2; omega) (matrix_bound_mul_1 (matrix_bound_mul_1 (bounded_constant (g := N) ((j : ℤ) + 1) (by
        have := j.2
        have h2 : N < 2 ^ N := Nat.lt_two_pow_self
        omega)) (variable_degree_and_coeff_sum_le _)) (bounded_pow_mul_bound (variable_degree_and_coeff_sum_le none) (j : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact bounded_mv_polynomial_mono (by omega) this
  · rw [h_loc_17797]; exact hD0
  · rw [h_loc_17797, h_loc_4651, mul_div_cancel₀ _ hD0]

theorem size_monomial_mul {G : ℕ → ℕ} (h_loc_2020 : Pol_100.EquivariantRadialContraction G) {b n E : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (hb : 1 + n *
        E ≤ b) (hb2 : 2 ≤ b) {δ : K} (hδ : Alg_102 b τ δ) (α : Fin n → Fin (E + 1)) :
    Alg_102 (G b) τ ((∏ l, τ l ^ (α l : ℕ)) * δ) := by
  let EB : FinitelyIndexedField := { K := K, τ := Fin n, y := τ, indep := hτ }
  let w : Option (Fin n) → K := fun o => o.elim δ τ
  have hw : ∀ o, Alg_102 b EB.y (w o) := by
    rintro (_ | j)
    · exact hδ
    · refine ⟨X none - X (some j), sub_ne_zero.mpr (X_injective.ne (by simp)), ?_, by simp [w, EB]⟩
      rw [sub_eq_add_neg]
      exact bounded_mv_polynomial_mono (by omega) (bounded_add_succ (variable_degree_and_coeff_sum_le _) (bounded_neg_2 (variable_degree_and_coeff_sum_le _)))
  refine (h_loc_2020.2.1 EB b (Option (Fin n))).1 w _ hw
    ⟨X none * ∏ l, X (some l) ^ (α l : ℕ), 1, ?_, ?_, by simp, ?_⟩
  · have hp : Bounded_1 (Finset.univ.card * E) (∏ l : Fin n,
      (X (some l) : MvPolynomial (Option (Fin n)) ℤ) ^ (α l : ℕ)) :=
      (bounded_sum_and_prod_2 _ _ fun l _ =>
          bounded_mv_polynomial_mono (by have := (α l).2; simp; omega) (bounded_pow_mul_bound (variable_degree_and_coeff_sum_le (some l)) (α l : ℕ))).2
    simp only [Finset.card_univ, Fintype.card_fin] at hp
    exact bounded_mv_polynomial_mono (by omega) (matrix_bound_mul_1 (variable_degree_and_coeff_sum_le none) hp)
  · simpa using bounded_constant (σ := Option (Fin n)) (g :=
      b) 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · simp [w, mul_comm]

end integral_bound_of_lift

theorem integral_bound_of_lift : integral_valuation_condition_16 := by
  intro h_loc_19178 G G' hL h_loc_2020 h_loc_8050 g d X hy
  have hG := hL.1
  have commuting_matrix_polynomial_relation := integral_bound_of_lift.integral_solution_of_inverse_matrices X hy
  obtain ⟨θ, W, hW, h_le_6269, hθ⟩ := h_loc_8050 g X.K X.n X.τ commuting_matrix_polynomial_relation
  obtain ⟨k, hk, δ, hδ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := integral_bound_of_lift.relative_generator_size_bound h_loc_2020 hG X.basis.1 hW h_le_6269 hθ
  have h_loc_9351 := integral_bound_of_lift.integral_of_relative_relation hW
  set E := g + k * G g with hE
  let e : Fin k × (Fin X.n → Fin (E + 1)) → X.K := fun p => (∏ l, X.τ l ^ ((p.2 l : ℕ))) * δ p.1
  let eqv := Fintype.equivFin (Fin k × (Fin X.n → Fin (E + 1)))
  have val_151 : k ≤ G^[1] g := hk
  have hn : X.n ≤ G^[1] g := commuting_matrix_polynomial_relation.2.1.trans (hG.le_iterate_of_growth 1 g)
  have double_block_equiv_1 : E ≤ G^[3] g := by
    have h1 : k * G g ≤ G^[2] g := hG.mat_101 (i := 1) val_151 le_rfl
    have h2 : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
    exact hG.lev_100 h2 h1
  refine ⟨Fintype.card (Fin k × (Fin X.n → Fin (E + 1))), e ∘ eqv.symm, ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have h1 : E + 1 ≤ G^[4] g := hG.lev_100 double_block_equiv_1 (by have := hG.add_le_iterate_succ_of_le_iterate_2 3 g; omega)
    have h2 : (E + 1) ^ X.n ≤ G^[5] g := hG.pow_le_span_bounded_monomials h1 (hG.up hn (by norm_num))
    have h3 : k * (E + 1) ^ X.n ≤ G^[6] g := hG.mat_101 (hG.up val_151 (by norm_num)) h2
    exact hL.le h3 (by norm_num)
  · intro p
    have hb : 1 + X.n * E ≤ G^[6] g := by
      have h1 : X.n * E ≤ G^[4] g := hG.mat_101 (hG.up hn (by norm_num)) double_block_equiv_1
      have h2 : 1 + X.n * E ≤ G^[5] g := hG.lev_100 (by have := hG.add_le_iterate_succ_of_le_iterate_2 4 g; omega) h1
      exact hG.up h2 (by norm_num)
    exact integral_bound_of_lift.alg_111 (hL.le (i :=
        7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num))
      (integral_bound_of_lift.size_monomial_mul h_loc_2020 X.basis.1 hb (by have := hG.add_le_iterate_succ_of_le_iterate_2 6 g; omega)
          (hδ _) _)
  · intro x hx h_loc_23654
    have hxl := fun l => integral_bound_of_lift.integral_at_inverse_chart h_loc_19178 X hx g h_loc_23654 l
    have h_loc_14414 := fun l => integral_bound_of_lift.integral_scaled_at_inverse_coordinate hW (D := G g) (fun j => (h_le_6269.2 j).1) l
      (X.basis.1.ne_zero l)
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨P, hP, exists_weighted_homogeneous_monic_relation⟩ := integral_bound_of_lift.integral_chart_gluing X.basis.1 hx h_loc_9351 hxl h_loc_14414 i
    rw [← hP, P.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    have dependent_of_height_axioms : ∀ l, a l < E + 1 := fun l => by
      have h1 := (monomial_le_degreeOf l ha).trans (exists_weighted_homogeneous_monic_relation l)
      have h2 : (i : ℕ) * G g ≤ k * G g := Nat.mul_le_mul_right _ i.2.le
      omega
    have hmem : e (i, fun l => ⟨a l, dependent_of_height_axioms l⟩) ∈ is_unit_of_specialized_block_matrix (e ∘ eqv.symm) :=
      Submodule.subset_span ⟨eqv (i, fun l => ⟨a l, dependent_of_height_axioms l⟩), by simp⟩
    have : aeval X.τ (monomial a (P.coeff a)) * δ i = P.coeff a • e (i, fun l => ⟨a l, dependent_of_height_axioms l⟩) := by
      simp only [e, aeval_monomial, Finsupp.prod_pow, Algebra.smul_def]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hmem

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
