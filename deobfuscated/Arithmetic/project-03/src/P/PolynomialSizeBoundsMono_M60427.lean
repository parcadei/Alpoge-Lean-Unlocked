module
public import P.DerivationFrameCondition_M45383

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Fintype (card)
open w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

private def derivation_matrix {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (t k) / t k

private def indexed_rational_derivation {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (i : Fin r) : Derivation ℚ K K :=
  ∑ b, (derivation_matrix v t)⁻¹ i b • v b

private theorem finite_derivation_apply {K ι : Type} [Field K] [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (g : K) : (∑ b ∈ s, D b) g = ∑ b ∈ s, D b g := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) D s) g
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]

private theorem coordinate_ne_zero_of_jacobian_ne_zero {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : der_108 v t ≠ 0) (k : Fin r) : t k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem euler_derivation_apply_coord {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : der_108 v t ≠ 0) (i k : Fin r) :
    indexed_rational_derivation v t i (t k) = if i = k then t k else 0 := by
  have dif_105 : IsUnit (derivation_matrix v t).det := isUnit_iff_ne_zero.mpr h
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul _ dif_105) i) k
  have hk := coordinate_ne_zero_of_jacobian_ne_zero v t h k
  have : indexed_rational_derivation v t i (t k) = ((derivation_matrix v t)⁻¹ * derivation_matrix v t) i k * t k := by
    rw [indexed_rational_derivation, finite_derivation_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [derivation_matrix, mul_assoc, div_mul_cancel₀ _ hk]
  rw [this, hm, Matrix.one_apply]
  split_ifs <;> simp

private theorem euler_derivation_eq_zero {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (g : K) (hg : ∀ i, v i g = 0) (i : Fin r) : indexed_rational_derivation v t i g = 0 := by
  rw [indexed_rational_derivation, finite_derivation_apply]
  simp [hg]

private theorem subst_algebra_map {K Ω π κ : Type} [Field K] [Field Ω] [Algebra K Ω] (p : π → K)
    (G : MvPolynomial (π ⊕ κ) ℤ) :
    subst (algebraMap K Ω ∘ p) G = MvPolynomial.map (algebraMap K Ω) (subst p G) := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP]; rcases i with i | i <;> simp

private theorem algebraic_relation_map {K Ω γ κ ι : Type} [Field K] [Field Ω] [Algebra K Ω] (a : ℕ)
    (y : γ → K) (t : κ → K) (ξ : ι → K) (h : bounded_algebraic_relation_1 a y t ξ) :
    bounded_algebraic_relation_1 a (algebraMap K Ω ∘ y) (algebraMap K Ω ∘ t) (algebraMap K Ω ∘ ξ) := by
  intro l
  obtain ⟨G, hb, eva_108, h0⟩ := h l
  refine ⟨G, hb, ?_, ?_⟩
  · rw [subst_algebra_map]
    exact fun h' => eva_108 ((MvPolynomial.map_injective _ (algebraMap K Ω).injective)
      (by simpa using h'))
  · have : (Sum.elim (algebraMap K Ω ∘ y) fun o : Option κ => o.elim ((algebraMap K Ω ∘ ξ) l)
        (algebraMap K Ω ∘ t)) = algebraMap K Ω ∘ Sum.elim y fun o : Option κ => o.elim (ξ l) t := by
      funext x
      rcases x with x | _ | x <;> rfl
    rw [this, MvPolynomial.aeval_algebraMap_apply, h0, map_zero]

private theorem valuation_estimate_of_derivation_lift (h_exists_135 : exists_derivation_adjustment_for_square_bounds) (hlift : bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure)
    {K γ ι : Type} [Field K] [CharZero K] [Fintype ι] (r a : ℕ) (y : γ → K) (ξ : ι → K)
    (I : Fin r → ι) (v : Fin r → Derivation ℚ K K) (hι : card ι ≤ a) (hy : ∀ i k, v i (y k) = 0)
    (h_loc_2086 : der_108 v (ξ ∘ I) ≠ 0) (halg : bounded_algebraic_relation_1 a y (ξ ∘ I) ξ) :
    ∃ (S : Finset (MvPolynomial γ ℤ))
      (v' : Fin r → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
      S.card ≤ valuation_exponent_bound r a ∧ (∀ s ∈ S, Bounded_1 (valuation_exponent_bound r a) s) ∧
      (∀ i g, v' i (algebraMap K (AlgebraicClosure K) g) =
        algebraMap K (AlgebraicClosure K) (indexed_rational_derivation v (ξ ∘ I) i g)) ∧
      ∀ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : ValuationUnitChart O (valuation_exponent_bound r a))
        (D : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
        (∀ P, Bounded_1 (valuation_exponent_bound r a) P →
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P = 0 ∨
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P ∈ 𝒲.H) →
        (∀ s ∈ S, 𝒲.SquareCornerBounds D (MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ y) s)) →
        ∃ c : Fin r → AlgebraicClosure K, ∀ l,
          𝒲.SquareCornerBounds (D + ∑ i, c i • v' i) (algebraMap K (AlgebraicClosure K) (ξ l)) := by
  choose v' hv' using fun i => hlift K (indexed_rational_derivation v (ξ ∘ I) i)
  have h_loc_16134 : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I) k) = 0 ↔ i ≠ k := by
    intro i k
    simp only [Function.comp_apply, hv']
    have := euler_derivation_apply_coord v (ξ ∘ I) h_loc_2086 i k
    simp only [Function.comp_apply] at this
    rw [this]
    have hk := coordinate_ne_zero_of_jacobian_ne_zero v (ξ ∘ I) h_loc_2086 k
    simp only [Function.comp_apply] at hk
    split_ifs with h <;> simp [h, hk]
  have h_loc_5765 : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ y) k) = 0 := by
    intro i k
    simp only [Function.comp_apply, hv', euler_derivation_eq_zero v (ξ ∘ I) (y k) (fun b => hy b k),
      map_zero]
  obtain ⟨S, hcard, hb, hS⟩ := h_exists_135 (AlgebraicClosure K) γ ι r a
    (algebraMap K (AlgebraicClosure K) ∘ y) (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)
    (algebraMap K (AlgebraicClosure K) ∘ ξ) v' hι h_loc_16134 h_loc_5765
    (algebraic_relation_map a y (ξ ∘ I) ξ halg)
  exact ⟨S, v', hcard, hb, hv', fun O 𝒲 D h1 h2 => hS O 𝒲 D h1 h2⟩

private theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs ≤
      ∑ e ∈ P.support, (P.coeff e).natAbs + ∑ e ∈ Q.support, (Q.coeff e).natAbs := by
  classical
  calc ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs
      ≤ ∑ e ∈ P.support ∪ Q.support, ((P + Q).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ e ∈ P.support ∪ Q.support, ((P.coeff e).natAbs + (Q.coeff e).natAbs) :=
        Finset.sum_le_sum fun e _ => by
          have : (P + Q).coeff e = P.coeff e + Q.coeff e := by simp
          rw [this]
          exact Int.natAbs_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm

private theorem bounded_var_add_const {σ : Type} (g : ℕ) (hg : 1 ≤ g) (k : σ) (m : ℤ)
    (hm : m.natAbs ≤ 1) :
    Bounded_1 g (MvPolynomial.X k + MvPolynomial.C m) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans ?_, (coe_107 _ _).trans ?_⟩
  · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simpa using hg
  · have h1 : ∑ e ∈ (MvPolynomial.X k : MvPolynomial σ ℤ).support,
        ((MvPolynomial.X k : MvPolynomial σ ℤ).coeff e).natAbs = 1 := by
      simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
    have h2 : ∑ e ∈ (MvPolynomial.C m : MvPolynomial σ ℤ).support,
        ((MvPolynomial.C m : MvPolynomial σ ℤ).coeff e).natAbs ≤ 1 := by
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · rw [MvPolynomial.support_C, ite_eq_right_of_eq_false _ _ (eq_false h), Finset.sum_singleton,
          MvPolynomial.coeff_zero_C]
        exact hm
    have h3 : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    omega

private theorem val_add_int_of_bounds {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {f : K}
    (hf : f ∈ z.A) (m : ℤ) : z.val (f + m) = z.val f + m := by
  have hfm : f + m ∈ z.A := add_mem hf (intCast_mem z.A m)
  unfold FieldValuedPoint.val
  rw [dite_eq_left hfm, dite_eq_left hf]
  have : (⟨f + m, hfm⟩ : z.A) = ⟨f, hf⟩ + (m : z.A) := by ext; simp
  rw [this, map_add, map_intCast]

private theorem exists_bounded_nested_representation {σ : Type} {g b X : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hgb : g ≤ b) (hX : 2 ≤ X) : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b P := by
  refine ⟨hP.1.trans hgb, ?_⟩
  calc w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height P ≤ 2 ^ g := hP.2
    _ ≤ X ^ g := Nat.pow_le_pow_left hX g
    _ ≤ X ^ b := Nat.pow_le_pow_right (by omega) hgb

private theorem germ_polynomial_bound {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hreg : absolute_value_integral_condition)
    {γ β : Type} [Fintype γ] [Finite β] (a' X L g : ℕ) (y : γ → 𝒢.K)
    (u : β → Derivation ℚ 𝒢.K 𝒢.K) (S : Finset (MvPolynomial γ ℤ)) (hg : 1 ≤ g) (h_mem_2490 : g ≤ size L)
    (h_le_1456 : card γ ≤ g) (h_le_6446 : card γ ≤ 2 ^ a') (hs : 𝒢.s ≤ a') (ha : a' ≤ L) (hX : 2 ≤ X)
    (hS : S.card ≤ g) (h_le_6888 : ∀ s ∈ S, Bounded_1 g s)
    (hy : ∀ k, 𝒢.EquivariantDomainMap X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c)
    (com_102 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0)
    (hli : LinearIndependent F (𝒢.exists_complementary_rank_minor u y).row) :
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), (∀ l, Bounded_1 g (τ l)) ∧
      𝒢.ScaleSeparationBounds (2 * g) X (L + submodule_dimension_bound_of_span a' 1) (fun l => MvPolynomial.aeval y (τ l)) ∧
      LinearIndependent F (𝒢.exists_complementary_rank_minor u fun l => MvPolynomial.aeval y (τ l)).row ∧
      (∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → ∃ l, τ l = s) ∧
      ∀ k, ∃ l, ∃ m : ℤ, MvPolynomial.aeval y (τ l) = y k + m := by
  classical
  let m : γ → ℤ := fun k => if 𝒢.z.val (y k) = 0 then 1 else 0
  let T : Finset (MvPolynomial γ ℤ) := S.filter (fun s => MvPolynomial.aeval y s ≠ 0) ∪
    Finset.univ.image fun k => MvPolynomial.X k + MvPolynomial.C (m k)
  have hshift : ∀ k, MvPolynomial.X k + MvPolynomial.C (m k) ∈ T := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hT : ∀ P ∈ T, Bounded_1 g P ∧ 𝒢.z.val (MvPolynomial.aeval y P) ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨h_loc_14536, eva_108⟩ := Finset.mem_filter.mp h
      exact ⟨h_le_6888 P h_loc_14536, com_102 P h_loc_14536 eva_108⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      refine ⟨bounded_var_add_const g hg k (m k) (by simp only [m]; split_ifs <;> simp), ?_⟩
      rw [show MvPolynomial.aeval y (MvPolynomial.X k + MvPolynomial.C (m k)) = y k + (m k : 𝒢.K) by
        simp, val_add_int_of_bounds 𝒢.z (hy k).1.1 (m k)]
      simp only [m]
      split_ifs with h0
      · simp [h0]
      · simpa using h0
  have hmem : ∀ l, (T.equivFin.symm l : MvPolynomial γ ℤ) ∈ T := fun l => (T.equivFin.symm l).2
  refine ⟨T.card, fun l => (T.equivFin.symm l : MvPolynomial γ ℤ), fun l => (hT _ (hmem l)).1,
    ⟨?_, fun l => ⟨?_, (hT _ (hmem l)).2⟩⟩, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, two_mul]
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_filter_le _ _).trans hS)
      (Finset.card_image_le.trans ?_))
    simpa using h_le_1456
  · exact (hreg F 𝒢 a' X L).2.2.2.1 γ y _ hs ha hX h_le_6446 (fun k => (hy k).1)
      (exists_bounded_nested_representation (hT _ (hmem l)).1 h_mem_2490 hX)
  · cases nonempty_fintype β
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine (Fintype.linearIndependent_iff.mp hli) c ?_
    funext k
    have h := congrFun hc (T.equivFin ⟨_, hshift k⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h ⊢
    simpa [Germ.exists_complementary_rank_minor, Matrix.row, map_intCast] using h
  · intro s hs eva_108
    exact ⟨T.equivFin ⟨s, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, eva_108⟩)⟩, by simp⟩
  · intro k
    exact ⟨T.equivFin ⟨_, hshift k⟩, m k, by simp⟩

private theorem projective_point_field_condition_mono_1 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ}
    (h : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b P) (hb : b ≤ b') (hX : 1 ≤ X) : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem one_add_sum_pos_and_ge (L : ℕ) : L ≤ size L :=
  ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self)).le

private theorem genus_bound_add_le_2 (a : ℕ) : submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 0 ≤ submodule_dimension_bound_of_span a 6 := by
  unfold submodule_dimension_bound_of_span
  have hx : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = x at hx ⊢
  have h5 : 2 ≤ x ^ 5 := hx.trans (Nat.le_self_pow (by norm_num) _)
  calc x ^ 1 + x ^ 0 = x + 1 := by rw [pow_one, pow_zero]
    _ ≤ x * 2 := by omega
    _ ≤ x * x ^ 5 := Nat.mul_le_mul_left _ h5
    _ = x ^ 6 := by ring

private theorem arithmetic_scale_reduction {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L 6) :
    𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 1) 0 := by
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH h_loc_18716 => h.2.2.2 H hH ?_⟩
  refine projective_point_field_condition_mono_1 h_loc_18716 (polynomial_size_bounds_mono_2 ?_) (by have := h.2.2.1; omega)
  have := genus_bound_add_le_2 a
  omega

private theorem le_valuation_exponent_bound (r a : ℕ) : a ≤ valuation_exponent_bound r a := by
  unfold valuation_exponent_bound
  refine (Nat.lt_pow_succ_log_self (by norm_num) a).le.trans (Nat.pow_le_pow_right two_pos ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem square_corner_bounds_congr {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}
    (𝒲 : ValuationUnitChart O n) {D D' : Derivation ℚ Ω Ω} {x : Ω} (h : D x = D' x) (hD : 𝒲.SquareCornerBounds D x) :
    𝒲.SquareCornerBounds D' x := by
  unfold ValuationUnitChart.SquareCornerBounds at hD ⊢
  rwa [← h]

private theorem aeval_algebraic_closure_comp {K σ : Type} [Field K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ x) P =
      algebraMap K (AlgebraicClosure K) (MvPolynomial.aeval x P) :=
  MvPolynomial.aeval_algebraMap_apply _ _ _

theorem absolute_value_valuation_estimate_1 : absolute_value_condition_31 := by
  intro hlift hreg _ _ h_exists_135 F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h_loc_4613
  obtain ⟨hsq, -, h_le_2285, hξ, -, hγ, hy, -, hvy, h_loc_2086, hli, halg⟩ := h_loc_4613
  have h_le_4758 : a ≤ valuation_exponent_bound r a := le_valuation_exponent_bound r a
  have hg1 : 1 ≤ valuation_exponent_bound r a := Nat.one_le_two_pow
  have hgg : valuation_exponent_bound r a ≤ a' := (Nat.le_self_pow two_ne_zero _).trans hsq
  have h_loc_21560 := arithmetic_scale_reduction 𝒢 h_le_2285
  obtain ⟨hs, h_ne_zero_72, hX, -⟩ := h_le_2285
  have h_mem_2490 : valuation_exponent_bound r a ≤ size L := hgg.trans (h_ne_zero_72.trans (one_add_sum_pos_and_ge L))
  have h_le_6446 : card γ ≤ 2 ^ a' := (hγ.trans (h_le_4758.trans hgg)).trans Nat.lt_two_pow_self.le
  obtain ⟨S, v₀, hS, h_le_6888, hv₀, h_arg_7631⟩ :=
    valuation_estimate_of_derivation_lift h_exists_135 hlift r a y ξ I v hξ.1 hvy h_loc_2086 halg
  have com_102 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0 := by
    intro s hs' eva_108
    have h_loc_3892 : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a' 1) (MvPolynomial.aeval y s) :=
      (hreg F 𝒢 a' X L).2.2.2.1 γ y s hs h_ne_zero_72 hX h_le_6446 (fun k => (hy k).1)
        (exists_bounded_nested_representation (h_le_6888 s hs') h_mem_2490 hX)
    exact ((hreg F 𝒢 a' X (L + submodule_dimension_bound_of_span a' 1)).2.2.2.2.1 _ h_loc_21560 h_loc_3892).1 eva_108
  obtain ⟨N, τ, h_loc_21296, h_le_4107, h_linIndep_29, h_mem_2110, -⟩ := germ_polynomial_bound 𝒢 hreg a' X L (valuation_exponent_bound r a) y u S
    hg1 h_mem_2490 (hγ.trans h_le_4758) h_le_6446 hs h_ne_zero_72 hX hS h_le_6888 hy com_102 hli
  refine ⟨N, τ, h_loc_21296, h_le_4107, h_linIndep_29, ?_⟩
  intro v' hv' O 𝒲 D hH h_loc_19040
  have helim : (Sum.elim (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ y)
      (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ ξ ∘ I)) =
      algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ Sum.elim y (ξ ∘ I) := by
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨c, hc⟩ := h_arg_7631 O 𝒲 D (fun P hP => by rw [helim, aeval_algebraic_closure_comp]; exact hH P hP)
    (fun s hs' => by
      rw [aeval_algebraic_closure_comp]
      by_cases h0 : MvPolynomial.aeval y s = 0
      · left
        rw [h0, map_zero]
      · obtain ⟨l, hl⟩ := h_mem_2110 s hs' h0
        rw [← hl]
        exact h_loc_19040 l)
  refine ⟨fun b => ∑ i, c i * algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ((derivation_matrix v (ξ ∘ I))⁻¹ i b),
    fun l => square_corner_bounds_congr 𝒲 ?_ (hc l)⟩
  simp only [Derivation.add_apply, finite_derivation_apply, Derivation.smul_apply, smul_eq_mul, hv₀,
    hv', indexed_rational_derivation, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end w_arith.V.number_field_polynomial_2
