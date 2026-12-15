import P.ExistsChartForParameterFiber_M53953
import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ResidueCongrMul_M76217
import P.ValEqHomOfMem_M96831

noncomputable section

namespace w_arith.ExtensionMatrices

open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation (place_val_zero residue_congr_mul place_val_linear_combination)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep.PolynomialExpansion_3 (specialize_mv_polynomial valuation_indicator)

namespace specialized_derivation_monomial_condition

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono_1 {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, effective_form_bound_mono h hb, he⟩

theorem alg_111 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : Alg_102 e y x) : Alg_102 e' y x :=
  exceptional_mono_1 h hx

theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y 0 :=
  ⟨X none, X_ne_zero _, (bombieri_lang_height_conjecture_holds_1 (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem map_inv_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← residue_congr_mul z hf hi, mul_inv_cancel₀ h0, w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.val_100]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem derivation_mv_polynomial_aeval {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem sum_smul_derivation_apply_1 {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem exists_integral_trace_denominator (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (wed_100 : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) wed_100.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, wed_100.injective.eq_iff]

theorem derivation_eq_sum_basis_partials (ext : FieldExtensionData.absolute_value_valuation_condition_1) (E : FinitelyIndexedField) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, sum_smul_derivation_apply_1]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, sum_smul_derivation_apply_1]
    simp [hD]

theorem auxiliary_index_card_le {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.apply_le_iterate_succ hx) (by omega)

end specialized_derivation_monomial_condition

open specialized_derivation_monomial_condition in
theorem integral_intermediate_field_bound : number_field_embedding_condition_7 := by
  intro dual ext G G' hL exists_bihomogeneous_coordinates cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨alg_size_arithmetic, exists_bounded_rational_representation, dependent, -, -, -, -, deriv, -⟩ := exists_bihomogeneous_coordinates
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have mem_regular_away_iff : ∀ {f : E.K} {e : ℕ}, Alg_102 e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (alg_111 he hf)
  have h_loc_8439 := zero_alg_of_size E.y
  have h12 : G 1 ≤ G^[2] g := hG.apply_le_iterate_succ (i := 1) (Nat.one_le_of_lt (hG.weight_lt_of_boundary_bound g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → Alg_102 (G^[2] g) E.y (m : E.K) :=
    fun m hm => alg_111 h12 ((alg_size_arithmetic E 1 0 0 h_loc_8439 h_loc_8439).2.2.2.2.2 m hm)
  have h1 : Alg_102 (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : Alg_102 (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  have hlo_117 : ∀ a, E.Inv_100 (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have hne_103 : ∀ a l, Alg_102 (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (hlo_117 a) (alg_111 hg2 (hx l))
  have h_mem_1300 : ∀ a l, D a (x l) ∈ z.A := fun a l => mem_regular_away_iff (hne_103 a l) (auxiliary_index_card_le hL (k := 2) (by norm_num) le_rfl)
  have h_mem_1060 : ∀ l, x l ∈ z.A := fun l => mem_regular_away_iff (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have h_mem_1439 : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    mem_regular_away_iff (alg_size_arithmetic E g _ _ (hx l) (hx l)).2.2.2.1 (auxiliary_index_card_le hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨h_mem_1060 l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, place_val_zero]
    · rw [div_eq_mul_inv, residue_congr_mul z (h_mem_1300 a l) (h_mem_1439 l), (map_inv_of_mem z (h_mem_1060 l) (h_mem_1439 l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra eva_108
      have hm := specialize_mv_polynomial z x (z.val ∘ x) hxA p
      have log_height_le_of_size_bound : Alg_102 (G g) E.y (aeval x p) :=
        (exists_bounded_rational_representation E g ι).1 x _ hx ⟨p, 1, hp, bounded_of_variable_or_constant g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        mem_regular_away_iff (alg_size_arithmetic E (G g) _ _ log_height_le_of_size_bound log_height_le_of_size_bound).2.2.2.1 (auxiliary_index_card_le hL (k := 1) (by norm_num) le_rfl)
      exact (map_inv_of_mem z hm.1 hi eva_108).2 (hm.2.trans hp0)
    have hc := derivation_mv_polynomial_aeval (D a) x p
    rw [hpx, map_zero] at hc
    have wed_100 := congrArg z.val hc
    rw [place_val_zero z, place_val_linear_combination z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (specialize_mv_polynomial z x _ hxA (pderiv l p)).1 (h_mem_1300 a l)] at wed_100
    refine Eq.trans ?_ wed_100.symm
    simp only [differentiable_on_fderiv_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_congr_mul z (specialize_mv_polynomial z x _ hxA (pderiv l p)).1 (h_mem_1300 a l), (specialize_mv_polynomial z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := exists_integral_trace_denominator dual hind
      have prime_measure_eq_3 : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.weight_lt_of_boundary_bound _).le
      have hme_100 : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [alg_111 (hG.weight_lt_of_boundary_bound _).le h1, alg_111 (hG.weight_lt_of_boundary_bound _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, hne_103 a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (derivation_eq_sum_basis_partials ext E D hy hD (δ t)) (x (T s))
            rw [prime_measure_eq_3 t s, sum_smul_derivation_apply_1] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have h_mem_1208 : ∀ a, c a ∈ z.A := fun a =>
          mem_regular_away_iff (hc a).2 (auxiliary_index_card_le hL (k := 3) (by norm_num) (hG.apply_le_iterate_succ le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [valuation_indicator, place_val_linear_combination z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (h_mem_1300 a (T s)) (h_mem_1208 a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (residue_congr_mul z (h_mem_1300 a (T s)) (h_mem_1208 a)).symm
      choose c hc using hme_100
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have h_loc_23187 : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [h_loc_23187]
    · left
      obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, h_ne_zero_173, effective_form_bound_mono (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) h_loc_24104, ?_⟩
      have hm := specialize_mv_polynomial z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [h_mem_1351, place_val_zero])

end w_arith.ExtensionMatrices
