module
public import P.DerivationExtensionCriterion_M12791
import P.DerivationComplementOfBracket_M54328
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open w_arith.V.weighted_order_bound.is_surjective_mod_prime.System
open Fintype (card)

private theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeff_variable_1 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, effective_form_bound_mono h hb, he⟩

private theorem bounded_sum_variables {ι : Type} [Fintype ι] : Bounded_1 (card ι + 1) (∑ i,
    X i : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · have key : ∀ s : Finset ι, ∑ a ∈ (∑ i ∈ s, X i : MvPolynomial ι ℤ).support,
        ((∑ i ∈ s, X i : MvPolynomial ι ℤ).coeff a).natAbs ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine (coe_107 _ _).trans ?_
        rw [sum_nat_abs_coeff_variable_1]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [sum_nat_abs_coeff_variable_1]
  norm_num

private abbrev reconstruction_field (S : AnalyticLocalSection) (h : AlgebraicIndependent ℚ S.y) : FinitelyIndexedField where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem algebraic_size_sum {G : ℕ →
    ℕ} (hR : Pol_100.is_adapted_family G) {S : AnalyticLocalSection} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        Alg_102 ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    Alg_102 (G ℓ) S.y (∑ i, t i) :=
  (hR (reconstruction_field S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, effective_form_bound_mono hc bounded_sum_variables, bounded_of_variable_or_constant ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem sum_smul_derivation_apply_1 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem polynomial_size_bounds_mono_2 {S : AnalyticLocalSection} {g g' : ℕ} (h : g ≤ g') (hS : S.Pol_100 g) : S.Pol_100 g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => alg_111 h (hS.size.1 j),
    fun l => alg_111 h (hS.size.2.1 l), fun i => alg_111 h (hS.size.2.2 i)⟩

private theorem separated_basis_data_mono {S : AnalyticLocalSection} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (wed_100 : S.SeparatedBasisData g v) : S.SeparatedBasisData g' v :=
  ⟨wed_100.1, wed_100.2.1, fun a i => alg_111 h (wed_100.2.2 a i)⟩

private theorem linear_independent_of_dual_derivations (S : AnalyticLocalSection) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [sum_smul_derivation_apply_1, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem prime_height_estimate_of_polynomials : adapted_basis_of_log_derivative_data := by
  intro h_loc_15241 h_subset_119 _ G G' hL special_linear hDL S g n r' v f γ hS wed_100 hn h_loc_11747 hinv h_loc_14981 hsurj hinj
  classical
  have hG : Num_100 G := hL.1
  obtain ⟨hA, hR, -⟩ := special_linear
  set W := Submodule.span S.K (Set.range v) with h_loc_14994
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → Alg_102 (G^[i] g) S.y x → Alg_102 (G^[j] g) S.y x :=
    fun h hx => alg_111 (hG.iterate_le_size_add_mul h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.add_le_iterate_succ_of_le_iterate_2 i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, Alg_102 (G^[i] g) S.y a → Alg_102 (G^[i] g) S.y b →
      Alg_102 (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (reconstruction_field S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, Alg_102 (G^[i] g) S.y a → Alg_102 (G^[i] g) S.y b →
      Alg_102 (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (reconstruction_field S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, Alg_102 (G^[i] g) S.y a → Alg_102 (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (reconstruction_field S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, Alg_102 (G^[i] g) S.y a → Alg_102 (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (reconstruction_field S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, Alg_102 (G^[i] g) S.y a → Alg_102 (G^[i] g) S.y b →
      Alg_102 (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, Alg_102 (G^[i] g) S.y a → Alg_102 (G^[i] g) S.y b →
      Alg_102 (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, Alg_102 (G^[i] g) S.y (t j)) →
      Alg_102 (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact algebraic_size_sum hR hind t ht (by simpa using hcard hi hk)
  have h_loc_10518 : Alg_102 (G^[1] g) S.y 0 :=
    alg_111 (by have := hG.add_le_iterate_succ_of_le_iterate_2 1 g; omega) (zero_alg_of_size S.y)
  have two_le_parameter : Alg_102 (G^[2] g) S.y 1 := by
    have h := (hA (reconstruction_field S hind) _ _ _ h_loc_10518 h_loc_10518).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have h_loc_9934 : ∀ j i, Alg_102 (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact two_le_parameter
    · exact up (by norm_num) h_loc_10518
  have h_loc_17918 : S.SeparatedBasisData (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, linear_independent_of_dual_derivations S, h_loc_9934⟩
  have h_loc_18029 : ∀ i, S.Pol_100 (G^[i] g) := fun i => polynomial_size_bounds_mono_2 (hG.le_iterate_of_growth i g) hS
  have polynomial_span_condition_holds : S.SeparatedBasisData (G^[2] g) v := separated_basis_data_mono (hG.le_iterate_of_growth 2 g) wed_100
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => h_loc_15241 S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, hlo_110⟩ := hDL S g (Fin r') v hS wed_100
  obtain ⟨nu, u, h_arg_11362, h_arg_13994⟩ := hlo_110 Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_arg_13208
  have hV2 : S.SeparatedBasisData (G^[2] g) V := separated_basis_data_mono (hG.iterate_le_size_add_mul (i :=
      1) (by norm_num) le_rfl) h_arg_11362
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (h_loc_18029 2) hV2
  have h_mem_2477 : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (h_arg_13994 (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (h_mem_2477 j)
  have h_loc_19169 : ∀ j a, Alg_102 (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact h_loc_9934 j i) a
  obtain ⟨-, h_arg_12102, -, -⟩ := hDL S (G^[2] g) _ v (h_loc_18029 2) polynomial_span_condition_holds
  obtain ⟨-, h_arg_4923, -, -⟩ := hDL S (G^[2] g) _ S.D (h_loc_18029 2) h_loc_17918
  have hf2 : ∀ i, Alg_102 (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (h_loc_11747 i).1
  have h_loc_22332 : ∀ i, Alg_102 (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (h_loc_11747 i).2
  have hvf : ∀ a i, Alg_102 (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact h_arg_12102 a _ (hf2 i)
  have h_loc_24283 : ∀ a i, Alg_102 (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact h_arg_12102 a _ (h_loc_22332 i)
  have hDf : ∀ j i, Alg_102 (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact h_arg_4923 j _ (hf2 i)
  have h_loc_5300 : ∀ j i, Alg_102 (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact h_arg_4923 j _ (h_loc_22332 i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, Alg_102 (G^[3] g) S.y (d (f i)) →
      Alg_102 (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have h_loc_20514 : ∀ d : Derivation ℚ S.K S.K, (∀ i, Alg_102 (G^[3] g) S.y (d (f i))) →
      Alg_102 (G^[7] g) S.y (reflected_polynomial_derivation_bound f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (h_loc_22332 i)) (hq d i (h i))
  have h_loc_5852 : ∀ j a, Alg_102 (G^[9] g) S.y (alternating_log_derivation_pairing f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (h_loc_24283 a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (h_loc_5300 j i))
          (hq _ i (hvf a i)))
  obtain ⟨compact_domain_coordinate_bound, hBD⟩ : ∃ compact_domain_coordinate_bound : Fin S.s → Fin r' → S.K, ∀ j a,
      compact_domain_coordinate_bound j a = alternating_log_derivation_pairing f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_loc_16890, h_arg_8991⟩ : ∃ h_loc_16890 : Fin nu → Fin S.s → S.K, ∀ k j, h_loc_16890 k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨h_loc_5973, h_arg_14730⟩ : ∃ h_loc_5973 : Fin S.s → S.K, ∀ j, h_loc_5973 j = reflected_polynomial_derivation_bound f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_14376, h_arg_14425⟩ : ∃ h_arg_14376 : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      h_arg_14376 p j = compact_domain_coordinate_bound j p.1 * reflected_polynomial_derivation_bound f γ (v p.2) - compact_domain_coordinate_bound j p.2 * reflected_polynomial_derivation_bound f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have h_le_4083 : ∀ k j, Alg_102 (G^[12] g) S.y (h_loc_16890 k j) := fun k j => by
    rw [h_arg_8991]; exact up (by norm_num) (h_loc_19169 j _)
  have h_loc_11225 : ∀ j, Alg_102 (G^[12] g) S.y (h_loc_5973 j) := fun j => by
    rw [h_arg_14730]; exact up (by norm_num) (h_loc_20514 _ (hDf j))
  have h_le_3989 : ∀ p j, Alg_102 (G^[12] g) S.y (h_arg_14376 p j) := fun p j => by
    rw [h_arg_14425, hBD, hBD]
    exact sub' (mul' (h_loc_5852 j p.1) (up (by norm_num) (h_loc_20514 _ (hvf p.2))))
      (mul' (h_loc_5852 j p.2) (up (by norm_num) (h_loc_20514 _ (hvf p.1))))

  have h_loc_8909 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h_mem_24 : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((h_arg_13994 d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have h_mem_1344 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, h_loc_16890 k j * d (S.T j) = 0) := by
    intro d hd
    simp only [h_arg_8991]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_loc_8909 d hd, Fintype.sum_sum_type]
        simp [h_arg_13208, hc]
      have := Fintype.linearIndependent_iff.1 h_arg_11362.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_loc_8909 d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have h_loc_19921 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      reflected_polynomial_derivation_bound f γ d = ∑ j, h_loc_5973 j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← derivation_pairing_eq_1, map_sum]
    simp only [map_smul, derivation_pairing_eq_1, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_arg_14730, mul_comm]
  have h_loc_3373 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      derivation_bilinear_pairing f γ d (v a) = ∑ j, compact_domain_coordinate_bound j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, derivation_pairing_eq, hBD, mul_comm]
  have h_loc_15784 : ∀ c : Fin r' → S.K, reflected_polynomial_derivation_bound f γ (∑ a, c a • v a) = ∑ a, c a * reflected_polynomial_derivation_bound f γ (v a) :=
      fun c => by
    rw [← derivation_pairing_eq_1, map_sum]
    simp only [map_smul, derivation_pairing_eq_1, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := h_loc_14981
  obtain ⟨w₀, h_arg_265, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_loc_23886 : reflected_polynomial_derivation_bound f γ w₀ = 1 := by
    simp only [reflected_polynomial_derivation_bound, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, reflected_polynomial_derivation_bound f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 h_arg_265
    rw [← hc, h_loc_15784] at h_loc_23886
    simp [hcon] at h_loc_23886
  have h_loc_4585 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, h_arg_14376 (a, b) j * d (S.T j) =
        derivation_bilinear_pairing f γ d (v a) * reflected_polynomial_derivation_bound f γ (v b) - derivation_bilinear_pairing f γ d (v b) * reflected_polynomial_derivation_bound f γ (v a) :=
            by
    intro d hd a b
    rw [h_loc_3373 d hd a, h_loc_3373 d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_arg_14425]; ring
  have h_loc_1568 : ∀ d ∈ constrained_derivations W f γ, ((∀ x ∈ constrained_derivations W f γ, derivation_bilinear_pairing f γ d x = 0) ↔
      ∀ a b, derivation_bilinear_pairing f γ d (v a) * reflected_polynomial_derivation_bound f γ (v b) - derivation_bilinear_pairing f γ d (v b) *
          reflected_polynomial_derivation_bound f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : reflected_polynomial_derivation_bound f γ (v b) • v a - reflected_polynomial_derivation_bound f γ (v a) • v b ∈ constrained_derivations W f γ := by
        refine mem_derivation_kernel_iff.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← derivation_pairing_eq_1, map_sub, map_smul, map_smul, derivation_pairing_eq_1, derivation_pairing_eq_1,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := mem_derivation_kernel_iff.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [h_loc_15784] at hx0
      have key : reflected_polynomial_derivation_bound f γ (v a₀) * derivation_bilinear_pairing f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, reflected_polynomial_derivation_bound f γ (v a₀) * derivation_bilinear_pairing f γ d (c a • v a)
            = ∑ a, derivation_bilinear_pairing f γ d (v a₀) * (c a * reflected_polynomial_derivation_bound f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have h_iff_45 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ constrained_derivations W f γ ↔
      (∀ k, ∑ j, h_loc_16890 k j * d (S.T j) = 0) ∧ ∑ j, h_loc_5973 j * d (S.T j) = 0) := fun d hd => by
    rw [mem_derivation_kernel_iff, h_mem_1344 d hd, h_loc_19921 d hd]
  have field_algebra_condition_4 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f γ) (derivation_bilinear_pairing f γ) ↔ ((∀ k, ∑ j, h_loc_16890 k j * d (S.T j) = 0) ∧
        ∑ j, h_loc_5973 j * d (S.T j) = 0) ∧ ∀ p, ∑ j, h_arg_14376 p j * d (S.T j) = 0) := fun d hd => by
    rw [mem_radical_span_of_basic_open_cover, ← h_iff_45 d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [h_loc_4585 d hd]; exact (h_loc_1568 d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (h_loc_1568 d hH).2 fun a b => by rw [← h_loc_4585 d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, h_loc_15479⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (h_loc_18029 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, signed_trivariate_family, h_arg_10809, h_loc_13793⟩ := h_loc_15479 ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim h_loc_16890 fun _ => h_loc_5973) h_arg_14376)
    (by rintro ((k | _) | p) i; exacts [h_le_4083 k i, h_loc_11225 i, h_le_3989 p i]) (fun _ a => a.elim0)
  have h_subset_90 : Submodule.span S.K (Set.range signed_trivariate_family) = radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f γ) (derivation_bilinear_pairing f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) signed_trivariate_family) = Set.range signed_trivariate_family := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, h_loc_13793]
    constructor
    · rintro ⟨hd, h⟩
      exact (field_algebra_condition_4 d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have h_loc_17015 : ∀ x ∈ S.κ, d x = 0 := h_mem_24 d (mem_derivation_kernel_iff.1 (mem_radical_span_of_basic_open_cover.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (field_algebra_condition_4 d h_loc_17015).1 hd
      exact ⟨h_loc_17015, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have h_mem_55 : S.SeparatedBasisData (G^[13] g) signed_trivariate_family := by
    have hli : LinearIndependent S.K signed_trivariate_family := by
      have := (linearIndependent_sum.1 h_arg_10809.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.SeparatedBasisData (G (G^[12] g)) signed_trivariate_family := ⟨fun a => h_arg_10809.1 (.inr a), hli, fun a i =>
        h_arg_10809.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have h_mem_1676 : ∀ a, signed_trivariate_family a ∈ radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f γ) (derivation_bilinear_pairing f γ) := fun a =>
    h_subset_90 ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, h_arg_5159⟩ := hDL S (G^[13] g) _ signed_trivariate_family (h_loc_18029 13) h_mem_55
  obtain ⟨quadratic_terms_le_exp_bound, h, h_arg_5082, h_loc_21825⟩ := h_arg_5159 (Fin nu ⊕ Unit) (Sum.elim h_loc_16890 fun _ => h_loc_5973)
    (by rintro (k | _) i; exacts [up (by norm_num) (h_le_4083 k i), up (by norm_num) (h_loc_11225 i)])
    (by
      intro m a
      have := (h_iff_45 (signed_trivariate_family a) (h_mem_55.1 a)).1 (mem_radical_span_of_basic_open_cover.1 (h_mem_1676 a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have h_loc_18966 : Submodule.span S.K (Set.range (Sum.elim signed_trivariate_family h)) = constrained_derivations W f γ := by
    ext d
    rw [h_loc_21825]
    constructor
    · rintro ⟨hd, hm⟩
      exact (h_iff_45 d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have h_loc_17015 := h_mem_24 d (mem_derivation_kernel_iff.1 hd).1
      obtain ⟨h1, h2⟩ := (h_iff_45 d h_loc_17015).1 hd
      exact ⟨h_loc_17015, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.SeparatedBasisData (G^[14] g) (Sum.elim signed_trivariate_family h) := by
    rwa [hsucc] at h_arg_5082
  have h_mem_123 : ∀ x, Sum.elim signed_trivariate_family h x ∈ constrained_derivations W f γ := fun x =>
      h_loc_18966 ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, h_arg_13907⟩ := hDL S (G^[14] g) _ (Sum.elim signed_trivariate_family h) (h_loc_18029 14) hF0
  obtain ⟨ne, e, h_arg_5005, h_arg_3011⟩ := h_arg_13907 (Fin nu) h_loc_16890 (fun k i => up (by norm_num) (h_le_4083 k i))
    (fun k x => (h_mem_1344 _ (hF0.1 x)).1 (mem_derivation_kernel_iff.1 (h_mem_123 x)).1 k)
  have h_loc_15165 : Submodule.span S.K (Set.range (Sum.elim (Sum.elim signed_trivariate_family h) e)) = W := by
    ext d
    rw [h_arg_3011]
    exact ⟨fun ⟨hd, hm⟩ => (h_mem_1344 d hd).2 hm, fun hd => ⟨h_mem_24 d hd, (h_mem_1344 d (h_mem_24 d hd)).1 hd⟩⟩
  have h_loc_19820 : Disjoint (constrained_derivations W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 h_arg_5005.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, h_loc_18966] at this
  have h_linIndep_16 : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 h_arg_5005.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have h_le_6316 : ∀ k, e k ∈ W := fun k => h_loc_15165 ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := derivation_functional f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ constrained_derivations W f γ :=
        mem_derivation_kernel_iff.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (h_le_6316 k), by
          rw [← derivation_pairing_eq_1]; exact ht⟩
      have h_loc_11548 : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 h_linIndep_16 t
          (Submodule.disjoint_def.1 h_loc_19820 _ hmem h_loc_11548))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have h_ne_zero_207 : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim signed_trivariate_family h) e) = Set.range (Sum.elim signed_trivariate_family h) := by
      rw [Set.Sum.elim_range (Sum.elim signed_trivariate_family h) e]
      simp
    have h_mem_1442 : w₀ ∈ constrained_derivations W f γ := by
      rw [← h_loc_18966, ← hr, h_loc_15165]
      exact h_arg_265
    rw [(mem_derivation_kernel_iff.1 h_mem_1442).2] at h_loc_23886
    exact zero_ne_one h_loc_23886
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin quadratic_terms_le_exp_bound) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim signed_trivariate_family h) fun _ => e 0
  have h_loc_7852 : b = Sum.elim (Sum.elim signed_trivariate_family h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have h_loc_6245 : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin quadratic_terms_le_exp_bound) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have h_loc_20294 : S.SeparatedBasisData (G^[15] g) b := by
    have : S.SeparatedBasisData (G (G^[14] g)) b := by
      rw [h_loc_7852]
      exact ⟨fun x => h_arg_5005.1 _, h_arg_5005.2.1.comp _ h_loc_6245, fun x i => h_arg_5005.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim signed_trivariate_family h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, h_arg_11313⟩ := constrained_pairing_rank hi₀ hsurj hinj
  have h_loc_15655 : Submodule.span S.K (Set.range h) ≤ constrained_derivations W f γ :=
    h_loc_18966 ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, h_arg_676⟩ := finite_dimensional_constrained_rank_le hi₀ hinj h_loc_15655
  have h_linIndep_67 : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 h_arg_5082.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← h_subset_90, finrank_span_eq_card h_mem_55.2.1, Fintype.card_fin, Fintype.card_fin] at h_arg_11313
  rw [finrank_span_eq_card h_linIndep_67, Fintype.card_fin, Fintype.card_fin] at h_arg_676
  have h_loc_5407 : Disjoint (radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f γ) (derivation_bilinear_pairing f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 h_arg_5082.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, h_subset_90] at this
  have h_le_4137 : constrained_derivations W f γ ≤
      radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f γ) (derivation_bilinear_pairing f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← h_loc_18966, Set.Sum.elim_range, Submodule.span_union, h_subset_90] at hx
    exact hx
  have he0 : reflected_polynomial_derivation_bound f γ (e 0) ≠ 0 := fun h0 =>
    h_linIndep_16.ne_zero 0 (Submodule.disjoint_def.1 h_loc_19820 _ (mem_derivation_kernel_iff.2 ⟨h_le_6316 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, quadratic_terms_le_exp_bound, b, h_arg_11313, h_arg_676, separated_basis_data_mono ?_ h_loc_20294, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.iterate_le_size_add_mul (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, h_loc_15165]
  · show derivation_subspace_condition (Submodule.span S.K (Set.range signed_trivariate_family))
    rw [h_subset_90]
    exact constrained_pairing_ideal h_subset_119 hinv
  · intro x
    exact (mem_derivation_kernel_iff.1 (h_mem_123 x)).2
  · intro a x
    exact (derivation_bracket_eq_pairing h_subset_119 (mem_radical_span_of_basic_open_cover.1 (h_mem_1676 a)).1 (h_mem_123 x)).trans
      ((mem_radical_span_of_basic_open_cover.1 (h_mem_1676 a)).2 _ (h_mem_123 x))
  · exact derivation_complement_of_bracket h_subset_119 h_loc_15655 h_loc_5407 h_le_4137 h_linIndep_67 rfl

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
