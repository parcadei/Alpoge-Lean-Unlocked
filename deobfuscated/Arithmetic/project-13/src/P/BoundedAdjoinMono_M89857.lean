import P.ValuativeRankOneBounds_M81933
import P.ExistsChartForParameterFiber_M12801

noncomputable section
namespace w_arith.FixedDegree_1.WittEvaluationSpaces
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation polynomial_elimination_condition_70)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem witt_evaluation_submodule_mono (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    witt_evaluation_submodule p K n w k ≤ witt_evaluation_submodule p K n w k' :=
  (hL p K n η S w).1 h

theorem mul_mem_witt_evaluation_submodule (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ witt_evaluation_submodule p K n w a) (hz : z ∈ witt_evaluation_submodule p K n w b) : y * z ∈ witt_evaluation_submodule p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem pow_mem_witt_evaluation_submodule_1 (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ witt_evaluation_submodule p K n w a) : ∀ k : ℕ, y ^ k ∈ witt_evaluation_submodule p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact mul_mem_witt_evaluation_submodule hL w (pow_mem_witt_evaluation_submodule_1 hL w hy k) hy

theorem witt_evaluation_submodule_le_of_substitution (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, bounded_adjoin_representation p K n w c (y l)) (k : ℝ) : witt_evaluation_submodule p K n y k ≤
        witt_evaluation_submodule p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem boa_100 (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c' a := fun j hj =>
  witt_evaluation_submodule_mono hL w (by gcongr) (ha j hj)

theorem bounded_adjoin_int_cast (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    bounded_adjoin_representation p K n w c (z : WittVector p S) :=
  boa_100 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem bounded_adjoin_zero (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) :
    bounded_adjoin_representation p K n w c (0 : WittVector p S) := by
  simpa using bounded_adjoin_int_cast (K := K) hL w c 0

theorem bounded_adjoin_one (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) :
    bounded_adjoin_representation p K n w c (1 : WittVector p S) := by
  simpa using bounded_adjoin_int_cast (K := K) hL w c 1

theorem bounded_adjoin_coordinate (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (l : η) : bounded_adjoin_representation p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem bounded_adjoin_representation_add (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) (hb : bounded_adjoin_representation p K n w c b) : bounded_adjoin_representation p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem bounded_adjoin_neg (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem bounded_adjoin_sub (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) (hb : bounded_adjoin_representation p K n w c b) : bounded_adjoin_representation p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact bounded_adjoin_representation_add hL w ha (bounded_adjoin_neg hL w hb)

theorem bounded_adjoin_representation_mul (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) (hb : bounded_adjoin_representation p K n w c' b) : bounded_adjoin_representation p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem bounded_adjoin_sum (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, bounded_adjoin_representation p K n w c (f i)) :
        bounded_adjoin_representation p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_zero hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bounded_adjoin_representation_add hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bounded_adjoin_prod (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, bounded_adjoin_representation p K n w (c i) (f i)) :
    bounded_adjoin_representation p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_one hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact bounded_adjoin_representation_mul hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem finset_prod_bound (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, bounded_adjoin_representation p K n w c (f i)) :
    bounded_adjoin_representation p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact bounded_adjoin_prod hL w s h

theorem bounded_adjoin_representation_pow (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : ∀ k : ℕ, bounded_adjoin_representation p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using bounded_adjoin_one hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact bounded_adjoin_representation_mul hL w (bounded_adjoin_representation_pow hL w ha k) ha

theorem bounded_adjoin_det (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, bounded_adjoin_representation p K n w c (M i j)) :
    bounded_adjoin_representation p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine bounded_adjoin_sum hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := bounded_adjoin_representation_mul hL w (bounded_adjoin_int_cast (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (finset_prod_bound hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem bounded_adjoin_matrix_entry (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, bounded_adjoin_representation p K n w c (M i j)) (i j : ι) :
    bounded_adjoin_representation p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine bounded_adjoin_det hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact bounded_adjoin_one hL w c
    · exact bounded_adjoin_zero hL w c
  · exact h a b

omit [CharP K p] in
theorem bounded_adjoin_teichmuller {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeff_zero_mem_witt_evaluation_submodule (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ witt_evaluation_submodule p K n w 1 := by
  refine witt_evaluation_submodule_mono hL w ?_ (bounded_adjoin_coordinate hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeff_zero_pow_mem_witt_submodule (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ witt_evaluation_submodule p K n w k := by
  simpa using pow_mem_witt_evaluation_submodule_1 hL w (coeff_zero_mem_witt_evaluation_submodule hL w hn l) k

theorem constant_coeff_mul_eq_one {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem witt_expression_bound_mul (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : witt_expression_bound p m K w c a) (hb : witt_expression_bound p m K w c' b) :
        witt_expression_bound p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', idempotent_1, ha'⟩ := ha
  obtain ⟨hb, b', h_ne_zero_1195, hb'⟩ := hb
  exact ⟨bounded_adjoin_representation_mul hL w ha hb, a' * b', by rw [mul_mul_mul_comm, idempotent_1, h_ne_zero_1195, one_mul],
      bounded_adjoin_representation_mul hL w ha' hb'⟩

theorem witt_expression_bound_pow (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : witt_expression_bound p m K w c a) (k : ℕ) : witt_expression_bound p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', idempotent_1, ha'⟩ := ha
  exact ⟨bounded_adjoin_representation_pow hL w ha k, a' ^ k, by rw [← mul_pow, idempotent_1, one_pow], bounded_adjoin_representation_pow hL w ha' k⟩

theorem witt_expression_bound_mono (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : witt_expression_bound p m K w c a) : witt_expression_bound p m K w c' a := by
  obtain ⟨ha, a', idempotent_1, ha'⟩ := ha
  exact ⟨boa_100 hL w (by exact_mod_cast h) ha, a', idempotent_1,
      boa_100 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem is_unit_coeff_zero_of_witt_expression_bound {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : witt_expression_bound p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', idempotent_1, -⟩ := ha
  have h := constant_coeff_mul_eq_one idempotent_1
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem bounded_adjoin_matrix_mul (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, bounded_adjoin_representation p K n w c (A i k))
    (hB : ∀ k j, bounded_adjoin_representation p K n w c' (B k j)) (i : ι) (j : μ) :
        bounded_adjoin_representation p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact bounded_adjoin_sum hL w _ fun k _ => bounded_adjoin_representation_mul hL w (hA i k) (hB k j)

theorem exists_matrix_of_bounded_witt_det (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, bounded_adjoin_representation p K (m + 1) w c (M i j))
    (hd : witt_expression_bound p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, bounded_adjoin_representation p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', h_diff_20, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h_diff_20, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h_diff_20, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact bounded_adjoin_representation_mul hL w hd' (bounded_adjoin_matrix_entry hL w M h i j)

end w_arith.FixedDegree_1.WittEvaluationSpaces

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation polynomial_elimination_condition_70)
open w_arith.FixedDegree_1.WittEvaluationSpaces

namespace polynomial_parameter_transfer

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem witt_expression_bound_prod {ι : Type} [Fintype ι] (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, witt_expression_bound p m K w c (f i)) :
    witt_expression_bound p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact finset_prod_bound hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact finset_prod_bound hL w Finset.univ fun i _ => hf' i

theorem exists_bounded_witt_matrix {N : ℕ} (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, bounded_adjoin_representation p K (m + 1) w c (a i k)) (hd : ∀ i, witt_expression_bound p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, bounded_adjoin_representation p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have dif_105 : witt_expression_bound p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := witt_expression_bound_prod hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := exists_matrix_of_bounded_witt_det hL w a h dif_105
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem pole_degree_le_of_mem {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end polynomial_parameter_transfer

open polynomial_parameter_transfer in
theorem transfer_polynomial_parameters : polynomial_parameter_transfer := by
  intro hL lin trace_mul_nilpotent_eq_zero p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI exists_weighted_homogeneous_monic_relation
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.deg_101
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_loc_15316⟩ := hC.val_111
  obtain ⟨-, -, h_loc_7991⟩ := h_loc_15316 f
  obtain ⟨-, house_zero_2, hfr, -⟩ := h_loc_7991 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨wed_100, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_loc_123 : witt_expression_bound p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', wed_100⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, bounded_adjoin_representation p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hlo_136 : ∀ i k, bounded_adjoin_representation p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact boa_100 hL w (by exact_mod_cast Nat.add_le_add_left
                                 (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (bounded_adjoin_representation_mul hL w (hb (i, k)) (bounded_adjoin_representation_pow hL w hv' (P.σ j k)))
  have hdiag : ∀ i, witt_expression_bound p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact witt_expression_bound_mono hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (witt_expression_bound_mul hL w ((hU j).2 f i) (witt_expression_bound_pow hL w h_loc_123 (P.σ j i)))
  have h_loc_16003 : a.BlockTriangular id := fun i k hki => by
    rw [ha, house_zero_2 (i, k) hki, zero_mul]
  obtain ⟨M, haM, h_loc_6215, hM⟩ := exists_bounded_witt_matrix hL w a h_loc_16003 hlo_136 hdiag
  have h_loc_8438 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.indexed_block_matrix z j = P.exists_chart_for_parameter_fiber z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [SplitIndexSystem.indexed_block_matrix, SplitIndexSystem.exists_chart_for_parameter_fiber, Matrix.mul_apply, ha]
    calc z.x l * P.valuation_comparison_of_linear_forms z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k) := by
          linear_combination (-(z.x l * P.valuation_comparison_of_linear_forms z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.valuation_comparison_of_linear_forms z j l k * h_loc_8438 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have h_loc_84 : P.exists_chart_for_parameter_fiber z j f = P.indexed_block_matrix z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := trace_mul_nilpotent_eq_zero hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.indexed_block_matrix z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => h_loc_6215 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 exists_weighted_homogeneous_monic_relation)
  rw [h_loc_84]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (witt_evaluation_submodule_mono hL w ?_) key
  exact_mod_cast pole_degree_le_of_mem (s := s) (r := r) (by omega) (by omega)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace witt_coefficient_submodule_membership

theorem sum_coordinate_weights_eq_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) b := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem weight_le_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : RelationTerm (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem prod_pow_mem_indexed_ideal {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have ten_101 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact hmul _ _ _ _ (ten_101 v (b v)) ih

end witt_coefficient_submodule_membership

open witt_coefficient_submodule_membership in
theorem augment_matrix : witt_coefficient_submodule_membership := by
  intro special_linear h_loc_6968 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_loc_6968 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := special_linear p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : RelationTerm (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have exi_115 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [exi_115, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases h_loc_9509 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, wed_100, hi, hk⟩ := h_loc_9509
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero wed_100 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp wed_100]
    simp [hz]
  push Not at h_loc_9509
  obtain ⟨height_bihomogeneous_le, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have house_zero_2 : ∀ i k, i ∉ A → k ∈ A → exists_ring_maps_with_nilpotent_images p b (i, k) = 0 := by
    intro i k hi hk
    simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v wed_100 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (h_loc_9509 v wed_100 (h ▸ hi))
    · simp
  have h_le_6269 : Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : RelationTerm (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_coordinate_weights_eq_weight, ← sum_coordinate_weights_eq_weight, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_loc_17559 := weight_le_index (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← height_bihomogeneous_le i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => house_zero_2 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have height_bound_prod := prod_pow_mem_indexed_ideal (witt_evaluation_submodule p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ height_bound_prod
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end w_arith.FixedDegree_1

end
