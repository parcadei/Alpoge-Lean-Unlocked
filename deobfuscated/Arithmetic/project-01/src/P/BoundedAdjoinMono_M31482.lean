import P.CharacteristicPhaseAction_M55994

noncomputable section
namespace w_arith.FixedDegree_1.WittEvaluationSpaces
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation polynomial_elimination_condition_70)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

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

theorem witt_evaluation_submodule_le_of_substitution (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, bounded_adjoin_representation p K n w c (y l)) (k : ℝ) : witt_evaluation_submodule p K n y k ≤ witt_evaluation_submodule p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem boa_100 (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c' a := fun j hj =>
  witt_evaluation_submodule_mono hL w (by gcongr) (ha j hj)

theorem bounded_adjoin_int_cast (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    bounded_adjoin_representation p K n w c (z : WittVector p S) :=
  boa_100 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem bounded_adjoin_zero (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) : bounded_adjoin_representation p K n w c (0 : WittVector p S) := by
  simpa using bounded_adjoin_int_cast (K := K) hL w c 0

theorem bounded_adjoin_one (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) : bounded_adjoin_representation p K n w c (1 : WittVector p S) := by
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
    {f : ι → WittVector p S} (h : ∀ i ∈ s, bounded_adjoin_representation p K n w c (f i)) : bounded_adjoin_representation p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_zero hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bounded_adjoin_representation_add hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bounded_adjoin_prod (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, bounded_adjoin_representation p K n w (c i) (f i)) :
    bounded_adjoin_representation p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_one hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact bounded_adjoin_representation_mul hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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

theorem bounded_adjoin_det (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, bounded_adjoin_representation p K n w c (M i j)) :
    bounded_adjoin_representation p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine bounded_adjoin_sum hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := bounded_adjoin_representation_mul hL w (bounded_adjoin_int_cast (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (finset_prod_bound hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem bounded_adjoin_matrix_entry (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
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

theorem coeff_zero_pow_mem_witt_submodule (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ witt_evaluation_submodule p K n w k := by
  simpa using pow_mem_witt_evaluation_submodule_1 hL w (coeff_zero_mem_witt_evaluation_submodule hL w hn l) k

theorem constant_coeff_mul_eq_one {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem witt_expression_bound_mul (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : witt_expression_bound p m K w c a) (hb : witt_expression_bound p m K w c' b) : witt_expression_bound p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', idempotent_1, ha'⟩ := ha
  obtain ⟨hb, b', h_ne_zero_1195, hb'⟩ := hb
  exact ⟨bounded_adjoin_representation_mul hL w ha hb, a' * b', by rw [mul_mul_mul_comm, idempotent_1, h_ne_zero_1195, one_mul], bounded_adjoin_representation_mul hL w ha' hb'⟩

theorem witt_expression_bound_pow (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : witt_expression_bound p m K w c a) (k : ℕ) : witt_expression_bound p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', idempotent_1, ha'⟩ := ha
  exact ⟨bounded_adjoin_representation_pow hL w ha k, a' ^ k, by rw [← mul_pow, idempotent_1, one_pow], bounded_adjoin_representation_pow hL w ha' k⟩

theorem witt_expression_bound_mono (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : witt_expression_bound p m K w c a) : witt_expression_bound p m K w c' a := by
  obtain ⟨ha, a', idempotent_1, ha'⟩ := ha
  exact ⟨boa_100 hL w (by exact_mod_cast h) ha, a', idempotent_1, boa_100 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem is_unit_coeff_zero_of_witt_expression_bound {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : witt_expression_bound p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', idempotent_1, -⟩ := ha
  have h := constant_coeff_mul_eq_one idempotent_1
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem bounded_adjoin_matrix_mul (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, bounded_adjoin_representation p K n w c (A i k))
    (hB : ∀ k j, bounded_adjoin_representation p K n w c' (B k j)) (i : ι) (j : μ) : bounded_adjoin_representation p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact bounded_adjoin_sum hL w _ fun k _ => bounded_adjoin_representation_mul hL w (hA i k) (hB k j)

theorem exists_matrix_of_bounded_witt_det (hL : polynomial_elimination_condition_70) {m : ℕ} (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, bounded_adjoin_representation p K (m + 1) w c (M i j))
    (hd : witt_expression_bound p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, bounded_adjoin_representation p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', h_diff_20, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h_diff_20, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h_diff_20, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact bounded_adjoin_representation_mul hL w hd' (bounded_adjoin_matrix_entry hL w M h i j)

end w_arith.FixedDegree_1.WittEvaluationSpaces
