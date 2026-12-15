import P.AnalyticLocalSection_M40789

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith MvPolynomial w_arith.V NumberFieldPolynomials_7.FiltrationBreakpoints w_arith.V.EffectiveForm_1

namespace trace_bound_reduction

section Algebra
variable {γ ι S : Type} [CommRing S]

lemma eval_eq_eval_subst (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c x P = eval x (MultivariateArithmetic.exponential_integrability_inequality.subst c P) := by
  simp only [MultivariateArithmetic.exponential_integrability_inequality.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_sum_vars]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [eval_sum_vars]

lemma eval_pderiv_substitution (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c x (pderiv (Sum.inr l) P) = eval x (pderiv l (MultivariateArithmetic.exponential_integrability_inequality.subst c
        P)) := by
  simp only [MultivariateArithmetic.exponential_integrability_inequality.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_sum_vars]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := eval_eq_eval_subst c x p
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [eval_sum_vars]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [eval_sum_vars]
      · simp [eval_sum_vars, h]

lemma card_support_le_of_homogeneous {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases wed_100 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) wed_100
      · simp [Finsupp.notMem_support_iff.mp wed_100]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

lemma coeff_sum_monomials_le_card {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support,
        ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have eva_108 : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := eva_108
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev polynomial_support_sigma := Σ i : Fin r, (ρ i).support

def tangent_finrank_eq_trdeg_of_adjoin_eq_top (i : Fin r) : MvPolynomial (polynomial_support_sigma ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr
      (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)

def exists_sum_mul_of_mem_gen (k : polynomial_support_sigma ρ) : ℚ := (ρ k.1).coeff k.2

def binary_witt_polynomials : PointedFieldExtension (Fin s) r where
  γ := polynomial_support_sigma ρ
  c := exists_sum_mul_of_mem_gen ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ

lemma subst_tangent_eq_map (i : Fin r) :
    MultivariateArithmetic.exponential_integrability_inequality.subst (exists_sum_mul_of_mem_gen ρ) (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i) = map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top, MultivariateArithmetic.exponential_integrability_inequality.subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [exists_sum_mul_of_mem_gen, Finsupp.prod]

lemma binary_witt_eval (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    eval_sum_vars (binary_witt_polynomials ρ).c x ((binary_witt_polynomials ρ).ρ i) = aeval x (ρ i) := by
  show eval_sum_vars (exists_sum_mul_of_mem_gen ρ) x (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i) = _
  rw [eval_eq_eval_subst, subst_tangent_eq_map, eval_map, aeval_def, algebraMap_int_eq]

lemma aeval_pderiv_binary_witt_right (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    eval_sum_vars (binary_witt_polynomials ρ).c x (pderiv (Sum.inr l) ((binary_witt_polynomials ρ).ρ i)) = aeval x (pderiv l (ρ i)) :=
        by
  show eval_sum_vars (exists_sum_mul_of_mem_gen ρ) x (pderiv (Sum.inr l) (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i)) = _
  rw [eval_pderiv_substitution, subst_tangent_eq_map, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]

lemma binary_witt_jacobian_eval (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (complement_jacobian
        fun i => MultivariateArithmetic.exponential_integrability_inequality.subst (binary_witt_polynomials ρ).c ((binary_witt_polynomials ρ).ρ i)) =
            aeval x (complement_jacobian ρ) := by
  show aeval x (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst (exists_sum_mul_of_mem_gen ρ) (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i)) = _
  simp_rw [subst_tangent_eq_map]
  have h : complement_jacobian (fun i => map (Int.castRingHom ℚ) (ρ i)) =
      map (Int.castRingHom ℚ) (complement_jacobian ρ) := by
    unfold complement_jacobian
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]

lemma coefficient_product_eq_indicator_mul (k : polynomial_support_sigma ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (polynomial_support_sigma ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

lemma sum_abs_tangent_coeff_le (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i).support, ((tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr)
            (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => coefficient_product_eq_indicator_mul ρ _ _
    rw [h]
    exact (coeff_sum_monomials_le_card _ _).trans (Finset.card_attach).le

end Locus

section Growth

lemma self_le_tower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma tower_monotone {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma double_exp_succ (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma add_le_double_exp_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [double_exp_succ]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma tower_mul {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [double_exp_succ]
  exact Nat.mul_le_mul hx hy

lemma pow_le_double_exponential {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma action_bound_le (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := add_le_double_exp_succ le_rfl (one L)
  have h_loc_18421 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := pow_le_double_exponential hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (self_le_tower K).trans (tower_monotone (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := tower_mul hK h_loc_18421
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (tower_monotone (by omega))
  have hg := (add_le_double_exp_succ h1 h2).trans (tower_monotone (p := L + 1 + K + 1 + 1) (q := L + K + l + 3)
      (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (tower_monotone (by omega))
  have h_le_4758 := add_le_double_exp_succ ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (self_le_tower 2).trans (tower_monotone (by omega))
  exact add_le_double_exp_succ h_le_4758 htwo

lemma iterate_le_size_add_mul (h_le_3110 : siegel_generator_iteration_bounds) (l g Z : ℕ) (int_109 : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (power_growth_bound (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((h_le_3110 _).2.1 _ g).trans (pow_le_double_exponential int_109 ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma uni_113 (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ polynomial_degree_bound_3 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : polynomial_degree_bound_3 K k L = 10 ^ 12 * P := by rw [polynomial_degree_bound_3, hP]; ring
  rw [hN]
  norm_num
  omega

lemma height_le_of_sum_bounds (m E s K g D B : ℕ) (hE : 1 ≤ E) (h_loc_2252 : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have double_block_equiv_1 : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left double_block_equiv_1 s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have h_mem_12 : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul h_loc_2252 (hD.trans h_loc_2252)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) h_mem_12
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad

lemma dyadic_arithmetic_bound (K k L : ℕ) (h_le_3510 : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 *
      (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have valuation_condition_of_analytic_hypotheses : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤
      100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h_le_3510) valuation_condition_of_analytic_hypotheses) hy
  have h_loc_18716 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section analytic_image_condition_3
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

lemma bivariate_total_degree_map_le {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma height_int_cast_le_log (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : AbcStatement_1.ht (n : ℚ) ≤
    Real.log B := by
  rw [AbcStatement_1.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    Rat.num_intCast, Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)

lemma polynomial_family_card_bound {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (polynomial_support_sigma ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (card_support_le_of_homogeneous _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)

lemma prime_parameter_growth_bound {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, IntegralPolynomialModel.projective_point_field_condition X D (ρ i)) :
    (binary_witt_polynomials ρ).height_1 ≤ 1 + Fintype.card (polynomial_support_sigma ρ) * (D * Real.log X) := by
  show 1 + ∑ k : polynomial_support_sigma ρ, AbcStatement_1.ht (exists_sum_mul_of_mem_gen ρ k) ≤ _
  have h : ∀ k : polynomial_support_sigma ρ, AbcStatement_1.ht (exists_sum_mul_of_mem_gen ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := height_int_cast_le_log ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma binary_witt_size_bounds {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (binary_witt_polynomials ρ).Pol_100 (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(polynomial_family_card_bound ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show Bounded_1 _ (0 : MvPolynomial (polynomial_support_sigma ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show Bounded_1 _ (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i)
    obtain ⟨h1, h2⟩ := sum_abs_tangent_coeff_le ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (card_support_le_of_homogeneous _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))

lemma binary_witt_etale_solution (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (house_zero_2 : ∀ i, aeval x (ρ i) = 0) (h_loc_2086 : aeval x (complement_jacobian ρ) ≠ 0) (htan : HomogeneousOppositeMap ρ x V) :
    (binary_witt_polynomials ρ).EtaleSolution x V V where
  ne_zero := hx
  zero i := by rw [binary_witt_eval]; exact house_zero_2 i
  jacobian_ne_zero := by rw [binary_witt_jacobian_eval]; exact h_loc_2086
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v wed_100 _ => funext fun l => wed_100 l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold PointedFieldExtension.augmented_coordinate_pair_condition
    intro i
    simp only [aeval_pderiv_binary_witt_right]
    exact htan.2 a i
  exists_log_in_span a j := htan.1 a j
  sequence_conditions a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold PointedFieldExtension.augmented_coordinate_pair_condition
    intro i
    simp only [aeval_pderiv_binary_witt_right]
    exact htan.2 a i

lemma binary_witt_solution_condition (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (htan : HomogeneousOppositeMap ρ x V)
    (g : ℕ) : (binary_witt_polynomials ρ).matrix_vector_height_condition x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b =>
      b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ =>
      ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero

end analytic_image_condition_3

end trace_bound_reduction

open trace_bound_reduction in
theorem trace_bound_reduction_holds : trace_bound_reduction := by
  intro h_le_3110 hint hgate K k L m hk h_le_3510 s r X ρ x V J hs hr hK hX hρ h_loc_2086 hx htan blo_104 hsum h_loc_4271
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (power_growth_bound (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : arithmetic_polynomial_bound_3 (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have h_loc_2252 : g ≤ G g := by
    have local_valuation_transfer_of_variable_family : id ≤ power_growth_bound (2 ^ (l + 1)) := fun b => by
      show b ≤ power_growth_bound _ b
      unfold power_growth_bound
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2))
          (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family _ g
  have h_le_4664 : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact iterate_le_size_add_mul h_le_3110 l g _ (hg ▸ action_bound_le L K l)
  have h_loc_14161 : W + 2 ≤ polynomial_degree_bound_3 K k L := by
    subst hl hW
    exact uni_113 K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_loc_2252 h_le_4664
  have h_loc_2606 : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have number_field_polynomial_4 : 1 ≤ E := Nat.one_le_two_pow.trans (h_loc_2606.trans h_loc_2252)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ polynomial_degree_bound_3 K k L := by
    have double_block_equiv_1 : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact tower_mul h_le_4664 h_le_4664
    have h_loc_1336 : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (self_le_tower _).trans (tower_monotone hKW)
    exact (tower_mul h_loc_1336 double_block_equiv_1).trans (tower_monotone (by omega))
  have log_height_nat_cast_le_finrank_mul := height_le_of_sum_bounds m E s K g (2 ^ 2 ^ L) _ number_field_polynomial_4 h_loc_2252 h_loc_2606 (by omega) hB
  have h_loc_5194 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hle_124 : 0 ≤ Real.log X := by linarith
  have adj_101 : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ polynomial_degree_bound_3 K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) hle_124
  have h_loc_16021 : 0 ≤ J := adj_101.trans blo_104
  have h_le_2133 : (binary_witt_polynomials ρ).height_1 + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := prime_parameter_growth_bound ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (polynomial_support_sigma ρ) : ℝ) ≤ g := by
      exact_mod_cast (polynomial_family_card_bound ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) hle_124
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have h_mem_999 : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((binary_witt_polynomials ρ).height_1 + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((binary_witt_polynomials ρ).height_1 + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E *
            (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by
        push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ polynomial_degree_bound_3 K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr log_height_nat_cast_le_finrank_mul) hle_124
      _ ≤ J := blo_104
  have hrel : tuple_height_bound_1 E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (binary_witt_polynomials ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g
        (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (MultivariateArithmetic.exponential_integrability_inequality.subst (trace_bound_reduction.exists_sum_mul_of_mem_gen ρ) (tangent_finrank_eq_trdeg_of_adjoin_eq_top ρ i)).totalDegree ≤ _
        rw [subst_tangent_eq_map]
        exact (bivariate_total_degree_map_le _ _).trans (hD i))
      (by rw [hl]; exact dyadic_arithmetic_bound K k L h_le_3510) hl.symm.le le_rfl (hg ▸ binary_witt_size_bounds ρ hr hD hK)
      (binary_witt_etale_solution ρ x V hx (fun i => (hρ i).2) h_loc_2086 htan) (binary_witt_solution_condition ρ x V htan g)
      (by rw [← hE]; exact h_mem_999) hsum h_loc_4271
    rw [← hE] at h
    exact h
  obtain ⟨H, h_ne_zero_173, ⟨exists_weighted_homogeneous_monic_relation, h_loc_16179⟩, exi_115⟩ := hint s E m J (fun i => x (.inl i)) h_loc_16021 hrel
  have hκ : E ≤ 2 ^ 2 ^ polynomial_degree_bound_3 K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, h_ne_zero_173, ⟨exists_weighted_homogeneous_monic_relation.trans hκ, h_loc_16179⟩, exi_115⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
