module
public import P.NumberFieldPolynomialCondition_M04412
public import P.Jump_M35996
public import P.WittEvaluationSubmoduleLaws_M67324
public import P.PolynomialParametrizationConditionHold_M24940
public import P.WittEvaluationSubmoduleMono_M41555

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial w_arith.V.SeparatingFormFamily

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem boa_100 (hL : polynomial_elimination_condition_70) {c c' : ℝ} {a : WittVector p S} (h : bounded_adjoin_representation p K n x c a)
    (hc : c ≤ c') : bounded_adjoin_representation p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem bounded_adjoin_representation_mono (hL : polynomial_elimination_condition_70) {c c' : ℕ} {a : WittVector p S} (h : bounded_adjoin_representation p K n x c a)
    (hc : c ≤ c') : bounded_adjoin_representation p K n x c' a :=
  boa_100 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem bounded_adjoin_zero (c : ℝ) : bounded_adjoin_representation p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem bounded_adjoin_generator (hL : polynomial_elimination_condition_70) (l : η) : bounded_adjoin_representation p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem bounded_adjoin_int_cast_1 (hL : polynomial_elimination_condition_70) (c : ℕ) (m : ℤ) : bounded_adjoin_representation p K n x c (m : WittVector p S) :=
  boa_100 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem bounded_adjoin_representation_add (hL : polynomial_elimination_condition_70) {c : ℕ} {a b : WittVector p S} (ha : bounded_adjoin_representation p K n x c a)
    (hb : bounded_adjoin_representation p K n x c b) : bounded_adjoin_representation p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem bounded_adjoin_neg (hL : polynomial_elimination_condition_70) {c : ℕ} {a : WittVector p S} (ha : bounded_adjoin_representation p K n x c a) :
    bounded_adjoin_representation p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem bounded_adjoin_representation_mul (hL : polynomial_elimination_condition_70) {c c' : ℕ} {a b : WittVector p S} (ha : bounded_adjoin_representation p K n x c a)
    (hb : bounded_adjoin_representation p K n x c' b) : bounded_adjoin_representation p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem bounded_adjoin_sum (hL : polynomial_elimination_condition_70) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, bounded_adjoin_representation p K n x c (f i)) : bounded_adjoin_representation p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (bounded_adjoin_representation p K n x c) (fun _ _ => bounded_adjoin_representation_add hL) (bounded_adjoin_zero _) h

private theorem bounded_adjoin_representation_pow (hL : polynomial_elimination_condition_70) {c : ℕ} {a : WittVector p S} (ha : bounded_adjoin_representation p K n x c a) (m : ℕ) :
    bounded_adjoin_representation p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using bounded_adjoin_int_cast_1 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact bounded_adjoin_representation_mul hL ih ha

private theorem bounded_adjoin_polynomial_eval (hL : polynomial_elimination_condition_70) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, bounded_adjoin_representation p K n x c (q.coeff m)) (hθ : bounded_adjoin_representation p K n x c θ) (hD : q.natDegree ≤ D) :
    bounded_adjoin_representation p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine bounded_adjoin_sum hL _ _ fun m hm => bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL (hq m) (bounded_adjoin_representation_pow hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem bounded_adjoin_teichmuller_const {c : ℝ} {a : WittVector p S} (h : bounded_adjoin_representation p K n x c a) :
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem constant_coeff_eq_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem witt_pow_coeff_zero_1 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← constant_coeff_eq_coeff_zero, map_pow, constant_coeff_eq_coeff_zero]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev exists_rational_shift_diagonal : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem witt_coeff_apply (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem witt_ext_of_proj_eq {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [witt_coeff_apply, witt_coeff_apply, h]

private theorem proj_diagonal_1 (i : Fin N) (a : WittVector p Ω) : proj i (exists_rational_shift_diagonal a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_witt_mk (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_eval_witt (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map exists_rational_shift_diagonal).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (exists_rational_shift_diagonal (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (proj_diagonal_1 i)
  rw [this, Polynomial.map_id]

private theorem constant_coefficient_congruence (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← constant_coeff_eq_coeff_zero a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← constant_coeff_eq_coeff_zero b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem witt_polynomial_coeff_zero {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), exists_rational_shift_diagonal (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← constant_coeff_eq_coeff_zero, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, constant_coeff_eq_coeff_zero, constant_coeff_eq_coeff_zero, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_inv_pow_eq {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring


private def polynomial_degree_bound_condition_1 (N c n c' : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, bounded_adjoin_representation p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p u) → bounded_adjoin_representation p K n x c' θ

private def scaled_value_mem_witt_evaluation_submodule (N M n k E k' : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : Pol_101 K fun _ : ζ => n) (y : Ω),
    (∀ i, (weighted_norm_mul_le ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_filtration_1 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, weighted_norm_mul_le ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_evaluation_submodule p K n x k'

private theorem submodule_bound_of_finite_ring_bounds (hL : polynomial_elimination_condition_70) (hC : polynomial_parametrization_condition_1) (hP : sum_mem_witt_submodule_of_const_base_change) {N M n k c₂ c₄ : ℕ} (hn : 0 < n)
    (hc₂ : polynomial_degree_bound_condition_1 N 2 n c₂) (hc₄ : polynomial_degree_bound_condition_1 1 (1 + M * c₂ + M * (N + 2)) n c₄) :
    scaled_value_mem_witt_evaluation_submodule N M n k (c₄ * k + 1) ((N + 2 + 1) * (c₄ * k + 1)) := by
  unfold polynomial_degree_bound_condition_1 at hc₂ hc₄
  intro p hp K hK h_loc_8746 η ζ Ω h_mem_2487 h_subset_14 x ε Z a R y hw hx int_109 h_loc_23653 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_loc_11898 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, wed_100⟩ : ∃ v : Fin N → Ω, v = fun i => (weighted_norm_mul_le ε i).coeff 0 := ⟨_, rfl⟩
  have h_loc_4915 : ∀ i, v i = d i * e i := fun i => by
    simp only [wed_100, hd, he, weighted_norm_mul_le, ← hg, WittVector.mul_coeff_zero]
  have height_cons_one_le_sum : ∀ i, v i ≠ 0 := fun i => by rw [wed_100]; exact hw i
  have has_matrix_derivative_at_ratio : ∀ i, d i ≠ 0 := fun i => by
    have h := height_cons_one_le_sum i; rw [h_loc_4915 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := height_cons_one_le_sum i; rw [h_loc_4915 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, h_mem_1062⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_mem_1062]; exact mul_inv_cancel₀ (height_cons_one_le_sum i)
  have h_loc_16179 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, bounded_adjoin_representation p K n F ((1 : ℕ) : ℝ) (exists_rational_shift_diagonal (x l))) → ∀ m, bounded_adjoin_representation p K n F ((1 : ℕ) : ℝ) ((g.map exists_rational_shift_diagonal).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [h_loc_11898] at h
      rw [hm, h1, map_one]
      simpa using bounded_adjoin_int_cast_1 (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (h_loc_11898 ▸ hm), map_zero]; exact bounded_adjoin_zero _
  have h_loc_1555 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, bounded_adjoin_representation p K n F ((1 : ℕ) : ℝ) (exists_rational_shift_diagonal (x l))) →
        ∀ m, bounded_adjoin_representation p K n F ((1 : ℕ) : ℝ) (((derivative g).map exists_rational_shift_diagonal).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : bounded_adjoin_representation p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using bounded_adjoin_int_cast_1 (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using bounded_adjoin_representation_mul hL (h_loc_16179 F hF (m + 1)) h1
  have h_loc_10118 : (g.map (exists_rational_shift_diagonal (N := N))).natDegree ≤ N := natDegree_map_le.trans h_loc_11898.le
  have h_le_4383 : ((derivative g).map (exists_rational_shift_diagonal (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_loc_11898]; exact Nat.sub_le N 1))
  have h_loc_22109 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      bounded_adjoin_representation p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) → (∀ l, bounded_adjoin_representation p K n F ((1 : ℕ) : ℝ) (exists_rational_shift_diagonal (x l))) →
        bounded_adjoin_representation p K n F ((N + 1) * 1 : ℕ) (((derivative g).map exists_rational_shift_diagonal).eval (WittVector.teichmuller p e)) :=
    fun F lie_bracket_eq_zero_of_ne hF => bounded_adjoin_polynomial_eval hL _ _ (h_loc_1555 F hF) lie_bracket_eq_zero_of_ne h_le_4383
  have h_loc_13041 : (((derivative g).map exists_rational_shift_diagonal).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [witt_coeff_apply, proj_eval_witt]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact constant_coefficient_congruence _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map exists_rational_shift_diagonal).eval (WittVector.teichmuller p e) * WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_loc_13041, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_loc_4915 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => exists_rational_shift_diagonal (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_loc_5261 : bounded_adjoin_representation p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := bounded_adjoin_generator hL none
  have h_loc_10354 : ∀ l, bounded_adjoin_representation p K n F₁ ((1 : ℕ) : ℝ) (exists_rational_shift_diagonal (x l)) := fun l => bounded_adjoin_generator hL (some l)
  have h_loc_15826 : bounded_adjoin_representation p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := bounded_adjoin_generator hL none
  have h_loc_22838 : bounded_adjoin_representation p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := bounded_adjoin_generator hL (some none)
  have h_loc_15626 : ∀ l, bounded_adjoin_representation p K n F₂ ((1 : ℕ) : ℝ) (exists_rational_shift_diagonal (x l)) := fun l => bounded_adjoin_generator hL (some (some l))
  have hv₁ : bounded_adjoin_representation p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := bounded_adjoin_teichmuller_const (bounded_adjoin_representation_mul hL (h_loc_22109 F₁ h_loc_5261 h_loc_10354) h_loc_5261)
    rw [hΛ] at h
    exact bounded_adjoin_representation_mono hL h (by omega)
  set compatible_presentation_maps := ((derivative g).map exists_rational_shift_diagonal).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with h_loc_17819
  have hI : bounded_adjoin_representation p K n F₂ ((N + 2 : ℕ) : ℝ) compatible_presentation_maps :=
    bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL (h_loc_22109 F₂ h_loc_22838 h_loc_15626) h_loc_15826) (by omega)
  have hI0 : compatible_presentation_maps.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_loc_17819, WittVector.mul_coeff_zero, h_loc_13041, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_mem_1062]
    rw [h_loc_4915 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (has_matrix_derivative_at_ratio i), one_mul]
  set h_loc_10962 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_loc_7603
  have hε0 : h_loc_10962.coeff 0 = e := by rw [h_loc_7603, WittVector.coeff_mk, he]
  have h_loc_25206 : (((derivative g).map exists_rational_shift_diagonal).eval h_loc_10962).coeff 0 = d := funext fun i => by
    rw [witt_coeff_apply, proj_eval_witt, h_loc_7603, proj_witt_mk, hd]
  have h_loc_4254 : bounded_adjoin_representation p K n F₂ c₂ h_loc_10962 := by
    refine hc₂ p K _ _ F₂ (g.map exists_rational_shift_diagonal) h_loc_10962 (e * u₀) h_loc_10118
      (fun m => bounded_adjoin_representation_mono hL (h_loc_16179 F₂ h_loc_15626 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine witt_ext_of_proj_eq fun i => ?_
      rw [proj_eval_witt, h_loc_7603, proj_witt_mk, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_loc_25206]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_mem_1062]
      rw [h_loc_4915 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (has_matrix_derivative_at_ratio i)]
    · rw [hε0]; exact bounded_adjoin_representation_mono hL h_loc_22838 (by norm_num)
    · rw [map_mul]; exact bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL h_loc_22838 h_loc_15826) (by norm_num)
  set compatible_residues : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with h_loc_2215
  have h_diff : ∀ w, (∑ j : Fin (M + 1), exists_rational_shift_diagonal (x (a w j)) * compatible_presentation_maps ^ (j : ℕ)).coeff 0 = (compatible_residues w).coeff 0 := fun w => by
    funext i
    rw [witt_polynomial_coeff_zero, hI0]
    simp only [h_loc_2215, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (int_109 i w)
    simp only [map_mul, map_pow, map_sum, constant_coeff_eq_coeff_zero] at hz
    exact sum_inv_pow_eq _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, bounded_adjoin_representation p K n F₂ c₄ (compatible_residues w) := fun w => by
    have hA : bounded_adjoin_representation p K n F₂ (M * c₂ : ℕ) (h_loc_10962 ^ M) := bounded_adjoin_representation_pow hL h_loc_4254 M
    have hB : bounded_adjoin_representation p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), exists_rational_shift_diagonal (x (a w j)) * h_loc_10962 ^ (M - j))) :=
      bounded_adjoin_neg hL (bounded_adjoin_sum hL _ _ fun j _ => bounded_adjoin_representation_mono hL
        (bounded_adjoin_representation_mul hL (h_loc_15626 _) (bounded_adjoin_representation_pow hL h_loc_4254 (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : bounded_adjoin_representation p K n F₂ (1 + M * (N + 2) : ℕ) (∑ j : Fin (M + 1), exists_rational_shift_diagonal (x (a w j)) * compatible_presentation_maps ^ (j : ℕ)) :=
      bounded_adjoin_sum hL _ _ fun j _ => bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL (h_loc_15626 _) (bounded_adjoin_representation_pow hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (h_loc_10962 ^ M) * X + C (-(∑ j : Fin (M + 1), exists_rational_shift_diagonal (x (a w j)) * h_loc_10962 ^ (M - j))))
      (compatible_residues w) ((compatible_presentation_maps ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine bounded_adjoin_representation_add hL ?_ ?_
      · split_ifs
        · exact bounded_adjoin_representation_mono hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact bounded_adjoin_zero _
      · split_ifs
        · exact bounded_adjoin_representation_mono hL hB (Nat.le_add_right _ _)
        · exact bounded_adjoin_zero _
    · refine witt_ext_of_proj_eq fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_loc_7603, h_loc_2215, proj_witt_mk, proj_diagonal_1]
      rw [int_109 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [witt_pow_coeff_zero_1, witt_pow_coeff_zero_1, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_diff w]
      exact bounded_adjoin_representation_mono hL (bounded_adjoin_teichmuller_const hΨ) (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact bounded_adjoin_representation_mono hL (bounded_adjoin_teichmuller_const (bounded_adjoin_representation_pow hL hI M)) (Nat.le_add_left _ _)
  have h_loc_14009 : ev K (fun _ : ζ => n) compatible_residues R = fun _ => y := funext fun i => by
    show Pi.evalAlgHom K (fun _ => Ω) i (ev K _ compatible_residues R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ witt_evaluation_submodule p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ compatible_residues c₄ k hZc (Submodule.mem_map_of_mem h_loc_23653)
    rw [AlgHom.toLinearMap_apply, h_loc_14009] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have nonvanishing_on_closed_ball_of_frequently := hC p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have h_exists_30 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, constant_coeff_eq_coeff_zero]
  have hfin := hP p K n N η Ω x e _ hn h_exists_30 _ nonvanishing_on_closed_ball_of_frequently
  have h1 : (∑ i, weighted_norm_mul_le ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← constant_coeff_eq_coeff_zero, map_sum]; simp only [map_pow, constant_coeff_eq_coeff_zero, wed_100]
  have key : (∑ i, weighted_norm_mul_le ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin

theorem polynomial_size_estimate_3 : arithmetic_degree_of_lift := by
  intro G G' hG hR N M n k hn
  obtain ⟨c₂, hc₂, h₂⟩ := hR N 2 n
  obtain ⟨c₄, hc₄, h₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), ?_, Nat.succ_pos _,
    submodule_bound_of_finite_ring_bounds witt_evaluation_submodule_laws polynomial_parametrization_condition_holds prime_field_polynomial_bound hn h₂ h₄⟩
  have g := hG.1
  have hb := fun i => g.add_le_iterate_succ_of_le_iterate_2 i (N + M + n + k)
  have h₁ : N + 2 + n ≤ G^[1] (N + M + n + k) := by have := hb 2; have := g.add_two_le_majorant_1 (N + M + n + k); simp; omega
  have hM : M ≤ G^[2] (N + M + n + k) := by have := hb 2; omega
  have hN : N + 2 ≤ G^[2] (N + M + n + k) := by have := hb 2; omega
  have h_le_3537 : c₂ ≤ G^[2] (N + M + n + k) := hc₂.trans (g.apply_le_iterate_succ h₁)
  have hA : 1 + M * c₂ ≤ G^[4] (N + M + n + k) := g.lev_100 (by have := hb 3; omega) (g.mat_101 hM h_le_3537)
  have hB : 1 + M * c₂ + M * (N + 2) ≤ G^[5] (N + M + n + k) := g.lev_100 hA (g.up (g.mat_101 hM hN) (by norm_num))
  have hD : 1 + (1 + M * c₂ + M * (N + 2)) + n ≤ G^[7] (N + M + n + k) :=
    g.lev_100 (g.lev_100 (by have := hb 5; omega) hB) (by have := hb 6; omega)
  have h_ne_zero_64 : c₄ ≤ G^[8] (N + M + n + k) := hc₄.trans (g.apply_le_iterate_succ hD)
  have hE : c₄ * k + 1 ≤ G^[10] (N + M + n + k) :=
    g.lev_100 (g.mat_101 h_ne_zero_64 (by have := hb 8; omega)) (by have := hb 9; omega)
  have hF : (N + 4) * (c₄ * k + 1) ≤ G^[11] (N + M + n + k) := g.mat_101 (by have := hb 10; omega) hE
  have heq : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) = (N + 4) * (c₄ * k + 1) := by ring
  rw [heq]
  exact hG.le hF (by norm_num)

end w_arith.V.EffectiveForm_1.FiniteIndexData
