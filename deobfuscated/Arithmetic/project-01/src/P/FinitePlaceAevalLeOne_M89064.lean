module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open _root_.w_arith.AbelianHeights_1.Dual Polynomial
open scoped NNReal

namespace ValuationIntegrality_3

variable (w : Valuation ℂ ℝ≥0)

theorem iterate_linearization_bound {a b : ℂ} {ε : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) ≤ ε) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' ha ih).trans_eq (one_mul ε)
    · rw [map_mul, map_pow]; exact (mul_le_mul' h (pow_le_one' hb k)).trans_eq (mul_one ε)

theorem valuation_product_difference_le {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {ε : ℝ≥0} (hf : ∀ i ∈ s, w (f i) ≤ 1)
    (hg : ∀ i ∈ s, w (g i) ≤ 1) (h : ∀ i ∈ s, w (f i - g i) ≤ ε) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]
      refine (mul_le_mul' (hf j (Finset.mem_insert_self j s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))).trans_eq ?_
      exact one_mul ε
    · rw [map_mul, map_prod]
      refine (mul_le_mul' (h j (Finset.mem_insert_self j s))
        (Finset.prod_le_one fun i hi => hg i (Finset.mem_insert_of_mem hi))).trans_eq (mul_one ε)

theorem eval_le_one_of_coeff_le_one {P : ℂ[X]} {x : ℂ} (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact w.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem valuation_root_le_one_of_unit_leading_coeff {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : ℂ} (hx : P.IsRoot x) :
    w x ≤ 1 := by
  have hc : (P.coeffs : Set ℂ) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP i
  refine (Valuation.integer.integers w).mem_of_integral ⟨P.toSubring w.integer hc, (monic_toSubring _ _ _).2 hm, ?_⟩
  rw [eval₂_eq_eval_map, show algebraMap w.integer ℂ = w.integer.subtype from rfl, map_toSubring]
  exact hx

theorem bezout_derivative_eval_at_root {R : Type*} [CommRing R] {Φ a b : R[X]} {r : R} (h : a * Φ + b * derivative Φ = C r)
    (e : R →+* ℂ) {x : ℂ} (hx : (Φ.map e).IsRoot x) :
    (b.map e).eval x * (Φ.map e).derivative.eval x = e r := by
  have h' := congrArg (fun p => (p.map e).eval x) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C,
    ← derivative_map] at h'
  rwa [hx.eq_zero, mul_zero, zero_add] at h'

theorem valuation_derivative_le_root_distance {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {y y' : ℂ}
    (hy : P.IsRoot y) (hy' : P.IsRoot y') (eva_108 : y' ≠ y) : w (P.derivative.eval y) ≤ w (y - y') := by
  classical
  have hmem : y' ∈ P.roots.erase y := (Multiset.mem_erase_of_ne eva_108).2 ((mem_roots hm.ne_zero).2 hy')
  rw [(IsAlgClosed.splits P).eval_root_derivative hm ((mem_roots hm.ne_zero).2 hy),
    ← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map _ (fun _ => (1 : ℝ≥0)) fun γ hγ => ?_).trans_eq (by simp)
  have hγ : P.IsRoot γ :=
    (mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hγ))
  exact w.map_sub_le (valuation_root_le_one_of_unit_leading_coeff w hm hP hy) (valuation_root_le_one_of_unit_leading_coeff w hm hP hγ)

theorem exists_nearby_root_of_small_eval {P : ℂ[X]} (hm : P.Monic) {y : ℂ} {c : ℝ≥0} (hc : 0 < c) (eva_108 : P.roots ≠ 0)
    (has_deriv_at_radial_eval : ∀ β, P.IsRoot β → c ≤ w (P.derivative.eval β)) (hy : w (P.eval y) ≤ c ^ 2) :
    ∃ β, P.IsRoot β ∧ w (y - β) ≤ c := by
  classical
  obtain ⟨β, hβ, stable_subspace_of_commuting_span⟩ := P.roots.toFinset.exists_min_image (fun γ => w (y - γ))
    (Multiset.toFinset_nonempty.2 eva_108)
  rw [Multiset.mem_toFinset] at hβ
  have h_loc_20098 : P.IsRoot β := (mem_roots hm.ne_zero).1 hβ
  refine ⟨β, h_loc_20098, ?_⟩
  have hsplit := IsAlgClosed.splits P
  have hQ : c ≤ w (((P.roots.erase β).map (y - ·)).prod) := by
    refine (has_deriv_at_radial_eval β h_loc_20098).trans ?_
    rw [hsplit.eval_root_derivative hm hβ, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map _ _ fun γ hγ => ?_
    have hγ' : w (y - β) ≤ w (y - γ) := stable_subspace_of_commuting_span γ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hγ))
    have e : β - γ = (β - y) + (y - γ) := by ring
    simp only [Function.comp_apply]
    rw [e]
    exact w.map_add_le ((w.map_sub_swap β y).trans_le hγ') le_rfl
  have hP : w (P.eval y) = w (y - β) * w (((P.roots.erase β).map (y - ·)).prod) := by
    rw [hsplit.eval_eq_prod_roots_of_monic hm, ← Multiset.cons_erase hβ, Multiset.map_cons, Multiset.prod_cons,
      map_mul, Multiset.cons_erase hβ]
  by_contra hlt
  rw [not_le] at hlt
  have : c * c < w (P.eval y) := by
    rw [hP]
    exact (mul_lt_mul_of_pos_right hlt hc).trans_le (mul_le_mul' le_rfl hQ)
  exact absurd (hy.trans_lt' (by rwa [sq])) (lt_irrefl _)

variable [Algebra base_field ℂ]

theorem finite_place_aeval_le_one {σ : Type*} {P : MvPolynomial σ base_field} {x : σ → ℂ}
    (hP : ∀ d, w (algebraMap base_field ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) :
    w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [P.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  exact mul_le_one' (hP d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)

theorem valuation_extension_estimate_1 {σ : Type*} {P : MvPolynomial σ base_field} {x x' : σ → ℂ} {ε : ℝ≥0}
    (hP : ∀ d, w (algebraMap base_field ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1)
    (h : ∀ i, w (x i - x' i) ≤ ε) : w (MvPolynomial.aeval x P - MvPolynomial.aeval x' P) ≤ ε := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub, map_mul, Finsupp.prod, Finsupp.prod]
  refine (mul_le_mul' (hP d) (valuation_product_difference_le w _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hx' i) _) fun i _ => iterate_linearization_bound w (hx i) (hx' i) (h i) _)).trans_eq ?_
  exact one_mul ε

theorem fixed_aeval_of_coeff_mem {L' : Ground_1} {τ : ℂ ≃+* ℂ} (hτ : preserves_edge_data τ L') {G : ℕ} {u : Fin G → ℂ} (hu : ∀ i, τ (u i) = u i)
    {P : MvPolynomial (Fin G) base_field} (hP : ∀ d, P.coeff d ∈ L') : τ (MvPolynomial.aeval u P) = MvPolynomial.aeval u P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  congr 1
  · exact hτ ⟨_, hP d⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

end ValuationIntegrality_3

open ValuationIntegrality_3 in
public theorem integral_polynomial_of_integer_condition : number_field_ideal_principle → dedekind_factorization_condition_1 := by
  intro hg _ L L' G δ n u₀ l Φ J _ θ s w T u y hE hn h_mem_1872 hroots hθ hT hu hy
  obtain ⟨-, com_102, hint, -⟩ := (hg s (Fin G × J)).2 w T hT
  have hC : ∀ c : base_field, IsIntegral ℤ c → w (algebraMap base_field ℂ c) ≤ 1 := fun c hc => (com_102 c).trans_le (hint c hc)
  have h_loc_21909 : w (n : ℂ) = s.v (n : base_field) := by rw [← map_natCast (algebraMap base_field ℂ) n, com_102]
  set c := s.v (n : base_field)
  have h_loc_20338 : ∀ z : ℤ, IsIntegral ℤ (z : base_field) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := base_field) (x := z))
  have hc1 : c ≤ 1 := hint _ (by simpa using h_loc_20338 n)
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => hn (by exact_mod_cast (s.v.zero_iff.1 h))
  have height_ratio_le : ∀ x : base_field, polynomial_generation_over_subrings x n → c ≤ s.v x := by
    rintro x ⟨c', hc', hxc⟩
    calc c = s.v x * s.v c' := by rw [← map_mul, hxc]
      _ ≤ s.v x := mul_le_of_le_one_right' (hint c' hc')
  have h_le_3913 : ∀ k, w (T k) ≤ 1 := fun k => by
    have h := hT (MvPolynomial.X k)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_mem_1062 : ∀ i, w (u₀ i : ℂ) ≤ 1 := fun i => by
    rw [← map_intCast (algebraMap base_field ℂ)]; exact hC _ (h_loc_20338 _)
  have hdiff : ∀ i, w (u i - u₀ i) ≤ c ^ 2 := fun i => by
    rw [hu i, add_sub_cancel_left, map_mul, map_pow, h_loc_21909]
    refine mul_le_of_le_one_right' (w.map_sum_le fun j _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hC _ (hθ j)) (h_le_3913 _)
  have h_le_2858 : ∀ i, w (u i) ≤ 1 := fun i => by
    rw [← add_sub_cancel (u₀ i : ℂ) (u i)]
    exact w.map_add_le (h_mem_1062 i) ((hdiff i).trans (pow_le_one' hc1 2))
  have lower : ∀ P : MvPolynomial (Fin G) base_field, polynomial_generation_over_subrings (eval_nested_mv_polynomial u₀ P) n → c ≤ w (MvPolynomial.aeval u P) := by
    intro P hP
    let f : Fin G → MvPolynomial (Fin G × J) base_field := fun i => MvPolynomial.C (u₀ i : base_field) +
      MvPolynomial.C ((n : base_field) ^ 2) * ∑ j, MvPolynomial.C (θ j) * MvPolynomial.X (i, j)
    have hf : (fun i => MvPolynomial.aeval T (f i)) = u := by
      funext i
      simp [f, hu i, Algebra.smul_def]
    have h0 : (MvPolynomial.bind₁ f P).coeff 0 = eval_nested_mv_polynomial u₀ P := by
      have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id base_field) 0 f P
      have eq_zero_of_rat_mul_integral : (fun i => MvPolynomial.eval₂Hom (RingHom.id base_field) 0 (f i)) = fun i => (u₀ i : base_field) := by
        funext i; simp [f]
      rw [eq_zero_of_rat_mul_integral] at h
      refine Eq.trans ?_ h
      change _ = MvPolynomial.eval 0 _
      rw [MvPolynomial.eval_zero]; rfl
    have eva_108 : (MvPolynomial.bind₁ f P).coeff 0 ≠ 0 := by
      rw [h0]; rintro h
      obtain ⟨c', -, hPc⟩ := hP
      rw [h, zero_mul] at hPc
      exact hn (by exact_mod_cast hPc.symm)
    calc c ≤ s.v (eval_nested_mv_polynomial u₀ P) := height_ratio_le _ hP
      _ = s.v ((MvPolynomial.bind₁ f P).coeff 0) := by rw [h0]
      _ ≤ (MvPolynomial.bind₁ f P).support.sup fun d => s.v ((MvPolynomial.bind₁ f P).coeff d) :=
        Finset.le_sup (f := fun d => s.v ((MvPolynomial.bind₁ f P).coeff d)) (MvPolynomial.mem_support_iff.2 eva_108)
      _ = w (MvPolynomial.aeval u P) := by rw [← hT, MvPolynomial.aeval_bind₁, hf]
  obtain ⟨a, b, r, hab, heq, hr⟩ := hE.simple
  set ev : MvPolynomial (Fin G) base_field →+* ℂ := (MvPolynomial.aeval u).toRingHom with exi_115
  have h_loc_16179 : ∀ (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) → ∀ k,
      w (MvPolynomial.aeval x (Φ.coeff k)) ≤ 1 := fun x hx k =>
    finite_place_aeval_le_one w (fun d => hC _ (hE.exists_int_of_linear_tests.2 k d).2) hx
  have h_mono_7 : (Φ.map ev).Monic := hE.monic.map _
  have h_le_3072 : ∀ k, w ((Φ.map ev).coeff k) ≤ 1 := fun k => by
    rw [coeff_map]; exact h_loc_16179 u h_le_2858 k
  have hyr : (Φ.map ev).IsRoot y := by rwa [IsRoot, eval_map]
  have hy1 : w y ≤ 1 := valuation_root_le_one_of_unit_leading_coeff w h_mono_7 h_le_3072 hyr
  refine ⟨lower l hE.leading, hy1, fun N τ h_le_2894 hN hτ h_loc_5363 nonvanishing_on_closed_ball_of_frequently => ?_⟩
  by_contra eva_108
  set φ₀ := Φ.map (eval_nested_mv_polynomial u₀) with hφ₀
  set h_loc_7115 := φ₀.map (algebraMap base_field ℂ) with h_arg_5062
  have he₀ : ∀ P, algebraMap base_field ℂ (eval_nested_mv_polynomial u₀ P) = MvPolynomial.aeval (fun i => (u₀ i : ℂ)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [eval_nested_mv_polynomial]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]; simp [eval_nested_mv_polynomial]
  have h_monic_41 : h_loc_7115.Monic := (hE.monic.map _).map _
  have h_le_5869 : ∀ k, w (h_loc_7115.coeff k) ≤ 1 := fun k => by
    rw [coeff_map, coeff_map, he₀]; exact h_loc_16179 _ h_mem_1062 k
  have h_loc_18716 : w (h_loc_7115.eval y) ≤ c ^ 2 := by
    have hlt : ∀ p : ℂ[X], p.natDegree ≤ Φ.natDegree → p.natDegree < Φ.natDegree + 1 := fun p hp =>
      Nat.lt_succ_of_le hp
    rw [← sub_zero (h_loc_7115.eval y), ← hyr.eq_zero,
      eval_eq_sum_range' (hlt _ (natDegree_map_le.trans natDegree_map_le)),
      eval_eq_sum_range' (hlt _ natDegree_map_le), ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun k _ => ?_
    rw [← sub_mul, map_mul, map_pow, coeff_map, coeff_map, coeff_map, he₀]
    refine (mul_le_mul' (valuation_extension_estimate_1 w (fun d => hC _ (hE.exists_int_of_linear_tests.2 k d).2) h_mem_1062 h_le_2858 fun i => by
      rw [w.map_sub_swap]; exact hdiff i) (pow_le_one' hy1 k)).trans_eq (mul_one _)
  have hbc : ∀ (e : MvPolynomial (Fin G) base_field →+* ℂ) (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) →
      (∀ P, e P = MvPolynomial.aeval x P) → ∀ k, w ((b.map e).coeff k) ≤ 1 := fun e x hx hex k => by
    rw [coeff_map, hex]; exact finite_place_aeval_le_one w (fun d => hC _ ((hab k).2 d).2) hx
  have h_loc_24399 : h_loc_7115 = Φ.map ((algebraMap base_field ℂ).comp (eval_nested_mv_polynomial u₀)) := by rw [h_arg_5062, hφ₀, Polynomial.map_map]
  have h_le_669 : ∀ β, h_loc_7115.IsRoot β → c ≤ w (h_loc_7115.derivative.eval β) := by
    intro β hβ
    have h_le_1699 := valuation_root_le_one_of_unit_leading_coeff w h_monic_41 h_le_5869 hβ
    rw [h_loc_24399] at hβ ⊢
    refine (height_ratio_le _ hr).trans ?_
    rw [← com_102, show algebraMap base_field ℂ (eval_nested_mv_polynomial u₀ r) = ((algebraMap base_field ℂ).comp (eval_nested_mv_polynomial u₀)) r from rfl,
      ← bezout_derivative_eval_at_root heq _ hβ, map_mul]
    exact mul_le_of_le_one_left' (eval_le_one_of_coeff_le_one w (hbc _ _ h_mem_1062 (fun P => he₀ P)) h_le_1699)
  have h_ne_zero_1087 : h_loc_7115.roots ≠ 0 := by
    intro h0
    have h1 : h_loc_7115 = 1 := by rw [(IsAlgClosed.splits h_loc_7115).eq_prod_roots_of_monic h_monic_41, h0]; simp
    have hd : Φ.natDegree = 0 := by
      rw [← hE.monic.natDegree_map ((algebraMap base_field ℂ).comp (eval_nested_mv_polynomial u₀)), ← h_loc_24399, h1, natDegree_one]
    have h2 : Φ.map ev = 1 := h_mono_7.natDegree_eq_zero.1 (by rw [hE.monic.natDegree_map, hd])
    rw [IsRoot, h2, eval_one] at hyr
    exact one_ne_zero hyr
  obtain ⟨β, hβ, h_loc_23431⟩ := exists_nearby_root_of_small_eval w h_monic_41 hc0 h_ne_zero_1087 h_le_669 h_loc_18716
  obtain ⟨α, rfl⟩ : β ∈ (algebraMap base_field ℂ).range :=
    (IsAlgClosed.splits φ₀).mem_range_of_isRoot (hE.monic.map _).ne_zero hβ
  have hα : α ∈ L' := hroots α ((isRoot_map_iff (algebraMap base_field ℂ).injective).1 hβ)
  have h_loc_15369 : τ (algebraMap base_field ℂ α) = algebraMap base_field ℂ α := hτ ⟨α, hα⟩
  have h_le_5552 : algebraMap base_field ℂ α ∈ N := hN ⟨α, hα⟩
  have hz : w ((y - algebraMap base_field ℂ α) / n) ≤ 1 := by
    rw [map_div₀, h_loc_21909]; exact div_le_one_of_le₀ h_loc_23431 hc0.le
  have h_loc_11307 := nonvanishing_on_closed_ball_of_frequently _ (N.div_mem (N.sub_mem h_le_2894 h_le_5552) (natCast_mem N n)) hz
  have e : τ ((y - algebraMap base_field ℂ α) / n) - (y - algebraMap base_field ℂ α) / n = (τ y - y) / n := by
    rw [map_div₀, map_sub, h_loc_15369, map_natCast]; ring
  rw [e, map_div₀, h_loc_21909, div_lt_one hc0] at h_loc_11307
  have h_loc_17938 : (Φ.map ev).IsRoot (τ y) := by
    have h : (Φ.map ev).eval (τ y) = τ ((Φ.map ev).eval y) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, coeff_map, exi_115, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        fixed_aeval_of_coeff_mem hτ h_loc_5363 fun d => h_mem_1872 (hE.exists_int_of_linear_tests.2 k d).1]
    rw [IsRoot, h, hyr.eq_zero, map_zero]
  have h_le_3517 := (valuation_derivative_le_root_distance w h_mono_7 h_le_3072 hyr h_loc_17938 eva_108).trans_lt
    ((w.map_sub_swap y (τ y)).trans_lt h_loc_11307)
  have h_loc_16619 : c ≤ w ((Φ.map ev).derivative.eval y) := by
    refine (lower r hr).trans ?_
    rw [show MvPolynomial.aeval u r = ev r from rfl, ← bezout_derivative_eval_at_root heq ev hyr, map_mul]
    exact mul_le_of_le_one_left' (eval_le_one_of_coeff_le_one w (hbc _ _ h_le_2858 fun P => rfl) hy1)
  exact lt_irrefl _ (h_loc_16619.trans_lt h_le_3517)

end w_arith.AbelianHeights_1.RelativeForm_1
