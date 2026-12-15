module
public import P.ModularIndependenceReduction_M72688

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Filter

namespace modular_independence_reduction_3

theorem eventually_bounded_polynomial {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded_1 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem finite_bounded_int_mv_polynomials (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_monic_17 : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_le_7456 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H' h_le_7456 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem exists_integral_denominator_2 (g : BinaryPolynomial_1) :
    ∃ (D : ℚ) (G : MvPolynomial (Fin 2) ℤ), D ≠ 0 ∧ map (Int.castRingHom ℚ) G = C D * g := by
  classical
  let N : ℕ := ∏ m ∈ g.support, (g.coeff m).den
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun m _ => by exact_mod_cast (g.coeff m).den_nz
  refine ⟨N, ∑ m ∈ g.support, monomial m (((N / (g.coeff m).den : ℕ) : ℤ) * (g.coeff m).num), hN, ?_⟩
  ext m
  simp only [map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · have hd : (g.coeff m).den ∣ N := Finset.dvd_prod_of_mem _ hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd (by exact_mod_cast (g.coeff m).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (g.coeff m)]
    ring
  · rw [notMem_support_iff.1 hm, mul_zero]

theorem aeval_int_cast_rat_1 (p : Fin 2 → ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (fun t => (p t : ℚ)) Q = ((eval p Q : ℤ) : ℚ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [map_intCast]
  | add q r hq hr => simp only [map_add, Int.cast_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, aeval_X, eval_X, Int.cast_mul, hq]

theorem rat_cast_eval_bivariate (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    ((eval ![z.1, z.2] Q : ℤ) : ℚ) = eval ![(z.1 : ℚ), (z.2 : ℚ)] (map (Int.castRingHom ℚ) Q) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ![(z.1 : ℚ), (z.2 : ℚ)] = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    fin_cases t <;> rfl
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, ← aeval_int_cast_rat_1, eval_map, aeval_def, algebraMap_int_eq]

theorem abs_eval_le_of_coeff_bound_1 (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    |((eval ![z.1, z.2] Q : ℤ) : ℝ)| ≤
      (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) * hom_100 z ^ (Q.support.sup fun m => m 0 + m 1) := by
  have h1 : |(z.1 : ℝ)| ≤ hom_100 z := by unfold hom_100; linarith [abs_nonneg (z.2 : ℝ)]
  have h2 : |(z.2 : ℝ)| ≤ hom_100 z := by unfold hom_100; linarith [abs_nonneg (z.1 : ℝ)]
  have hs : 1 ≤ hom_100 z := by unfold hom_100; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  rw [eval_eq', Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.cast_mul, abs_mul, Int.cast_prod, Fin.prod_univ_two]
  gcongr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, abs_mul, abs_pow]
  calc |(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1 ≤ hom_100 z ^ m 0 * hom_100 z ^ m 1 := by gcongr
    _ = hom_100 z ^ (m 0 + m 1) := (pow_add _ _ _).symm
    _ ≤ hom_100 z ^ (Q.support.sup fun m => m 0 + m 1) :=
      pow_le_pow_right₀ hs (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m           1) hm)

theorem log_height_int_le_of_abs_le (n : ℤ) {A s : ℝ} {D : ℕ} (hA : 0 ≤ A) (hs : 1 ≤ s)
    (h : |(n : ℝ)| ≤ A * s ^ D) : logHeight₁ (n : ℚ) ≤ Real.log (1 + A) + D * Real.log s := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast]
  have h_loc_15195 : 1 ≤ s ^ D := one_le_pow₀ hs
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log hpos ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (n : ℝ)]

theorem pderiv_inr_rename_inl {σ ν : Type} (j : ν) (P : MvPolynomial σ ℤ) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]

theorem consecutive_integer_unit (w : FinitePlace ℚ) (n : ℤ) : w (n : ℚ) = 1 ∨ w ((n : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun a b => map_add_le_max w a b
  have hle : ∀ k : ℤ, w (k : ℚ) ≤ 1 := fun k =>
    hna.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  by_contra h
  push_neg at h
  have h0 : w (n : ℚ) < 1 := lt_of_le_of_ne (hle n) h.1
  have h1 : w ((n : ℚ) + 1) < 1 := lt_of_le_of_ne (by exact_mod_cast hle (n + 1)) h.2
  have h2 := map_add_le_max w ((n : ℚ) + 1) (-(n : ℚ))
  rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.2 (max_lt h1 h0))

theorem rational_archimedean_log_sum (q : ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v q) = Real.log |(q : ℝ)| := by
  rw [Fintype.sum_unique]
  have wed_100 : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
  rw [wed_100, InfinitePlace.mult, if_pos Rat.isReal_infinitePlace, Rat.infinitePlace_apply]
  simp

theorem coordinate_minor_eq_reciprocal {x : Fin 2 ⊕ Fin 4 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ} (I : Fin 2 → Fin 2 ⊕ Fin 4)
    (wed_100 : ∀ s t, v s (I t) = if s = t then 1 else 0) : coordinate_minor x v I = 1 / (x (I 0) * x (I 1)) := by
  unfold coordinate_minor
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, wed_100]
  simp
  ring

def exists_embedding_tensor_retraction (G₁ G₂ : MvPolynomial (Fin 2) ℤ) : Fin 4 → MvPolynomial (Fin 2) ℤ := ![X 0 + 1, X 1 + 1, G₁, G₂]

def lattice_product_comparison (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (j : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 4) ℤ :=
  X (Sum.inr j) - rename Sum.inl (P j)

def lift (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 ⊕ Fin 4 → ℚ :=
  Sum.elim (fun t => ((eval ![z.1, z.2] (X t) : ℤ) : ℚ)) fun j => ((eval ![z.1, z.2] (P j) : ℤ) : ℚ)

def tangent_1 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ := fun s =>
  Sum.elim (fun t => if s = t then 1 else 0) fun j => ((eval ![z.1, z.2] (pderiv s (P j)) : ℤ) : ℚ)

theorem eval_lift_rename_left (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (lift P z) (rename Sum.inl Q) = ((eval ![z.1, z.2] Q : ℤ) : ℚ) := by
  have h : lift P z ∘ Sum.inl = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    simp [lift]
  rw [aeval_rename, h, aeval_int_cast_rat_1]

theorem lift_tangent (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    Tangent_1 (lattice_product_comparison P) (lift P z) (tangent_1 P z) := by
  refine ⟨fun i => ?_, ?_, fun s t => rfl, fun s i => ?_⟩
  · rw [lattice_product_comparison, map_sub, eval_lift_rename_left, aeval_X]
    simp [lift]
  · have h : (Matrix.of fun i j => aeval (lift P z) (pderiv (Sum.inr j) (lattice_product_comparison P i))) = 1 := by
      ext i j
      simp [lattice_product_comparison, pderiv_inr_rename_inl, pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h, Matrix.det_one]
    exact one_ne_zero
  · rw [Fintype.sum_sum_type]
    simp only [lattice_product_comparison, map_sub, pderiv_X, pderiv_inr_rename_inl,
      pderiv_rename Sum.inl_injective, eval_lift_rename_left, tangent_1]
    simp [Pi.single_apply]

end modular_independence_reduction_3

open modular_independence_reduction_3 in
theorem modular_independence_reduction : modular_independence_reduction_3 := by
  intro e subgroup_set_condition h_le_891 g₁ g₂ ε hε
  set LieBracketRetractConditions : BinaryPolynomial_1 := pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂ with h_prime_5
  by_cases h_loc_16021 : LieBracketRetractConditions = 0
  · refine ⟨1, 0, one_ne_zero, fun z _ => ?_⟩
    rw [h_loc_16021]
    simp [val, ev]
  have hg₁ : g₁ ≠ 0 := fun h => h_loc_16021 (by simp [h_prime_5, h])
  have hg₂ : g₂ ≠ 0 := fun h => h_loc_16021 (by simp [h_prime_5, h])
  obtain ⟨D₁, G₁, h_le_6526, hG₁⟩ := exists_integral_denominator_2 g₁
  obtain ⟨D₂, G₂, h_loc_679, hG₂⟩ := exists_integral_denominator_2 g₂
  set P := exists_embedding_tensor_retraction G₁ G₂ with hP
  let Q : Fin 2 ⊕ Fin 4 → MvPolynomial (Fin 2) ℤ := Sum.elim X P
  let A : Fin 2 ⊕ Fin 4 → ℝ := fun l => ∑ m ∈ (Q l).support, |((Q l).coeff m : ℝ)|
  let Dg : Fin 2 ⊕ Fin 4 → ℕ := fun l => (Q l).support.sup fun m => m 0 + m 1
  set K₁ : ℝ := ∑ l, Real.log (1 + A l) with hK₁
  set IsHypersurfacePresentation : ℕ := ∑ l, Dg l with h_loc_9617
  have hA : ∀ l, 0 ≤ A l := fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_4399 : 0 ≤ K₁ := Finset.sum_nonneg fun l _ => Real.log_nonneg (by linarith [hA l])
  obtain ⟨g, h_le_3966, hgB, h_lt_626⟩ : ∃ g : ℕ, 6 ≤ g ∧ (∀ i, Bounded_1 g (lattice_product_comparison P i)) ∧ (IsHypersurfacePresentation : ℝ) ≤ ε * (g + 1) := by
    obtain ⟨g, h1, h2, h3⟩ := ((eventually_ge_atTop 6).and ((eventually_all.2 fun i =>
      eventually_bounded_polynomial (lattice_product_comparison P i)).and (eventually_ge_atTop ⌈(IsHypersurfacePresentation : ℝ) / ε⌉₊))).exists
    refine ⟨g, h1, h2, ?_⟩
    have h4 : (IsHypersurfacePresentation : ℝ) / ε ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    rw [div_le_iff₀ hε] at h4
    nlinarith
  have hS := finite_bounded_int_mv_polynomials (Fin 2) (e g)
  classical
  set E : BinaryPolynomial_1 := ∏ R ∈ hS.toFinset.filter (· ≠ 0), map (Int.castRingHom ℚ) R with hE
  set H : BinaryPolynomial_1 := g₁ * g₂ * LieBracketRetractConditions * E with hH
  set K₀ : ℝ := (subgroup_set_condition g (Module.finrank ℚ ℚ) : ℝ) * (1 + Real.log |(discr ℚ : ℝ)|) with hK₀
  have h_ne_zero_894 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun R hR h =>
    (Finset.mem_filter.1 hR).2 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  refine ⟨H, Real.exp (K₁ + K₀), ?_, fun z hz => ?_⟩
  · simp only [hH]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) h_loc_16021) h_ne_zero_894
  set pt : Fin 2 → ℚ := ![(z.1 : ℚ), (z.2 : ℚ)] with exists_ad_nilpotent_eigenvector_of_row_pairings
  have com_102 : ∀ f : BinaryPolynomial_1, val f z = eval pt f := fun f => rfl
  rw [com_102] at hz
  simp only [hH, map_mul] at hz
  obtain ⟨⟨⟨h_arg_3280, h_arg_631⟩, h_loc_7022⟩, h_loc_2030⟩ := by
    simpa only [mul_ne_zero_iff] using hz
  set x := lift P z with hx
  set v := tangent_1 P z with wed_100
  have hcard : Fintype.card (Fin 2 ⊕ Fin 4) ≤ g := by simp; omega
  rcases h_le_891 g (Fin 2) (Fin 4) (lattice_product_comparison P) hcard hgB ℚ x v (lift_tangent P z) with
    ⟨R, hlo_118, hRb, hR⟩ | szp_100
  ·
    exfalso
    apply h_loc_2030
    simp only [hE, map_prod]
    refine Finset.prod_eq_zero (i := R) (Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hRb, hlo_118⟩) ?_
    have h : aeval (x ∘ Sum.inl) R = aeval (lift P z) (rename Sum.inl R) := by
      rw [aeval_rename]
    rw [h, eval_lift_rename_left] at hR
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, ← rat_cast_eval_bivariate]
    exact_mod_cast hR
  have h_loc_10308 : ∀ (G : MvPolynomial (Fin 2) ℤ) (D : ℚ) (g' : BinaryPolynomial_1), map (Int.castRingHom ℚ) G = C D * g' →
      ((eval ![z.1, z.2] G : ℤ) : ℚ) = D * eval pt g' ∧
      ∀ s, ((eval ![z.1, z.2] (pderiv s G) : ℤ) : ℚ) = D * eval pt (pderiv s g') := by
    intro G D g' hG
    refine ⟨by rw [rat_cast_eval_bivariate, hG]; simp [exists_ad_nilpotent_eigenvector_of_row_pairings], fun s => ?_⟩
    rw [rat_cast_eval_bivariate, ← pderiv_map, hG, pderiv_C_mul]
    simp [exists_ad_nilpotent_eigenvector_of_row_pairings]
  obtain ⟨h_arg_7281, h_arg_12692⟩ := h_loc_10308 G₁ D₁ g₁ hG₁
  obtain ⟨h_arg_14527, h_arg_2198⟩ := h_loc_10308 G₂ D₂ g₂ hG₂
  let a : InfinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun _ => ![Sum.inr 2, Sum.inr 3]
  have h_loc_2793 : coordinate_minor x v ![Sum.inr 2, Sum.inr 3] = eval pt LieBracketRetractConditions / (eval pt g₁ * eval pt g₂) := by
    have e₁ : ∀ s, v s (Sum.inr 2) = D₁ * eval pt (pderiv s g₁) := fun s => h_arg_12692 s
    have e₂ : ∀ s, v s (Sum.inr 3) = D₂ * eval pt (pderiv s g₂) := fun s => h_arg_2198 s
    have f₁ : x (Sum.inr 2) = D₁ * eval pt g₁ := h_arg_7281
    have f₂ : x (Sum.inr 3) = D₂ * eval pt g₂ := h_arg_14527
    have h_lt_451 : eval pt LieBracketRetractConditions = eval pt (pderiv 0 g₁) * eval pt (pderiv 1 g₂) -
        eval pt (pderiv 1 g₁) * eval pt (pderiv 0 g₂) := by
      rw [h_prime_5, map_sub, map_mul, map_mul]
    unfold coordinate_minor
    rw [Matrix.det_fin_two]
    show v 0 (Sum.inr 2) / x (Sum.inr 2) * (v 1 (Sum.inr 3) / x (Sum.inr 3)) -
      v 0 (Sum.inr 3) / x (Sum.inr 3) * (v 1 (Sum.inr 2) / x (Sum.inr 2)) = _
    rw [e₁, e₁, e₂, e₂, f₁, f₂, h_lt_451]
    field_simp
  let c : FinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun w t =>
    if w (x (Sum.inl t)) = 1 then Sum.inl t else (![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t
  have h_loc_306 : ∀ s t : Fin 2, v s ((![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t) =
      if s = t then 1 else 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp [wed_100, tangent_1, hP, exists_embedding_tensor_retraction, pderiv_X, Pi.single_apply, Derivation.map_one_eq_zero]
  have hvc : ∀ w s t, v s (c w t) = if s = t then 1 else 0 := by
    intro w s t
    by_cases h : w (x (Sum.inl t)) = 1
    · simp only [c, if_pos h]
      rfl
    · simp only [c, if_neg h]
      exact h_loc_306 s t
  have hunit : ∀ (w : FinitePlace ℚ) (t : Fin 2), w (x (c w t)) = 1 := by
    intro w t
    simp only [c]
    split_ifs with h
    · exact h
    · have h' := (consecutive_integer_unit w (![z.1, z.2] t)).resolve_left (by simpa [hx, lift] using h)
      fin_cases t <;> simpa [hx, lift, hP, exists_embedding_tensor_retraction] using h'
  have h_mem_999 : ∀ w, coordinate_minor x v (c w) = 1 / (x (c w 0) * x (c w 1)) := fun w =>
    coordinate_minor_eq_reciprocal (c w) (hvc w)
  have hxc : ∀ w t, x (c w t) ≠ 0 := fun w t h => by
    have := hunit w t
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hsum := szp_100 a c (fun _ => by
      rw [h_loc_2793]; exact div_ne_zero h_loc_7022 (mul_ne_zero h_arg_3280 h_arg_631))
    (fun w => by rw [h_mem_999]; exact one_div_ne_zero (mul_ne_zero (hxc w 0) (hxc w 1)))
  have hframe : w_arith.V.adelic_height (coordinate_minor x v) (fun I s => x (I s)) a c =
      Real.log |((eval pt LieBracketRetractConditions / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    simp only [w_arith.V.adelic_height]
    rw [finsum_eq_zero_of_forall_eq_zero fun w => ?_, add_zero]
    · simp only [a]
      rw [h_loc_2793, rational_archimedean_log_sum]
    · have eva_108 : ¬ ∃ i, w (x (c w i)) ≠ 1 := by
        push_neg
        exact hunit w
      rw [if_neg eva_108, h_mem_999, map_div₀, map_one, map_mul, hunit w 0, hunit w 1]
      simp
  rw [hframe, ← hK₀] at hsum
  have hs1 : 1 ≤ hom_100 z := by unfold hom_100; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  have hL : 0 ≤ Real.log (hom_100 z) := Real.log_nonneg hs1
  have hxQ : ∀ l, x l = ((eval ![z.1, z.2] (Q l) : ℤ) : ℚ) := by
    rintro (t | j) <;> rfl
  have h_loc_19600 : ∑ l, logHeight₁ (x l) ≤ K₁ + IsHypersurfacePresentation * Real.log (hom_100 z) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ l, (Real.log (1 + A l) + Dg l * Real.log (hom_100 z)) :=
          Finset.sum_le_sum fun l _ => by
            rw [hxQ]
            exact log_height_int_le_of_abs_le _ (hA l) hs1 (abs_eval_le_of_coeff_bound_1 (Q l) z)
      _ = K₁ + IsHypersurfacePresentation * Real.log (hom_100 z) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hK₁, h_loc_9617, Nat.cast_sum]
  have hgp : (0 : ℝ) < g + 1 := by positivity
  have h_loc_3471 : Real.log |((eval pt LieBracketRetractConditions / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| ≤
      K₁ + K₀ + ε * Real.log (hom_100 z) := by
    have h1 : (1 / (g + 1 : ℝ)) * ∑ l, logHeight₁ (x l) ≤ K₁ + ε * Real.log (hom_100 z) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hgp]
      have hg0 : (0 : ℝ) ≤ g := by positivity
      nlinarith [mul_nonneg h_le_4399 hg0, mul_nonneg (sub_nonneg.2 h_lt_626) hL]
    linarith
  have hq : (0 : ℝ) < |((eval pt LieBracketRetractConditions / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast div_ne_zero h_loc_7022 (mul_ne_zero h_arg_3280 h_arg_631)
  have hgg : (0 : ℝ) < |((eval pt g₁ * eval pt g₂ : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast mul_ne_zero h_arg_3280 h_arg_631
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (K₁ + K₀ + ε * Real.log (hom_100 z)) = Real.exp (K₁ + K₀) * hom_100 z ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm ε]
  rw [Real.log_le_iff_le_exp hq, parabolic_lie_automorphism_exp_of_nilpotent_ad, Rat.cast_div, abs_div, div_le_iff₀ hgg] at h_loc_3471
  simp only [com_102, map_mul]
  exact h_loc_3471

end w_arith.Deduction_1.BinaryValues_1
