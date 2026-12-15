module
public import Q.ExistsBoundedCounterexampleCondition_M18194

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
namespace IntegralPolynomialTests
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def split_variable_equiv (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def exists_rational_intertwiner_of_weight_vanishing (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (split_variable_equiv y).toRingEquiv.toRingHom

theorem split_variable_map_eq (y : σ) (P : MvPolynomial σ k) :
    exists_rational_intertwiner_of_weight_vanishing y P = (split_variable_equiv y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl
theorem split_variable_self (y : σ) : exists_rational_intertwiner_of_weight_vanishing y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [split_variable_map_eq, split_variable_equiv, optionEquivLeft_X_none]
theorem split_variable_other {y u : σ} (h : u ≠ y) : exists_rational_intertwiner_of_weight_vanishing y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [split_variable_map_eq, split_variable_equiv, h, optionEquivLeft_X_some]
theorem split_variable_constant (y : σ) (a : k) : exists_rational_intertwiner_of_weight_vanishing y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [split_variable_map_eq, split_variable_equiv, optionEquivLeft_C]
theorem coeff_extract_variable (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [split_variable_map_eq, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases wed_100 : v = y
      · rw [wed_100, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, wed_100⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem mem_slice_support_imp {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, coeff_extract_variable] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem weighted_relation_coeff {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : weighted_polynomial_relation_1 w N P) (i : ℕ) :
    weighted_polynomial_relation_1 w (N - i * w y) ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i) := by
  intro b hb
  have := h _ (mem_slice_support_imp hb).2
  rw [weight_add_single] at this
  omega
theorem weighted_degree_coeff {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : le_support_weight w s P) (i : ℕ) :
    le_support_weight w (s - i * w y) ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i) := by
  intro b hb
  have := h _ (mem_slice_support_imp hb).2
  rw [weight_add_single] at this
  omega
theorem degree_mul_weight_le {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : weighted_polynomial_relation_1 w N P) :
    (exists_rational_intertwiner_of_weight_vanishing y P).natDegree * w y ≤ N := by
  by_cases h0 : exists_rational_intertwiner_of_weight_vanishing y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (mem_slice_support_imp (i := (exists_rational_intertwiner_of_weight_vanishing y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [weight_add_single] at this
  omega
theorem coeff_supported_lower_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (exists_rational_intertwiner_of_weight_vanishing y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v wed_100
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 wed_100
  obtain ⟨hby, hbs⟩ := mem_slice_support_imp hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have h_ne_zero_17 : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem as_polynomial_eq_constant_of_supported {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : exists_rational_intertwiner_of_weight_vanishing y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra eva_108
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 eva_108, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [coeff_extract_variable, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem nat_degree_split_variable (y : σ) (P : MvPolynomial σ k) :
    (exists_rational_intertwiner_of_weight_vanishing y P).natDegree = (split_variable_equiv y P).natDegree := by
  rw [split_variable_map_eq]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end IntegralPolynomialTests
end MultivariatePolynomial_2
