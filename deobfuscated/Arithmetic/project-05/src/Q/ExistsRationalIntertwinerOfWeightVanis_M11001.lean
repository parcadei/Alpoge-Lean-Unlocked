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
  simp [split_variable_map_eq, split_variable_equiv]

theorem split_variable_other {y u : σ} (h : u ≠ y) : exists_rational_intertwiner_of_weight_vanishing y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [split_variable_map_eq, split_variable_equiv, Equiv.optionSubtypeNe_symm_of_ne h]

theorem split_variable_constant (y : σ) (a : k) : exists_rational_intertwiner_of_weight_vanishing y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [split_variable_map_eq, split_variable_equiv]

theorem coeff_extract_variable (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [split_variable_map_eq, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with has_matrix_derivative_at_ratio
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [split_variable_equiv, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [has_matrix_derivative_at_ratio, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem mem_slice_support_imp {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_extract_variable] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem weighted_relation_coeff {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : weighted_polynomial_relation_1 w N P) (i : ℕ) :
    weighted_polynomial_relation_1 w (N - i * w y) ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i) := by
  intro b hb
  have h1 := h _ (mem_slice_support_imp hb).2
  rw [weight_add_single] at h1
  omega

theorem weighted_degree_coeff {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : le_support_weight w s P) (i : ℕ) :
    le_support_weight w (s - i * w y) ((exists_rational_intertwiner_of_weight_vanishing y P).coeff i) := by
  intro b hb
  have h1 := h _ (mem_slice_support_imp hb).2
  rw [weight_add_single] at h1
  omega

theorem degree_mul_weight_le {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : weighted_polynomial_relation_1 w N P) :
    (exists_rational_intertwiner_of_weight_vanishing y P).natDegree * w y ≤ N := by
  by_cases h0 : exists_rational_intertwiner_of_weight_vanishing y P = 0
  · simp [h0]
  have hl : (exists_rational_intertwiner_of_weight_vanishing y P).coeff (exists_rational_intertwiner_of_weight_vanishing y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (mem_slice_support_imp hb).2
  rw [weight_add_single] at h1
  omega

theorem coeff_supported_lower_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (exists_rational_intertwiner_of_weight_vanishing y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, valuation_polynomial_data⟩ := hu
  obtain ⟨hby, hb2⟩ := mem_slice_support_imp hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp valuation_polynomial_data) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at valuation_polynomial_data ⊢
    simp [Ne.symm huy, valuation_polynomial_data]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem as_polynomial_eq_constant_of_supported {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : exists_rational_intertwiner_of_weight_vanishing y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (exists_rational_intertwiner_of_weight_vanishing y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [split_variable_constant]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [split_variable_other hu]
  exact congrArg (fun f => f c') this

theorem nat_degree_split_variable (y : σ) (P : MvPolynomial σ k) :
    (exists_rational_intertwiner_of_weight_vanishing y P).natDegree = (split_variable_equiv y P).natDegree := by
  rw [split_variable_map_eq]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end IntegralPolynomialTests
end MultivariatePolynomial_2
