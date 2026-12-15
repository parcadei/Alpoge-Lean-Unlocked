module
public import P.AuxiliaryPolynomialRelations_M69152

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition

open Ari_102 Polynomial

namespace witt_linear_factorization_1

section DifferentialExactness

variable {R : Type} [CommRing R] {q : ℕ}

theorem binary_exponents_sum_eq_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem binary_exponent_ext {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem bivariate_specialization_eq_sum (G : MvPolynomial (Fin 2) R) :
    bivariate_specialization G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [bivariate_specialization, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeff_bivariate_specialization {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (bivariate_specialization G).coeff (d 1) = G.coeff d := by
  rw [bivariate_specialization_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb noe_100
    by_cases h1 : d 1 = b 1
    · exact absurd (binary_exponent_ext (by rw [binary_exponents_sum_eq_degree hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) noe_100
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem specialization_coeff_eq_zero {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (bivariate_specialization G).coeff j = 0 := by
  rw [bivariate_specialization_eq_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := binary_exponents_sum_eq_degree hG (MvPolynomial.mem_support_iff.1 hb)
  have eva_108 : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, eva_108]

theorem coeff_bivariate_specialization_top {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (bivariate_specialization G).coeff q = eval_bivariate G 0 1 := by
  have h := coeff_bivariate_specialization hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, eval_bivariate, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb noe_100
    have hsum := binary_exponents_sum_eq_degree hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => noe_100 (binary_exponent_ext (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem homogeneous_specialization_injective {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : bivariate_specialization G = bivariate_specialization H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeff_bivariate_specialization hG d hd, ← coeff_bivariate_specialization hH d hd, h]
  · have hne_106 : G.coeff d = 0 := by
      by_contra h'; exact hd (binary_exponents_sum_eq_degree hG h')
    have h_ne_zero_173 : H.coeff d = 0 := by
      by_contra h'; exact hd (binary_exponents_sum_eq_degree hH h')
    rw [hne_106, h_ne_zero_173]

theorem nat_degree_specialization_1 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : eval_bivariate G 0 1 ≠ 0) : (bivariate_specialization G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_bivariate_specialization_top hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => specialization_coeff_eq_zero hG hN

theorem homogeneous_prod_linear_forms_1 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem specialize_prod_linear_forms (c : R) (θ : Fin q → R) :
    bivariate_specialization (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [bivariate_specialization, map_prod, Polynomial.algebraMap_eq]

end DifferentialExactness

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem mem_span_prime_iff_coeff_zero (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem exists_witt_lift_of_simple_root (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have h_monic_17 : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_subset_79⟩ := HenselianRing.is_henselian _ h_monic_17 (WittVector.teichmuller p a) (by
      rw [mem_span_prime_iff_coeff_zero, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (mem_span_prime_iff_coeff_zero p _).1 h_subset_79
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end witt_linear_factorization_1

open witt_linear_factorization_1

theorem witt_linear_factorization : witt_linear_factorization_1 := by
  intro p _ q G _ hG hg h_loc_24364 u w hΔ hrel
  classical
  set f := bivariate_specialization G with h_arg_5757
  set φ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff
  have hg0 : eval_bivariate G 0 1 ≠ 0 := hg.ne_zero
  have exists_weighted_homogeneous_monic_relation : f.natDegree = q := nat_degree_specialization_1 hG hg0
  have hlead : f.leadingCoeff = eval_bivariate G 0 1 := by
    rw [leadingCoeff, exists_weighted_homogeneous_monic_relation, h_arg_5757, coeff_bivariate_specialization_top hG]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (eval_bivariate G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have h_loc_15043 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), exists_weighted_homogeneous_monic_relation]
  have hc : φ h_loc_24364 ≠ 0 := (hΔ.map φ).ne_zero
  have h_loc_16210 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ h_loc_24364) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ h_loc_24364)⁻¹ * u.map φ, Polynomial.C (φ h_loc_24364)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ h_loc_24364)⁻¹ * u.map φ * fb + Polynomial.C (φ h_loc_24364)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ h_loc_24364)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [h_loc_16210, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := PrimeLocalAnalysis.padic_matrix_set_transform p) (B := PrimeLocalAnalysis.padic_matrix_set_transform p) (p := fb)
    simpa [aroots, h_loc_15043] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → PrimeLocalAnalysis.padic_matrix_set_transform p := fun v => (e.symm v : PrimeLocalAnalysis.padic_matrix_set_transform p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have h_ne_zero_363 : fb ≠ 0 := fun h => by simp [h] at h_loc_15043; omega
  have scaled_root_bound : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots h_ne_zero_363).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have has_deriv_at_radial_eval : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) h_loc_16210
    simp only [eval_add, eval_mul, scaled_root_bound v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    exists_witt_lift_of_simple_root p f (by rw [hlead]; exact hg) (a v) (scaled_root_bound v) (has_deriv_at_radial_eval v)
  choose θ h_le_2273 h_loc_1157 using hL
  have h_ne_zero_1249 : (fun v => (θ v).coeff 0) = a := funext h_loc_1157
  have h_inj_78 : Function.Injective θ := fun v v' h => ha (by rw [← h_loc_1157, ← h_loc_1157, h])
  refine ⟨θ, by rw [h_ne_zero_1249]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map h_inj_78 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots eq_zero_of_rat_mul_integral).2 (h_le_2273 v)
  have h_le_7724 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [h_le_7724, ← exists_weighted_homogeneous_monic_relation]; exact card_roots' f)
  have hfac : f = Polynomial.C (eval_bivariate G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, h_le_7724, exists_weighted_homogeneous_monic_relation])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine homogeneous_specialization_injective hG (homogeneous_prod_linear_forms_1 _ θ) ?_
  rw [specialize_prod_linear_forms, ← h_arg_5757]
  exact hfac

end w_arith.ridout_form_condition
