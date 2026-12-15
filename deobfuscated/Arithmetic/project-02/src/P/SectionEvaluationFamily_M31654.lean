module
public import P.Value_M26443
public import P.LocalFactorCongruence_M33268
public import P.ResultantEqAlgebraNorm_M63384

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace compatible_sections_subring

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem section_evaluation_family : ring_hom_family_condition fun o => (value_1 o : compatible_sections_subring F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem normalized_coeff_mem_sections (P D : (compatible_sections_subring F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (value_1 o)).leadingCoeff⁻¹ * P.map (value_1 o))).coeff i) ∈
      compatible_sections_subring F H := by
  refine mem_compatible_sections_of_piecewise (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun norm_bound_operator_action => ⟨fun o => (P.coeff norm_bound_operator_action.1).1 o * ((D.coeff norm_bound_operator_action.2).1 o)⁻¹,
      (compatible_sections_subring F H).mul_mem (P.coeff norm_bound_operator_action.1).2 (inv_mem_of_residue_ne_zero (D.coeff norm_bound_operator_action.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (value_1 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem nat_degree_shift_map_le (P : (compatible_sections_subring F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (value_1 o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem degree_condition_normalized {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    coeff_eq_one_and_nat_degree_le N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine degree_condition_of_monic ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem exists_local_quotient_1 (D P : (compatible_sections_subring F H)[X]) (hD : ∀ o, D.map (value_1 o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (value_1 o) = P.map (value_1 o)) :
    ∃ q : (compatible_sections_subring F H)[X], ∀ o, q.map (value_1 o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value_1 o)).natDegree
  have h_loc_8010 : ∀ o, coeff_eq_one_and_nat_degree_le D.natDegree (X ^ s o * (C (D.map (value_1 o)).leadingCoeff⁻¹ * D.map (value_1 o))) :=
    fun o => degree_condition_normalized (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := exists_bounded_nonzero_polynomial
    (fun o => X ^ s o * (C (D.map (value_1 o)).leadingCoeff⁻¹ * D.map (value_1 o))) _ (fun o => (h_loc_8010 o).2)
    (normalized_coeff_mem_sections D D s)
  obtain ⟨P', -, hP'⟩ := exists_bounded_nonzero_polynomial
    (fun o => X ^ s o * (C (D.map (value_1 o)).leadingCoeff⁻¹ * P.map (value_1 o))) (D.natDegree + P.natDegree)
    (fun o => (nat_degree_shift_map_le P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (normalized_coeff_mem_sections P D s)
  have h_monic_17 : coeff_eq_one_and_nat_degree_le D.natDegree D' := section_evaluation_family.projective_coordinate_polynomial_bound fun o => by
    rw [hD']
    exact h_loc_8010 o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ h_monic_17.monic_of_monic_specializations, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (h_loc_8010 o).monic_of_monic_specializations]

theorem exists_auxiliary_section_polynomial (D : (compatible_sections_subring F H)[X]) (hD : ∀ o, D.map (value_1 o) ≠ 0) :
    ∃ l : (compatible_sections_subring F H)[X], polynomial_degree_relation D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value_1 o)).natDegree
  obtain ⟨l, -, hl⟩ := exists_bounded_nonzero_polynomial
    (fun o => X ^ s o * (C (D.map (value_1 o)).leadingCoeff⁻¹ * (1 : (compatible_sections_subring F H)[X]).map (value_1 o)))
    (D.natDegree + (1 : (compatible_sections_subring F H)[X]).natDegree)
    (fun o => (nat_degree_shift_map_le 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (normalized_coeff_mem_sections 1 D s)
  refine ⟨l, section_evaluation_family.polynomial_condition_descends fun o => ?_⟩
  unfold polynomial_degree_relation
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (degree_condition_normalized (hD o) natDegree_map_le).1

private theorem compatible_section_specialization {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (compatible_sections_subring F H)[X][Y]} (hG : coeff_eq_one_and_nat_degree_le n G)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (G.map (mapRingHom (value_1 o)))) (D : (compatible_sections_subring F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (value_1 o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (value_1 o) ≠ 0 := by
  have := (hxy o).finite_dimensional_of_algebraic_subextension
  have hnorm := (hxy o).resultant_eq_algebra_norm (D.map (mapRingHom (value_1 o))) natDegree_map_le
  rw [(hG.map _).nat_degree_eq, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem plane_function_field_specialization {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (compatible_sections_subring F H)[X][Y]} (hG : coeff_eq_one_and_nat_degree_le n G)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (G.map (mapRingHom (value_1 o)))) (D E : (compatible_sections_subring F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (value_1 o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (exists_weighted_homogeneous_monic_relation : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (value_1 o)) - E.map (mapRingHom (value_1 o))) = 0) :
    ∃ q : (compatible_sections_subring F H)[X][Y], ∀ o, q.map (mapRingHom (value_1 o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := compatible_section_specialization hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (value_1 o)) =
      ((E * q) %ₘ G).map (mapRingHom (value_1 o)) := by
    intro o
    have h_le_351 : (G.map (mapRingHom (value_1 o))).Monic := (hG.map _).monic_of_monic_specializations
    rw [map_modByMonic _ hG.monic_of_monic_specializations]
    refine sub_eq_zero.1 ((hxy o).eq_zero_of_degree_lt_and_eval_zero ?_ ?_)
    · rw [(hG.map _).nat_degree_eq]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact exists_weighted_homogeneous_monic_relation o
      · exact (degree_modByMonic_lt _ h_le_351).trans_eq
          (by rw [degree_eq_natDegree h_le_351.ne_zero, (hG.map _).nat_degree_eq])
    · have hne_106 := (hxy o).aeval_eq_zero
      have h_ne_zero_368 := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (value_1 o)))) hpq
      have orbit_height := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (value_1 o))) (G.map (mapRingHom (value_1 o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, hne_106, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB orbit_height h_ne_zero_368 ⊢
      rw [orbit_height]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (value_1 o)))) * h_ne_zero_368 -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have h_loc_16179 : ∀ j, ∃ twisted_power_sum_condition : (compatible_sections_subring F H)[X], ∀ o, twisted_power_sum_condition.map (value_1 o) = (Q o).coeff j := fun j =>
    exists_local_quotient_1 _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose twisted_power_sum_condition h_ne_zero_254 using h_loc_16179
  refine ⟨∑ j ∈ Finset.range n, monomial j (twisted_power_sum_condition j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, h_ne_zero_254,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((exists_weighted_homogeneous_monic_relation o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem coprime_map_sub_transcendental {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, h_monic_49, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have h_lt_825 : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, h_lt_825]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ h_monic_49), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem resultant_affine_shift_ne_zero {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : coeff_eq_one_and_nat_degree_le m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : coeff_eq_one_and_nat_degree_le m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).nat_degree_eq
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine coprime_map_sub_transcendental _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem compatible_plane_presentation {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (compatible_sections_subring F H)[X][Y]} (hG : coeff_eq_one_and_nat_degree_le n G)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (G.map (mapRingHom (value_1 o)))) {π : (compatible_sections_subring F H)[X]}
    (hπ : coeff_eq_one_and_nat_degree_le m π) {b ρ ρ' : compatible_sections_subring F H} (hρ : ρ * ρ' = 1) (E : (compatible_sections_subring F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (value_1 o))) ≠ 0) :
    ∃ (U : (compatible_sections_subring F H)[X][Y]) (D : (compatible_sections_subring F H)[X]), (∀ o, D.map (value_1 o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := compatible_section_specialization hG hxy E hE
  set r := resultant G E n E.natDegree
  set h_loc_24273 : (compatible_sections_subring F H)[X][X] := π.map C - C (C ρ * X + C b)
  have h_loc_16457 : h_loc_24273.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant h_loc_24273 (r.map C) h_loc_16457 natDegree_map_le (Or.inl hm.ne')
  set w : (compatible_sections_subring F H)[X] := C ρ' * (π - C b)
  set φ : (compatible_sections_subring F H)[X][X] →+* (compatible_sections_subring F H)[X] := eval₂RingHom (compRingHom w) X
  have h_loc_18825 : ∀ s : (compatible_sections_subring F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have h_le_170 : ∀ s : (compatible_sections_subring F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have h_loc_16448 : φ h_loc_24273 = 0 := by
    have h_loc_17569 : C ρ * C ρ' = (1 : (compatible_sections_subring F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_loc_24273, map_sub, h_loc_18825, h_le_170, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * h_loc_17569
  have hcomp : (resultant h_loc_24273 (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, h_loc_16448, zero_mul, zero_add, h_loc_18825, h_le_170] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant h_loc_24273 (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : value_1 o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_loc_24273 (r.map C) m r.natDegree).map (value_1 o) =
        resultant ((π.map (value_1 o)).map C - C (C (value_1 o ρ) * X + C (value_1 o b)))
          ((r.map (value_1 o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_loc_24273, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact resultant_affine_shift_ne_zero hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end compatible_sections_subring

end w_arith.scalar_extension_condition_1
