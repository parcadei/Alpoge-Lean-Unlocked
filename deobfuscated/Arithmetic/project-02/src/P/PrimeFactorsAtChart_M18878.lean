import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField MvPolynomial

section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

private theorem coeff_single_mul_1 (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem degree_one_finsupp_eq_single {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]

end Linear

section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private theorem taylor_coeff_zero_1 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (taylor_hom_subst s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private def prime_factors_at_chart (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (taylor_hom_subst s P).coeff (Finsupp.single j 1)

private theorem prime_factors_at_origin (s : Fin r → 𝓞 F) : prime_factors_at_chart s 0 = 0 := by
  funext j
  simp [prime_factors_at_chart, taylor_hom_subst]

private theorem chart_derivation_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    prime_factors_at_chart s (P + Q) = prime_factors_at_chart s P + prime_factors_at_chart s Q := by
  funext j
  simp [prime_factors_at_chart, taylor_hom_subst]

private theorem chart_evaluation_sub (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    prime_factors_at_chart s (P - Q) = prime_factors_at_chart s P - prime_factors_at_chart s Q := by
  funext j
  simp [prime_factors_at_chart, taylor_hom_subst]

private theorem chart_derivation_mul (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    prime_factors_at_chart s (P * Q) = aeval s P • prime_factors_at_chart s Q + aeval s Q • prime_factors_at_chart s P := by
  funext j
  have hP := taylor_coeff_zero_1 s P
  have hQ := taylor_coeff_zero_1 s Q
  simp only [taylor_hom_subst] at hP hQ
  simp only [prime_factors_at_chart, taylor_hom_subst, map_mul, coeff_single_mul_1, hP, hQ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem chart_factors_of_variable (s : Fin r → 𝓞 F) (i : Fin r) : prime_factors_at_chart s (X i) = Pi.single i 1 := by
  funext j
  simp [prime_factors_at_chart, taylor_hom_subst, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]

private def chart_relation_submodule (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (prime_factors_at_chart s '' (witt_constraint_polynomials s : Set (MvPolynomial (Fin r) ℤ)))

private theorem prime_factors_eq_mod_chart (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (prime_factors_at_chart s P) : (Fin r → 𝓞 F) ⧸ chart_relation_submodule s) = Submodule.Quotient.mk (prime_factors_at_chart s Q) := by
  rw [Submodule.Quotient.eq, ← chart_evaluation_sub]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]

private def quotient_coordinate_derivation (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) :
    Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ chart_relation_submodule s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (prime_factors_at_chart s (Function.surjInv hs a))
      map_zero' := by
        rw [prime_factors_eq_mod_chart s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), prime_factors_at_origin]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← chart_derivation_add]
        refine prime_factors_eq_mod_chart s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [prime_factors_eq_mod_chart s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), chart_derivation_mul, ha, hb]

private theorem quotient_derivation_generator (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    quotient_coordinate_derivation s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← chart_factors_of_variable]
  exact prime_factors_eq_mod_chart s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)

private theorem exists_relation_of_mem (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (wed_100 : v ∈ chart_relation_submodule s) : ∃ P ∈ witt_constraint_polynomials s, prime_factors_at_chart s P = v := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, prime_factors_at_origin s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, chart_derivation_add s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [chart_derivation_mul, hQ, hP0, zero_smul, add_zero]

private theorem taylor_linear_congruence (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ witt_constraint_polynomials s)
    (δ : 𝓞 F) (i : Fin r) (h : prime_factors_at_chart s P = δ • Pi.single i 1) :
    polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [taylor_coeff_zero_1, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := degree_one_finsupp_eq_single (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [prime_factors_at_chart, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

end Gradient

theorem arithmetic_polynomial_condition_holds_2 : arithmetic_polynomial_condition_89 := by
  intro hK blo_104 F _ _ m δ x hδ r s hs
  have h_loc_14253 : ∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have h_loc_5765 : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ chart_relation_submodule s) := by
      rw [Submodule.Quotient.mk_smul, ← quotient_derivation_generator s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := exists_relation_of_mem s hs ((Submodule.Quotient.mk_eq_zero _).1 h_loc_5765)
    exact ⟨P, taylor_linear_congruence s hP δ i hg⟩
  obtain ⟨P, hP⟩ := blo_104 F r m s δ hs h_loc_14253 (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h

end w_arith.AllDegreesForm_1
