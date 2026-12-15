import Mathlib

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.geometrically_integrally_closed.MvPolynomialExpansion

open MvPolynomial

section h_arg_4907

variable {L : Type} [Field L]

private def bivariate_monomial_weight (e : Fin 2 →₀ ℕ) : ℕ := e 0 + e 1

private def bivariate_vanishing_ideal (L : Type) [Field L] (k : ℕ) : Ideal (MvPolynomial (Fin 2) L) where
  carrier := {p | ∀ e : Fin 2 →₀ ℕ, bivariate_monomial_weight e < k → p.coeff e = 0}
  add_mem' {p q} hp hq e he := by
    have h1 := hp e he
    have h2 := hq e he
    simp [h1, h2]
  zero_mem' e _ := by simp
  smul_mem' c p hp e he := by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
    have h0 := DFunLike.congr_fun hu 0
    have h1 := DFunLike.congr_fun hu 1
    simp only [Finsupp.add_apply] at h0 h1
    rw [hp u.2 (by simp only [bivariate_monomial_weight] at he ⊢; omega), mul_zero]

private theorem mul_mem_order_filtration {a b : ℕ} {p q : MvPolynomial (Fin 2) L} (hp : p ∈ bivariate_vanishing_ideal L a)
    (hq : q ∈ bivariate_vanishing_ideal L b) : p * q ∈ bivariate_vanishing_ideal L (a + b) := by
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  have h0 := DFunLike.congr_fun hu 0
  have h1 := DFunLike.congr_fun hu 1
  simp only [Finsupp.add_apply] at h0 h1
  simp only [bivariate_monomial_weight] at he
  by_cases ha : bivariate_monomial_weight u.1 < a
  · rw [hp _ ha, zero_mul]
  · rw [hq _ (by simp only [bivariate_monomial_weight] at ha ⊢; omega), mul_zero]

private def bivariate_ideal (L : Type) [Field L] : Ideal (MvPolynomial (Fin 2) L) := Ideal.span (Set.range X)

private theorem ideal_pow_le_order_filtration (k : ℕ) : bivariate_ideal L ^ k ≤ bivariate_vanishing_ideal L k := by
  induction k with
  | zero => intro p _ e he; exact absurd he (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun p hp q hq => mul_mem_order_filtration (ih hp) ?_
    refine (Ideal.span_le.2 ?_) hq
    rintro _ ⟨i, rfl⟩ e he
    have he0 : e = 0 := by
      refine Finsupp.ext fun j => ?_
      simp only [bivariate_monomial_weight] at he
      fin_cases j <;> simp <;> omega
    subst he0
    simp

end h_arg_4907

section FirstOrder

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem leibniz_of_vanishes_on_ker_sq (χ : A →ₐ[L] L) (f : A →ₗ[L] L) (h1 : f 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f w = 0) (z w : A) :
    f (z * w) = χ z * f w + χ w * f z := by
  have hz : z - algebraMap L A (χ z) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have hw : w - algebraMap L A (χ w) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have hm := h2 _ (pow_two (RingHom.ker χ) ▸ Ideal.mul_mem_mul hz hw)
  have e : (z - algebraMap L A (χ z)) * (w - algebraMap L A (χ w)) =
      z * w - χ z • w - χ w • z + (χ z * χ w) • (1 : A) := by
    simp only [Algebra.smul_def, map_mul, mul_one]; ring
  rw [e] at hm
  simp only [map_add, map_sub, map_smul, h1, smul_eq_mul, mul_zero, add_zero] at hm
  linear_combination hm

private theorem exists_linear_form_separating_submodule {W : Submodule L A} {v : A} (wed_100 : v ∉ W) :
    ∃ f : A →ₗ[L] L, f v = 1 ∧ ∀ w ∈ W, f w = 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem wed_100 inferInstance
  refine ⟨(f v)⁻¹ • f, by simp [hf], fun w hw => ?_⟩
  have h : f w ∈ Submodule.map f W := Submodule.mem_map_of_mem hw
  rw [hW, Submodule.mem_bot] at h
  simp [h]

private theorem exists_separating_linear_forms (χ : A →ₐ[L] L) {u₁ finite_index_system_data : A} (hu₁ : u₁ ∈ RingHom.ker χ)
    (hu₂ : finite_index_system_data ∈ RingHom.ker χ) (h_arg_2993 : u₁ ∉ RingHom.ker χ ^ 2)
    (h_arg_3223 : finite_index_system_data ∉ Ideal.span {u₁} ⊔ RingHom.ker χ ^ 2) :
    ∃ f₁ f₂ : A →ₗ[L] L, (f₁ 1 = 0 ∧ f₂ 1 = 0) ∧ (∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) ∧
      f₁ u₁ = 1 ∧ f₁ finite_index_system_data = 0 ∧ f₂ u₁ = 0 ∧ f₂ finite_index_system_data = 1 := by
  have hsq : ∀ w ∈ RingHom.ker χ ^ 2, χ w = 0 := fun w hw =>
    RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero hw)
  have hχ : ∀ {c d : L} {v w : A}, v ∈ RingHom.ker χ → w ∈ RingHom.ker χ ^ 2 →
      χ (c • (1 : A) + d • v + w) = c := by
    intro c d v w wed_100 hw
    simp [RingHom.mem_ker.1 wed_100, hsq w hw]
  have aeval_smul_of_homogeneous_2 : ∀ (d : L) (v : A), d • v ∈ Ideal.span {v} := fun d v => by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)
  have h₁ : u₁ ∉ Submodule.span L {(1 : A), finite_index_system_data} ⊔ (RingHom.ker χ ^ 2).restrictScalars L := by
    intro h
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [Submodule.restrictScalars_mem] at hw
    have hc : c = 0 := by
      have := hχ (c := c) (d := d) hu₂ hw
      rw [hyw, RingHom.mem_ker.1 hu₁] at this
      exact this.symm
    subst hc
    by_cases hd : d = 0
    · subst hd
      apply h_arg_2993
      rw [← hyw]; simpa using hw
    · apply h_arg_3223
      have : finite_index_system_data = d⁻¹ • u₁ + (-d⁻¹) • w := by
        rw [← hyw]; simp [smul_add, smul_smul, hd]
      rw [this]
      exact Submodule.add_mem_sup (aeval_smul_of_homogeneous_2 _ _) (by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hw)
  have h₂ : finite_index_system_data ∉ Submodule.span L {(1 : A), u₁} ⊔ (RingHom.ker χ ^ 2).restrictScalars L := by
    intro h
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [Submodule.restrictScalars_mem] at hw
    have hc : c = 0 := by
      have := hχ (c := c) (d := d) hu₁ hw
      rw [hyw, RingHom.mem_ker.1 hu₂] at this
      exact this.symm
    subst hc
    apply h_arg_3223
    rw [← hyw, zero_smul, zero_add]
    exact Submodule.add_mem_sup (aeval_smul_of_homogeneous_2 _ _) hw
  obtain ⟨f₁, hf₁, hW₁⟩ := exists_linear_form_separating_submodule h₁
  obtain ⟨f₂, hf₂, hW₂⟩ := exists_linear_form_separating_submodule h₂
  have mem₁ : ∀ v ∈ ({(1 : A), finite_index_system_data} : Set A), f₁ v = 0 := fun v wed_100 =>
    hW₁ v (Submodule.mem_sup_left (Submodule.subset_span wed_100))
  have mem₂ : ∀ v ∈ ({(1 : A), u₁} : Set A), f₂ v = 0 := fun v wed_100 =>
    hW₂ v (Submodule.mem_sup_left (Submodule.subset_span wed_100))
  refine ⟨f₁, f₂, ⟨mem₁ 1 (by simp), mem₂ 1 (by simp)⟩, fun w hw => ⟨hW₁ w
    (Submodule.mem_sup_right hw), hW₂ w (Submodule.mem_sup_right hw)⟩, hf₁, mem₁ finite_index_system_data (by simp),
    mem₂ u₁ (by simp), hf₂⟩

private def bivariate_linear_lift (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) : A →ₗ[L] MvPolynomial (Fin 2) L :=
  Algebra.linearMap L (MvPolynomial (Fin 2) L) ∘ₗ χ.toLinearMap + f₁.smulRight (X 0) + f₂.smulRight (X 1)

private theorem affine_polynomial_eq (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (z : A) :
    bivariate_linear_lift χ f₁ f₂ z = C (χ z) + (f₁ z • X 0 + f₂ z • X 1) := by
  simp [bivariate_linear_lift, MvPolynomial.algebraMap_eq, add_assoc]

private def first_order_pair_hom (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) :
    A →ₐ[L] MvPolynomial (Fin 2) L ⧸ bivariate_ideal L ^ 2 :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ L (bivariate_ideal L ^ 2)).toLinearMap ∘ₗ bivariate_linear_lift χ f₁ f₂)
    (by simp [affine_polynomial_eq, h1.1, h1.2])
    (by
      intro z w
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, ← map_mul]
      rw [Ideal.Quotient.eq]
      have hD : ∀ v : A, f₁ v • X 0 + f₂ v • X 1 ∈ bivariate_ideal L := fun v =>
        Ideal.add_mem _ (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩))
      have key : bivariate_linear_lift χ f₁ f₂ (z * w) - bivariate_linear_lift χ f₁ f₂ z * bivariate_linear_lift χ f₁ f₂ w =
          -((f₁ z • X 0 + f₂ z • X 1) * (f₁ w • X 0 + f₂ w • X 1)) := by
        simp only [affine_polynomial_eq, leibniz_of_vanishes_on_ker_sq χ f₁ h1.1 (fun v wed_100 => (h2 v wed_100).1),
          leibniz_of_vanishes_on_ker_sq χ f₂ h1.2 (fun v wed_100 => (h2 v wed_100).2), smul_eq_C_mul, map_add, map_mul]
        ring
      rw [key]
      exact (Ideal.neg_mem_iff _).2 (pow_two (bivariate_ideal L) ▸ Ideal.mul_mem_mul (hD z) (hD w)))

private theorem first_order_pair_hom_apply (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) (z : A) :
    first_order_pair_hom χ f₁ f₂ h1 h2 z = Ideal.Quotient.mk _ (C (χ z) + (f₁ z • X 0 + f₂ z • X 1)) := by
  simp [first_order_pair_hom, affine_polynomial_eq]

end FirstOrder

section Lift

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem surjective_of_nilpotent_lifting {B : Type} [CommRing B] [Algebra L B] (ψ : A →ₐ[L] B)
    (n : Ideal B) (N : ℕ) (hN : n ^ N = ⊥) (hbase : ∀ e : B, ∃ z, e - ψ z ∈ n ^ 2) :
    Function.Surjective ψ := by
  have has_maximal_galois_displacement : ∀ e ∈ n, ∃ z, ψ z ∈ n ∧ e - ψ z ∈ n ^ 2 := by
    intro e he
    obtain ⟨z, hz⟩ := hbase e
    refine ⟨z, ?_, hz⟩
    have := sub_mem he (Ideal.pow_le_self two_ne_zero hz)
    rwa [sub_sub_cancel] at this
  have Q : ∀ k, 1 ≤ k → ∀ e ∈ n ^ k, ∃ z, ψ z ∈ n ^ k ∧ e - ψ z ∈ n ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro e he; rw [pow_one] at he ⊢; exact has_maximal_galois_displacement e he
    | succ k hk ih =>
      intro e he
      rw [pow_succ'] at he
      refine Submodule.mul_induction_on he ?_ ?_
      · intro i hi j hj
        obtain ⟨sum_imaginary_smul_eq, hzi, h_mem_85⟩ := has_maximal_galois_displacement i hi
        obtain ⟨coordinate_mul_j_mem_adjoin, h_loc_114, h_arg_1772⟩ := ih j hj
        refine ⟨sum_imaginary_smul_eq * coordinate_mul_j_mem_adjoin, ?_, ?_⟩
        · rw [map_mul, pow_succ']; exact Ideal.mul_mem_mul hzi h_loc_114
        · have e1 : i * j - ψ (sum_imaginary_smul_eq * coordinate_mul_j_mem_adjoin) = ψ sum_imaginary_smul_eq * (j - ψ coordinate_mul_j_mem_adjoin) + (i - ψ sum_imaginary_smul_eq) * j := by rw [map_mul]; ring
          rw [e1]
          refine add_mem ?_ ?_
          · have := Ideal.mul_mem_mul hzi h_arg_1772
            rwa [← pow_succ'] at this
          · have := Ideal.mul_mem_mul h_mem_85 hj
            rwa [← pow_add, show 2 + k = k + 1 + 1 by omega] at this
      · rintro a b ⟨norm_sub_real_le_one_add_im, ha, ha'⟩ ⟨analytic_action_of_algebraic_data, hb, hb'⟩
        refine ⟨norm_sub_real_le_one_add_im + analytic_action_of_algebraic_data, by rw [map_add]; exact add_mem ha hb, ?_⟩
        rw [map_add, show a + b - (ψ norm_sub_real_le_one_add_im + ψ analytic_action_of_algebraic_data) = a - ψ norm_sub_real_le_one_add_im + (b - ψ analytic_action_of_algebraic_data) by ring]
        exact add_mem ha' hb'
  have chain : ∀ k, ∀ e : B, ∃ z, e - ψ z ∈ n ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro e; obtain ⟨z, hz⟩ := hbase e; exact ⟨z, Ideal.pow_le_pow_right (by omega) hz⟩
    | succ k ih =>
      intro e
      obtain ⟨z, hz⟩ := ih e
      obtain ⟨z', -, hz'⟩ := Q (k + 1) (by omega) _ hz
      refine ⟨z + z', ?_⟩
      rwa [map_add, ← sub_sub]
  intro e
  obtain ⟨z, hz⟩ := chain N e
  have : e - ψ z ∈ n ^ N := Ideal.pow_le_pow_right (by omega) hz
  rw [hN, Ideal.mem_bot, sub_eq_zero] at this
  exact ⟨z, this.symm⟩

private theorem quotient_finrank_lower_bound (K : ℕ)
    [Module.Finite L (MvPolynomial (Fin 2) L ⧸ bivariate_ideal L ^ (2 * K))] :
    K * K ≤ Module.finrank L (MvPolynomial (Fin 2) L ⧸ bivariate_ideal L ^ (2 * K)) := by
  let e : Fin K × Fin K → (Fin 2 →₀ ℕ) := fun weighted_polynomial_degree =>
    Finsupp.single 0 (weighted_polynomial_degree.1 : ℕ) + Finsupp.single 1 (weighted_polynomial_degree.2 : ℕ)
  have he0 : ∀ weighted_polynomial_degree, e weighted_polynomial_degree 0 = weighted_polynomial_degree.1 := by intro weighted_polynomial_degree; simp [e]
  have he1 : ∀ weighted_polynomial_degree, e weighted_polynomial_degree 1 = weighted_polynomial_degree.2 := by intro weighted_polynomial_degree; simp [e]
  have hinj : ∀ weighted_polynomial_degree h_arg_10294, e weighted_polynomial_degree = e h_arg_10294 ↔ weighted_polynomial_degree = h_arg_10294 := by
    refine fun weighted_polynomial_degree h_arg_10294 => ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [he0, he0] at h0
    rw [he1, he1] at h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  let Λ₀ : MvPolynomial (Fin 2) L →ₗ[L] (Fin K × Fin K → L) :=
    LinearMap.pi fun weighted_polynomial_degree => MvPolynomial.lcoeff L (e weighted_polynomial_degree)
  have h_le_7423 : (bivariate_ideal L ^ (2 * K)).restrictScalars L ≤ LinearMap.ker Λ₀ := by
    intro p hp
    rw [Submodule.restrictScalars_mem] at hp
    have hp' := ideal_pow_le_order_filtration (2 * K) hp
    rw [LinearMap.mem_ker]
    funext weighted_polynomial_degree
    have := hp' (e weighted_polynomial_degree) (by
      simp only [bivariate_monomial_weight, he0, he1]
      omega)
    simpa [Λ₀] using this
  let Λ : (MvPolynomial (Fin 2) L ⧸ bivariate_ideal L ^ (2 * K)) →ₗ[L] (Fin K × Fin K → L) :=
    ((bivariate_ideal L ^ (2 * K)).restrictScalars L).liftQ Λ₀ h_le_7423 ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv L (bivariate_ideal L ^ (2 * K))).symm.toLinearMap
  have hsurj : Function.Surjective Λ := by
    intro v
    refine ⟨Submodule.Quotient.mk (∑ weighted_polynomial_degree, v weighted_polynomial_degree • monomial (e weighted_polynomial_degree) (1 : L)), ?_⟩
    funext h_arg_10294
    simp only [Λ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
    simp [Λ₀, MvPolynomial.coeff_monomial, hinj]
  have := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at this

end Lift

section Main

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem cotangent_dual_independence_criterion [Algebra.FormallySmooth L A] (χ : A →ₐ[L] L) (x : A)
    (hx : x ∈ RingHom.ker χ) {u₁ finite_index_system_data : A} (hu₁ : u₁ ∈ RingHom.ker χ) (hu₂ : finite_index_system_data ∈ RingHom.ker χ)
    (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0) (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0)
    (h_loc_5274 : f₁ u₁ = 1) (h12 : f₁ finite_index_system_data = 0) (h21 : f₂ u₁ = 0) (h_loc_5346 : f₂ finite_index_system_data = 1) (K : ℕ) (hK : 0 < K)
    [Module.Finite L (A ⧸ Ideal.span {x ^ (2 * K)})] :
    K * K ≤ Module.finrank L (A ⧸ Ideal.span {x ^ (2 * K)}) := by
  set N := 2 * K with h_loc_22791
  set n := bivariate_ideal L
  let φ := first_order_pair_hom χ f₁ f₂ h1 h2
  have hle : n ^ N ≤ n ^ 2 := Ideal.pow_le_pow_right (by omega)
  let g := Ideal.Quotient.factorₐ L hle
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.factorₐ_apply_mk L hle p⟩
  set power_bounds_of_rank_le := n.map (Ideal.Quotient.mk (n ^ N))
  have hnB : power_bounds_of_rank_le ^ N = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have exists_det_difference_representation : ∀ b, g b = 0 → b ∈ power_bounds_of_rank_le ^ 2 := by
    intro b hb
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem] at hb
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hb
  have hnil : IsNilpotent (RingHom.ker g) := by
    refine ⟨N, ?_⟩
    rw [Submodule.zero_eq_bot, ← le_bot_iff, ← hnB]
    exact Ideal.pow_right_mono (fun b hb => Ideal.pow_le_self two_ne_zero (exists_det_difference_representation b hb)) N
  let ψ := Algebra.FormallySmooth.liftOfSurjective φ g hg hnil
  have hψ : ∀ z, g (ψ z) = φ z := Algebra.FormallySmooth.liftOfSurjective_apply φ g hg hnil
  have h_loc_6306 : ∀ i : Fin 2, ∃ z, φ z = Ideal.Quotient.mk _ (X i) := by
    intro i
    fin_cases i
    · refine ⟨u₁, ?_⟩
      simp [φ, first_order_pair_hom_apply, RingHom.mem_ker.1 hu₁, h_loc_5274, h21]
    · refine ⟨finite_index_system_data, ?_⟩
      simp [φ, first_order_pair_hom_apply, RingHom.mem_ker.1 hu₂, h12, h_loc_5346]
  have hφ : Function.Surjective φ := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap L A c, ?_⟩
      rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    | add p q hp hq =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := hq
      exact ⟨z + w, by rw [map_add, hz, hw, map_add]⟩
    | mul_X p i hp =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := h_loc_6306 i
      exact ⟨z * w, by rw [map_mul, hz, hw, map_mul]⟩
  have hbase : ∀ e, ∃ z, e - ψ z ∈ power_bounds_of_rank_le ^ 2 := by
    intro e
    obtain ⟨z, hz⟩ := hφ (g e)
    exact ⟨z, exists_det_difference_representation _ (by rw [map_sub, hψ, hz, sub_self])⟩
  have hsurj : Function.Surjective ψ := surjective_of_nilpotent_lifting ψ power_bounds_of_rank_le N hnB hbase
  have h_loc_18357 : ψ x ∈ power_bounds_of_rank_le := by
    set d := Ideal.Quotient.mk (n ^ N) (f₁ x • X 0 + f₂ x • X 1)
    have hd : d ∈ power_bounds_of_rank_le := Ideal.mem_map_of_mem _ (Ideal.add_mem _
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩)))
    have h0 : g (ψ x - d) = 0 := by
      rw [map_sub, hψ]
      simp [φ, d, g, first_order_pair_hom_apply, RingHom.mem_ker.1 hx]
      exact sub_self _
    have := add_mem (Ideal.pow_le_self two_ne_zero (exists_det_difference_representation _ h0)) hd
    rwa [sub_add_cancel] at this
  have h_loc_6434 : ψ (x ^ N) = 0 := by
    rw [map_pow, ← Ideal.mem_bot, ← hnB]
    exact Ideal.pow_mem_pow h_loc_18357 N
  have hI : ∀ b ∈ Ideal.span {x ^ N}, ψ b = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_mul, h_loc_6434, mul_zero]
  let θ := Ideal.Quotient.liftₐ (Ideal.span {x ^ N}) ψ hI
  have hθ : Function.Surjective θ := by
    intro e
    obtain ⟨z, rfl⟩ := hsurj e
    exact ⟨Ideal.Quotient.mkₐ L (Ideal.span {x ^ N}) z,
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span {x ^ N}) ψ hI) z⟩
  have : Module.Finite L (MvPolynomial (Fin 2) L ⧸ bivariate_ideal L ^ (2 * K)) :=
    Module.Finite.of_surjective θ.toLinearMap hθ
  exact (quotient_finrank_lower_bound K).trans
    (LinearMap.finrank_le_finrank_of_surjective (f := θ.toLinearMap) hθ)

theorem exists_kernel_element_of_rank_bound [Algebra.FormallySmooth L A] (χ : A →ₐ[L] L)
    (x : A) (hx : x ∈ RingHom.ker χ) (a : ℕ)
    (hN : ∀ N : ℕ, 0 < N → Module.Finite L (A ⧸ Ideal.span {x ^ N}) ∧
      Module.finrank L (A ⧸ Ideal.span {x ^ N}) ≤ N * a) :
    ∃ y ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2 := by
  by_contra H
  simp only [not_exists, not_and] at H
  obtain ⟨u₁, hu₁, h_arg_2993⟩ := SetLike.not_le_iff_exists.1 (H 0 (zero_mem _))
  rw [Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq] at h_arg_2993
  obtain ⟨finite_index_system_data, hu₂, h_arg_3223⟩ := SetLike.not_le_iff_exists.1 (H u₁ hu₁)
  obtain ⟨f₁, f₂, h1, h2, h_loc_5274, h12, h21, h_loc_5346⟩ := exists_separating_linear_forms χ hu₁ hu₂ h_arg_2993 h_arg_3223
  obtain ⟨hfin, hrank⟩ := hN (2 * (2 * a + 1)) (by omega)
  have := cotangent_dual_independence_criterion χ x hx hu₁ hu₂ f₁ f₂ h1 h2 h_loc_5274 h12 h21 h_loc_5346 (2 * a + 1)
    (by omega)
  nlinarith

end Main

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.geometrically_integrally_closed.MvPolynomialExpansion
