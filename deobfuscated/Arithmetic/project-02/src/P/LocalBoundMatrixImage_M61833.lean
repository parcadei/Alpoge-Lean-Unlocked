import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_extension_condition_holds_2

open Polynomial Polynomial.Bivariate

def polynomial_bound_transform {k : Type} [Field k] (g : k[X][X]) : k[X][X] := swap (derivative (swap g))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma polynomial_bound_transform_add (a b : k[X][X]) : polynomial_bound_transform (a + b) = polynomial_bound_transform a + polynomial_bound_transform b := by
  simp only [polynomial_bound_transform, map_add]

lemma polynomial_transform_mul (a b : k[X][X]) : polynomial_bound_transform (a * b) = a * polynomial_bound_transform b + polynomial_bound_transform a * b := by
  simp only [polynomial_bound_transform, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

lemma laurent_derivative_aeval (g : k[X][X]) (h : k[X]) :
    derivative (aeval g h) = aeval g (derivative h) * derivative g := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Polynomial.algebraMap_apply, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_pow, map_mul, map_natCast]
    ring

lemma derivative_coeff_aeval (g : k[X][X]) (h : k[X]) : polynomial_bound_transform (aeval g h) = aeval g (derivative h) * polynomial_bound_transform g := by
  simp only [polynomial_bound_transform, ← Polynomial.aeval_algHom_apply, laurent_derivative_aeval, map_mul, swap_swap_apply]

lemma aeval_aeval_monomial (t x : K) (n : ℕ) (p : k[X]) :
    aevalAeval t x (monomial n p) = aeval t p * x ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

lemma derivative_coeff_monomial (n : ℕ) (p : k[X]) : polynomial_bound_transform (monomial n p) = monomial n (derivative p) := by
  simp only [polynomial_bound_transform, swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, swap_map_C, swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

lemma differential_aeval_aeval (t x : K) (g : k[X][X]) :
    KaehlerDifferential.D k K (aevalAeval t x g) =
      aevalAeval t x (derivative g) • KaehlerDifferential.D k K x +
        aevalAeval t x (polynomial_bound_transform g) • KaehlerDifferential.D k K t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, polynomial_bound_transform_add, hp, hq, add_smul]
    abel
  | monomial n p =>
    rw [aeval_aeval_monomial, derivative_coeff_monomial, aeval_aeval_monomial, derivative_monomial,
      aeval_aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul K]
    rw [mul_assoc (aeval t p), mul_comm (x ^ n)]

end field_extension_condition_holds_2

namespace field_extension_condition_holds_2

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma polynomial_mem_adjoin_ratfunc_x (t x : K) (g : k[X][X]) :
    aevalAeval t x g ∈ Algebra.adjoin k ({t, x} : Set K) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [aeval_aeval_monomial]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton k t)

lemma exists_valuation_parameter_2 (t x a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) :
    ∃ g : k[X][X], aevalAeval t x g = a := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨C (Polynomial.X : k[X]), aevalAeval_X _ _⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨Polynomial.X, by rw [aevalAeval_Y, hy]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g + h, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g * h, map_mul _ _ _⟩

lemma mem_valuation_subring_of_mem_adjoin (t x : K) (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (ht : t ∈ W) (hx : x ∈ W) (a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) : a ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ht
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hx
  | algebraMap c => exact hW c
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

lemma adjoin_eq_top_of_consecutive_orders (t x : K) (W : ValuationSubring K)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K)) :
    IntermediateField.adjoin k⟮t⟯ {x} = ⊤ := by
  set E := IntermediateField.adjoin k⟮t⟯ {x}
  have hA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), a ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have := E.algebraMap_mem (AdjoinSimple.gen k y)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · rw [Set.mem_singleton_iff] at hy
        exact hy ▸ IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hW : ∀ y ∈ W, y ∈ E := by
    intro y hy
    obtain ⟨u, hu, wed_100, huy⟩ := hloc y hy
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at wed_100
    have : y = u * y / u := by field_simp
    rw [this]
    exact div_mem (hA _ huy) (hA _ hu)
  rw [eq_top_iff]
  intro y _
  rcases W.mem_or_inv_mem y with h | h
  · exact hW y h
  · simpa using inv_mem (hW _ h)

end field_extension_condition_holds_2

namespace field_extension_condition_holds_2

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma low (t x : K) (trace_bound_of_entry_bounds : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (htop : IntermediateField.adjoin k⟮t⟯ {x} = ⊤) (r : k[X][X])
    (hr : r.natDegree < Module.finrank k⟮t⟯ K) (h0 : aevalAeval t x r = 0) : r = 0 := by
  set ρ : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hρ : ∀ a, algebraMap k⟮t⟯ K (ρ a) = aeval t a := fun a => by
    simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra eva_108
    apply trace_bound_of_entry_bounds
    exact ⟨a, eva_108, by rw [← hρ, ha, map_zero]⟩
  have heval : ∀ r : k[X][X], aeval x (r.map ρ) = aevalAeval t x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
    | monomial n p => rw [Polynomial.map_monomial, aeval_monomial, aeval_aeval_monomial, hρ]
  have hint : IsIntegral k⟮t⟯ x := IsIntegral.of_finite _ _
  have exists_weighted_homogeneous_monic_relation : (minpoly k⟮t⟯ x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  apply Polynomial.map_injective ρ hinj
  rw [Polynomial.map_zero]
  by_contra eva_108
  have h1 := minpoly.degree_le_of_ne_zero k⟮t⟯ x eva_108 (by rw [heval, h0])
  have h2 := Polynomial.natDegree_le_natDegree h1
  have h3 : (r.map ρ).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
  omega

lemma local_bound_matrix_image (t x : K) (f : k[X][X]) (h_monic_17 : f.Monic) (eq_zero_of_rat_mul_integral : aevalAeval t x f = 0) (hf1 : f ≠ 1)
    (hei_109 : ∀ r : k[X][X], r.natDegree < f.natDegree → aevalAeval t x r = 0 → r = 0)
    (e : k[X][X]) (he : aevalAeval t x e = 0) : ∃ q, e = f * q := by
  refine ⟨e /ₘ f, ?_⟩
  have hsum := modByMonic_add_div e f
  have hm : e %ₘ f = 0 := by
    refine hei_109 _ (natDegree_modByMonic_lt e h_monic_17 hf1) ?_
    have h := congrArg (aevalAeval t x) hsum
    rwa [map_add, map_mul, he, eq_zero_of_rat_mul_integral, zero_mul, add_zero] at h
  rw [hm, zero_add] at hsum
  exact hsum.symm

end field_extension_condition_holds_2

namespace field_extension_condition_holds_2

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma jacobian_common_zero [PerfectField k] (t x : K) (W : ValuationSubring K) (f : k[X][X])
    (hW : ∀ c : k, algebraMap k K c ∈ W) (ht : t ∈ W) (hx : x ∈ W)
    (eq_zero_of_rat_mul_integral : aevalAeval t x f = 0)
    (exists_det_difference_representation : ∀ e, aevalAeval t x e = 0 → ∃ q, e = f * q)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K))
    [IsDiscreteValuationRing W]
    (hball : ∀ τ : K, (∀ g, g ∈ exists_ball_differentiable_scaled_chart k W τ ↔ W.valuation g ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (w_arith.SmoothCurve_1.Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W τ))))
    (hF : W.valuation (aevalAeval t x (derivative f)) < 1)
    (hG : W.valuation (aevalAeval t x (polynomial_bound_transform f)) < 1) : False := by
  classical
  set φ := aevalAeval (R := k) t x with hφ
  have h_loc_13066 : ∀ g, φ g ∈ W := fun g => mem_valuation_subring_of_mem_adjoin t x W hW ht hx _ (polynomial_mem_adjoin_ratfunc_x t x g)
  let h_loc_4348 : k[X][X] →+* W := φ.toRingHom.codRestrict W.toSubring (fun g => h_loc_13066 g)
  let ψ : k[X][X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp h_loc_4348
  have h_ne_zero_999 : ∀ g, ψ g = 0 ↔ W.valuation (φ g) < 1 := by
    intro g
    exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let δ : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W → k[X][X] →
      IsLocalRing.ResidueField W := fun α β g => α * ψ (polynomial_bound_transform g) + β * ψ (derivative g)
  have h_loc_2592 : ∀ α β a b, δ α β (a * b) = ψ a * δ α β b + ψ b * δ α β a := by
    intro α β a b
    simp only [δ, polynomial_transform_mul, derivative_mul, map_add, map_mul]
    ring
  have h_loc_25064 : ∀ α β a b, δ α β (a - b) = δ α β a - δ α β b := by
    intro α β a b
    simp only [δ, polynomial_bound_transform, map_sub]
    ring
  have h_loc_19618 : ∀ α β g (p : k[X]), δ α β (aeval g p) = ψ (aeval g (derivative p)) * δ α β g := by
    intro α β g p
    simp only [δ, derivative_coeff_aeval, laurent_derivative_aeval, map_mul]
    ring
  have h_loc_11906 : ∀ α β, δ α β f = 0 := by
    intro α β
    simp only [δ]
    rw [(h_ne_zero_999 _).2 hG, (h_ne_zero_999 _).2 hF]
    ring
  have h_loc_4232 : ψ f = 0 := (h_ne_zero_999 f).2 (by rw [eq_zero_of_rat_mul_integral, map_zero]; exact zero_lt_one)
  have h_loc_2049 : ∀ α β e, φ e = 0 → δ α β e = 0 := by
    intro α β e he
    obtain ⟨q, rfl⟩ := exists_det_difference_representation e he
    rw [h_loc_2592, h_loc_11906, h_loc_4232]
    ring
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨u, hu, huv, h_arg_1603⟩ := hloc (ϖ : K) ϖ.2
  obtain ⟨π, hπ⟩ := exists_valuation_parameter_2 t x _ h_arg_1603
  have h_loc_18684 : u ∈ W := mem_valuation_subring_of_mem_adjoin t x W hW ht hx u hu
  have h_loc_24827 : IsUnit (⟨u, h_loc_18684⟩ : W) := (W.valuation_eq_one_iff _).2 huv
  have h_irred_37 : Irreducible (h_loc_4348 π) := by
    have : h_loc_4348 π = ⟨u, h_loc_18684⟩ * ϖ := Subtype.ext hπ
    rw [this]
    exact (irreducible_isUnit_mul h_loc_24827).2 hϖ
  have h_ne_zero_614 : ψ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_irred_37.not_isUnit)
  have h_le_5094 : ∀ α β, δ α β π = 0 → ∀ e, ψ e = 0 → δ α β e = 0 := by
    intro α β uniformizer_ne_zero_1 e he
    have hmem : h_loc_4348 e ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 he
    rw [h_irred_37.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨v, wed_100, h_loc_23247, hvw⟩ := hloc (w : K) w.2
    obtain ⟨ũ, h_arg_4366⟩ := exists_valuation_parameter_2 t x v wed_100
    obtain ⟨ã, h_arg_2640⟩ := exists_valuation_parameter_2 t x _ hvw
    have h_loc_2686 : φ (ũ * e - π * ã) = 0 := by
      have hw' : (w : K) * φ π = φ e := congrArg Subtype.val hw
      rw [map_sub, map_mul, map_mul, h_arg_4366, h_arg_2640, ← hw']
      ring
    have h1 := h_loc_2049 α β _ h_loc_2686
    rw [h_loc_25064, h_loc_2592, h_loc_2592, he, h_ne_zero_614, uniformizer_ne_zero_1] at h1
    have eva_108 : ψ ũ ≠ 0 := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff _).2 ?_)
      show W.valuation (φ ũ) = 1
      rw [h_arg_4366]
      exact h_loc_23247
    have h2 : ψ ũ * δ α β e = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h2).resolve_left eva_108
  let _ : Algebra k (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap k k[X][X])).toAlgebra
  have h_loc_19569 : ∀ g (p : k[X]), ψ (aeval g p) = aeval (ψ g) p := by
    intro g p
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have halg : ∀ g, IsAlgebraic k (ψ g) := by
    intro g
    set τ := φ π
    have h_le_4907 : τ ≠ 0 := fun h => h_irred_37.ne_zero (Subtype.ext h)
    have hτ1 : W.valuation τ < 1 := (h_ne_zero_999 π).1 h_ne_zero_614
    obtain ⟨hb1, -⟩ := hball 1
    obtain ⟨h_loc_13544, hfd⟩ := hball τ
    have := hfd h_le_4907
    have hmem : ∀ p : k[X], aeval (φ g) p ∈ exists_ball_differentiable_scaled_chart k W 1 := by
      intro p
      rw [hb1, map_one, aeval_algHom_apply]
      exact (W.valuation_le_one_iff _).2 (h_loc_13066 _)
    let L : k[X] →ₗ[k] w_arith.SmoothCurve_1.Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W τ) :=
      ((exists_ball_differentiable_scaled_chart k W τ).submoduleOf (exists_ball_differentiable_scaled_chart k W 1)).mkQ ∘ₗ
        LinearMap.codRestrict (exists_ball_differentiable_scaled_chart k W 1) (aeval (φ g)).toLinearMap hmem
    have hL : ¬ Function.Injective L := by
      intro hinj
      have := Module.Finite.of_injective L hinj
      have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
      exact not_finite ℕ
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨p, hp, hp0⟩ := hL
    refine ⟨p, hp0, ?_⟩
    rw [← h_loc_19569, h_ne_zero_999, ← aeval_algHom_apply]
    have combine_arithmetic_bounds : aeval (φ g) p ∈ exists_ball_differentiable_scaled_chart k W τ :=
      (Submodule.Quotient.mk_eq_zero _ (x := (⟨aeval (φ g) p, hmem p⟩ : exists_ball_differentiable_scaled_chart k W 1))).1 hp
    exact lt_of_le_of_lt ((h_loc_13544 _).1 combine_arithmetic_bounds) hτ1
  have hsep : ∀ α β, δ α β π = 0 → ∀ g, δ α β g = 0 := by
    intro α β uniformizer_ne_zero_1 g
    have hint := (halg g).isIntegral
    have hps : (minpoly k (ψ g)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hp0 : ψ (aeval g (minpoly k (ψ g))) = 0 := by
      rw [h_loc_19569]
      exact minpoly.aeval k _
    have h1 := h_le_5094 α β uniformizer_ne_zero_1 _ hp0
    rw [h_loc_19618, h_loc_19569] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hps.aeval_derivative_ne_zero (minpoly.aeval k _))
  have hCX : ∀ α β, δ α β (C Polynomial.X) = α := by
    intro α β
    simp [δ, polynomial_bound_transform, swap_X]
  have hX : ∀ α β, δ α β Polynomial.X = β := by
    intro α β
    simp [δ, polynomial_bound_transform, swap_Y]
  have h1 : δ (ψ (derivative π)) (-ψ (polynomial_bound_transform π)) π = 0 := by
    simp only [δ]
    ring
  have hb : ψ (polynomial_bound_transform π) = 0 := by
    have := hsep _ _ h1 Polynomial.X
    rw [hX] at this
    exact neg_eq_zero.1 this
  have h2 : δ 1 0 π = 0 := by
    simp only [δ]
    rw [hb]
    ring
  have h3 := hsep 1 0 h2 (C Polynomial.X)
  rw [hCX] at h3
  exact one_ne_zero h3

end field_extension_condition_holds_2

theorem field_extension_condition_holds_2 : field_extension_condition_3 := by
  intro h_loc_3615 hPl k K _ _ _ _ h_loc_12620 t x W f polynomial_criterion_of_level_bounds hW h_le_4259 hxW h_monic_17 exists_weighted_homogeneous_monic_relation eq_zero_of_rat_mul_integral hloc s
  classical
  obtain ⟨hfin, -, hbij⟩ := h_loc_3615 k K h_loc_12620
  obtain ⟨-, -, -, h_loc_13247⟩ := hPl k K h_loc_12620
  obtain ⟨h_loc_6526, hball⟩ := h_loc_13247 W hW
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K := hfin t polynomial_criterion_of_level_bounds.1
  set F := Polynomial.aevalAeval t x (Polynomial.derivative f) with h_loc_13165
  set G := Polynomial.aevalAeval t x (field_extension_condition_holds_2.polynomial_bound_transform f) with h_loc_7129
  have hrel : F • KaehlerDifferential.D k K x + G • KaehlerDifferential.D k K t = 0 := by
    rw [← field_extension_condition_holds_2.differential_aeval_aeval, eq_zero_of_rat_mul_integral, map_zero]
  have h_loc_9617 : KaehlerDifferential.D k K t ≠ 0 := by
    intro h
    have := (hbij t polynomial_criterion_of_level_bounds).1 (a₁ := 1) (a₂ := 0) (by simp [h])
    exact one_ne_zero this
  have h_le_4083 := field_extension_condition_holds_2.mem_valuation_subring_of_mem_adjoin t x W hW h_le_4259 hxW
  have h_le_891 : F ∈ W := h_le_4083 _ (field_extension_condition_holds_2.polynomial_mem_adjoin_ratfunc_x t x _)
  have h_loc_8218 : G ∈ W := h_le_4083 _ (field_extension_condition_holds_2.polynomial_mem_adjoin_ratfunc_x t x _)
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at eq_zero_of_rat_mul_integral
  have htop := field_extension_condition_holds_2.adjoin_eq_top_of_consecutive_orders t x W hloc
  have exists_det_difference_representation := field_extension_condition_holds_2.local_bound_matrix_image t x f h_monic_17 eq_zero_of_rat_mul_integral hf1
    (fun r hr h0 => field_extension_condition_holds_2.low t x polynomial_criterion_of_level_bounds.1 htop r (exists_weighted_homogeneous_monic_relation ▸ hr) h0)
  have hsmooth : W ≠ ⊤ → ¬ (W.valuation F < 1 ∧ W.valuation G < 1) := by
    rintro eva_108 ⟨h1, h2⟩
    have := (h_loc_6526 eva_108).1
    exact field_extension_condition_holds_2.jacobian_common_zero t x W f hW h_le_4259 hxW eq_zero_of_rat_mul_integral exists_det_difference_representation hloc hball h1 h2
  have hz : W.valuation (0 : K) < 1 := by
    rw [map_zero]
    exact zero_lt_one
  constructor
  · intro hs
    by_cases h_ne_176 : W = ⊤
    · rw [h_ne_176]
      exact ValuationSubring.mem_top _
    have hF0 : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_smul, zero_add, smul_eq_zero] at hrel
      rcases hrel with hne_106 | hD
      · exact hsmooth h_ne_176 ⟨hF0 ▸ hz, hne_106 ▸ hz⟩
      · exact h_loc_9617 hD
    let ω := F⁻¹ • KaehlerDifferential.D k K t
    let N : Submodule k Ω[K⁄k] :=
      { carrier := {z | ∃ w ∈ W, z = w • ω}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
        zero_mem' := ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨algebraMap k K c * a, mul_mem (hW c) ha, ?_⟩
          rw [← smul_smul, algebraMap_smul] }
    have h_loc_12515 : ∀ w ∈ W, ∀ z ∈ N, w • z ∈ N := by
      rintro w hw _ ⟨a, ha, rfl⟩
      exact ⟨w * a, mul_mem hw ha, smul_smul _ _ _⟩
    have hDA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), KaehlerDifferential.D k K a ∈ N := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · refine ⟨F, h_le_891, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hF0, one_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨-G, neg_mem h_loc_8218, ?_⟩
          have h1 : F • KaehlerDifferential.D k K y = -(G • KaehlerDifferential.D k K t) :=
            eq_neg_of_add_eq_zero_left hrel
          calc KaehlerDifferential.D k K y
              = F⁻¹ • (F • KaehlerDifferential.D k K y) := by
                rw [smul_smul, inv_mul_cancel₀ hF0, one_smul]
            _ = -G • ω := by
                rw [h1, smul_neg, smul_smul, neg_smul, smul_smul, mul_comm]
      | algebraMap c => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb => simpa using N.add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [Derivation.leibniz]
        exact N.add_mem (h_loc_12515 a (h_le_4083 a ha') _ hb) (h_loc_12515 b (h_le_4083 b hb') _ ha)
    have h_loc_2549 : ∀ u ∈ W, KaehlerDifferential.D k K u ∈ N := by
      intro u hu
      obtain ⟨a, ha, hav, hau⟩ := hloc u hu
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hav
      have hai : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hav, inv_one])
      have : KaehlerDifferential.D k K u = a⁻¹ • (KaehlerDifferential.D k K (a * u) -
          u • KaehlerDifferential.D k K a) := by
        rw [Derivation.leibniz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]
      exact h_loc_12515 _ hai _ (N.sub_mem (hDA _ hau) (h_loc_12515 u hu _ (hDA a ha)))
    have hle : formsOn_1 k (W : Set K) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, u, hu, rfl⟩
      exact h_loc_12515 c hc _ (h_loc_2549 u hu)
    obtain ⟨w, hw, h_loc_23565⟩ := hle hs
    have hlo_119 : s = w * F⁻¹ := (hbij t polynomial_criterion_of_level_bounds).1 (by simp only; rw [h_loc_23565, smul_smul])
    rw [hlo_119, mul_assoc, inv_mul_cancel₀ hF0, mul_one]
    exact hw
  · intro hsF
    by_cases h_ne_176 : W = ⊤
    · exact Submodule.subset_span ⟨s, by rw [h_ne_176]; exact ValuationSubring.mem_top _, t, h_le_4259, rfl⟩
    have hunit : ∀ z ∈ W, ¬ W.valuation z < 1 → z⁻¹ ∈ W ∧ z ≠ 0 := by
      intro z hz hlt
      have h1 : W.valuation z = 1 :=
        le_antisymm ((W.valuation_le_one_iff z).2 hz) (not_lt.1 hlt)
      refine ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), ?_⟩
      rintro rfl
      simp at h1
    by_cases h_finite_128 : W.valuation F < 1
    · obtain ⟨h_ne_zero_631, hne_106⟩ := hunit G h_loc_8218 (fun h => hsmooth h_ne_176 ⟨h_finite_128, h⟩)
      have h1 : G • KaehlerDifferential.D k K t = -(F • KaehlerDifferential.D k K x) :=
        eq_neg_of_add_eq_zero_right hrel
      refine Submodule.subset_span ⟨-(s * F * G⁻¹), neg_mem (mul_mem hsF h_ne_zero_631), x, hxW, ?_⟩
      calc s • KaehlerDifferential.D k K t
          = (s * G⁻¹) • (G • KaehlerDifferential.D k K t) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hne_106, mul_one]
        _ = _ := by
            rw [h1, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
    · obtain ⟨hFi, hF0⟩ := hunit F h_le_891 h_finite_128
      refine Submodule.subset_span ⟨s * F * F⁻¹, mul_mem hsF hFi, t, h_le_4259, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hF0, mul_one]

end w_arith.SmoothCurve_1
