import P.AnalyticLocalSection_M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ProjectiveVarieties_1
namespace PolynomialMapComposition
open Module
variable {N : ℕ} {L : Type} [Field L]
theorem comp {l : is_polynomial_map N L} (hl : l.IsHomogeneous 1) (k : ℕ) (c : is_polynomial_map N L) : homogeneousComponent (k + 1) (l * c) = l * homogeneousComponent k c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α a =>
    have h : (monomial α a : is_polynomial_map N L).IsHomogeneous α.degree := isHomogeneous_monomial a rfl
    rw [homogeneousComponent_of_mem (hl.mul h), homogeneousComponent_of_mem h]
    by_cases e : k = α.degree
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
theorem split {I : Ideal (is_polynomial_map N L)} (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {l f : is_polynomial_map N L} (hl : l.IsHomogeneous 1) {k : ℕ} (hf : f.IsHomogeneous (k + 1)) (h : f ∈ I ⊔ Ideal.span {l}) :
    ∃ c : is_polynomial_map N L, c.IsHomogeneous k ∧ f - l * c ∈ I := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
  have := congrArg (homogeneousComponent (k + 1)) e
  rw [map_add, comp hl, homogeneousComponent_of_mem hf, ite_eq_left rfl] at this
  exact ⟨_, homogeneousComponent_isHomogeneous k c, (eq_sub_of_add_eq this) ▸ hI a ha _⟩
theorem dim {U : Type} [AddCommGroup U] [Module L U] (f : U →ₗ[L] U) (hf : Function.Injective f ∨ f = 0) (V W : Submodule L U) [FiniteDimensional L V] [FiniteDimensional L W] :
    finrank L ↥(W ⊔ V.map f) + finrank L ↥(V ⊓ W.comap f) = finrank L W + finrank L V := by
  rcases hf with hf | rfl
  · rw [(Submodule.equivMapOfInjective f hf (V ⊓ W.comap f)).finrank_eq, (Submodule.equivMapOfInjective f hf V).finrank_eq, ← Submodule.map_inf_eq_map_inf_comap, inf_comm,
      Submodule.finrank_sup_add_finrank_inf_eq]
  · rw [Submodule.map_zero, Submodule.comap_zero, sup_bot_eq, inf_top_eq]
theorem fderiv_block_component (I : Ideal (is_polynomial_map N L)) (k : ℕ) : FiniteDimensional L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree (Fin N) L k) fun _ h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h.2)
theorem addition_formula_derivatives {I : Ideal (is_polynomial_map N L)} (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {l : is_polynomial_map N L} (hl : l.IsHomogeneous 1) (k : ℕ) :
    (∀ f : is_polynomial_map N L, f.IsHomogeneous k → l * f ∈ I → f ∈ I) ↔ ideal_degree_count (I ⊔ Ideal.span {l}) (k + 1) + ideal_degree_count I k = ideal_degree_count I (k + 1) + ideal_degree_count (⊤ : Ideal (is_polynomial_map N L)) k := by
  have _i := fderiv_block_component I (k + 1)
  have _j := fderiv_block_component (⊤ : Ideal (is_polynomial_map N L)) k
  have hm : ∀ f : is_polynomial_map N L, f.IsHomogeneous k → (l * f).IsHomogeneous (k + 1) := fun f h => add_comm 1 k ▸ hl.mul h
  have h1 := dim (LinearMap.mulLeft L l) ((eq_or_ne l 0).symm.imp (fun h => mul_right_injective₀ h) fun h => by rw [h, LinearMap.mulLeft_zero_eq_zero])
    ((⊤ : Ideal (is_polynomial_map N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1))
  have h2 : (I ⊔ Ideal.span {l}).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1) = (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1)) ⊔
      ((⊤ : Ideal (is_polynomial_map N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k).map (LinearMap.mulLeft L l) := by
    refine le_antisymm (fun f h => ?_) (sup_le (fun f h => ⟨Ideal.mem_sup_left h.1, h.2⟩) ?_)
    · obtain ⟨c, hc, m⟩ := split hI hl h.2 h.1
      exact Submodule.mem_sup.2 ⟨f - l * c, ⟨m, IsHomogeneous.sub h.2 (hm c hc)⟩, l * c, ⟨c, ⟨trivial, hc⟩, rfl⟩, sub_add_cancel _ _⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩), hm c hc.2⟩
  have le : I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k ≤ ((⊤ : Ideal (is_polynomial_map N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) ⊓
      (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1)).comap (LinearMap.mulLeft L l) := fun f h => ⟨⟨trivial, h.2⟩, I.mul_mem_left l h.1, hm f h.2⟩
  unfold ideal_degree_count
  rw [h2, ← h1, add_right_inj]
  refine ⟨fun h => by rw [le_antisymm le fun f p => ⟨h f p.1.2 p.2.1, p.1.2⟩], fun h f p q => ?_⟩
  exact ((Submodule.eq_of_le_of_finrank_eq le h).ge (show f ∈ _ from ⟨⟨trivial, p⟩, q, hm f p⟩)).1
def polynomial_expression_bound_map_of_monomials (R : Type) [CommRing R] (l : Fin N → ℤ) : is_polynomial_map N R := ∑ i, C (l i : R) * X i
theorem linear_generator_homogeneous (R : Type) [CommRing R] (l : Fin N → ℤ) : (polynomial_expression_bound_map_of_monomials R l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
variable {A J : Type} [CommRing A]
theorem generated_ideal_pushout_eq_sup (φ : A →+* L) (G : J → is_polynomial_map N A) (l : Fin N → ℤ) : gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ fun o : Option J => o.elim (polynomial_expression_bound_map_of_monomials A l) G) = gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ⊔ Ideal.span {polynomial_expression_bound_map_of_monomials L l} := by
  have : map φ (polynomial_expression_bound_map_of_monomials A l) = polynomial_expression_bound_map_of_monomials L l := by simp only [polynomial_expression_bound_map_of_monomials, map_sum, map_mul, map_X, map_intCast]
  rw [gen, Option.range_eq, Ideal.span_insert, sup_comm, ← this]
  rfl
theorem gen_constant_one_eq_top (φ : A →+* L) : gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ fun _ : Unit => (1 : is_polynomial_map N A)) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨(), map_one _⟩)
theorem tendsto_of_flat_valuation_transfer (gb : polynomial_system_jacobian_and_base_change) (fr : IndependentTriple) (al : uniform_extension_property) [IsDomain A] [CharZero A] [Fintype J] (G : J → is_polynomial_map N A) (d : J → ℕ) (h : ∀ j, (G j).IsHomogeneous (d j)) :
    ∃ (l : Fin N → ℤ) (e : ℕ), field_point_condition_3 A fun L _ φ => ∀ k ≥ e, ∀ f : is_polynomial_map N L, f.IsHomogeneous k → polynomial_expression_bound_map_of_monomials L l * f ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → f ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) := by
  have _i : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A _)
  obtain ⟨l, e, hl⟩ := al N (FractionRing A) J (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A _) G) d fun j => (h j).map _
  obtain ⟨u, u0, hu⟩ := fr N A (FractionRing A) J G d h
  obtain ⟨v, v0, wed_100⟩ := fr N A (FractionRing A) (Option J) (fun o => o.elim (polynomial_expression_bound_map_of_monomials A l) G) (fun o => o.elim 1 d) (by rintro (_ | j); exacts [linear_generator_homogeneous A l, h j])
  obtain ⟨w, wei_121, hw⟩ := fr N A (FractionRing A) Unit (fun _ => 1) (fun _ => 0) fun _ => isHomogeneous_one _ _
  refine ⟨l, e, u * v * w, mul_ne_zero (mul_ne_zero u0 v0) wei_121, fun L _ φ n k hk => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at n
  have p := hu L φ n.1.1
  have q := wed_100 L φ n.1.2
  have r := hw L φ n.2
  simp only [generated_ideal_pushout_eq_sup, gen_constant_one_eq_top] at p q r
  rw [addition_formula_derivatives ((gb N L J (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)).2.1 d fun j => (h j).map φ).1 (linear_generator_homogeneous L l), p, p, q, r]
  exact (addition_formula_derivatives ((gb N _ J (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A (FractionRing A)) G)).2.1 d fun j => (h j).map _).1 (linear_generator_homogeneous _ l) k).1 (hl k hk)
end PolynomialMapComposition
open PolynomialMapComposition in
theorem equivariant_map_of_extension : polynomial_system_jacobian_and_base_change → IndependentTriple → uniform_extension_property → analytic_family_hypothesis → EquivariantDomainMap := by
  intro gb fr al cusp_norm_bounds N A J _ _ _ _ G d h
  obtain ⟨l, e, u, u0, hu⟩ := tendsto_of_flat_valuation_transfer gb fr al G d h
  obtain ⟨l', e', v, v0, wed_100⟩ := tendsto_of_flat_valuation_transfer gb fr al (fun o : Option J => o.elim (polynomial_expression_bound_map_of_monomials A l) G) (fun o => o.elim 1 d) (by rintro (_ | j); exacts [linear_generator_homogeneous A l, h j])
  refine ⟨max e e', u * v, mul_ne_zero u0 v0, fun L _ φ n => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have q := wed_100 L φ n.2
  simp only [generated_ideal_pushout_eq_sup] at q
  exact cusp_norm_bounds N _ L _ (polynomial_expression_bound_map_of_monomials L l) (polynomial_expression_bound_map_of_monomials L l') (linear_generator_homogeneous L l) (linear_generator_homogeneous L l') ((gb N L J (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)).2.1 d fun j => (h j).map φ).1 fun k hk f hf =>
    ⟨hu L φ n.1 k ((le_max_left _ _).trans hk) f hf, q k ((le_max_right _ _).trans hk) f hf⟩
end ProjectiveVarieties_1
