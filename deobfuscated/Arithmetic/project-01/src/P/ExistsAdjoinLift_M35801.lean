import P.ReductionAndAtlasHypotheses_M18148

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.HomogeneousValuations

section
variable {σ : ValuativeRankOneBounds} {k E L A A₀ J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] [CommRing A] [CommRing A₀] {a b p : ℕ}
  {v : A →+* E} {G' : J' → is_polynomial_map σ.N' A} {P : CompatibleCoordinateModel σ A} {γ : map_111 σ.N σ.n a E} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L}

theorem aeval_map_eq_eval_two {N : ℕ} (v : A →+* E) (z : Fin N → L) (f : is_polynomial_map N A) : aeval z (map v f) = eval₂ ((algebraMap E L).comp v) z f := by
  rw [aeval_def, eval₂_map]

variable (pa : FilteredCoordinateParameters b (eval_eq_zero_of_aeval_eq_zero_of_indep v G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep v) γ l₀ S₀ x D ω z)
include pa

theorem homogeneous_chart_coordinates (inj : Function.Injective v) (β : Fin σ.q) : (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e :=
  ⟨.of_map inj (pa.hom β).1, .of_map inj (pa.hom β).2.1, fun i => ⟨map_injective _ inj ((pa.hom β).2.2 i).1, fun j => .of_map inj (((pa.hom β).2.2 i).2 j)⟩⟩

theorem homogeneous_polynomial_map_transform [IsDomain A] [Fintype J'] (exists_computable_phase_bound : witt_growth_condition) (inj : Function.Injective v) {c : ℕ} (cont_diff_at_smul_fderiv_apply : polynomial_map_family_bound c G') (φ : A →+* ℂ) (w : Fin σ.N' → ℂ)
    (on : power_series_evaluation_condition (gen G') φ w) (f : is_polynomial_map σ.N' A) (d : ℕ) (h : f.IsHomogeneous d) (e : eval₂ ((algebraMap E L).comp v) z f = 0) : eval₂ φ w f = 0 :=
  exists_computable_phase_bound σ.N' c A E J' v G' f inj cont_diff_at_smul_fderiv_apply ((pa.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ d (h.map _)).2 ((aeval_map_eq_eval_two v z f).trans e)) ℂ φ w on

theorem chart_coordinate_evaluation_ratio (β : Fin σ.q) (i : Fin σ.r) (s : Fin σ.N) : ((x i (σ.l β i))⁻¹ • x i) s =
    eval₂ ((algebraMap E L).comp v) z (P.ψ β i s) / eval₂ ((algebraMap E L).comp v) z (P.h β) := by
  rw [← (pa.val β).2.1 i, ← eval₂_map, ← eval₂_map]
  rfl

theorem normalized_chart_evaluation_ratio {v₀ : A₀ →+* E} {γ₀ : map_111 σ.N σ.n a A₀} (hγ : ∀ l S, map v₀ (γ₀ l S) = γ l S) (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N)
    (h : ∀ i, ((x i (σ.l β i))⁻¹ • x i) (l' i) ≠ 0) :
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) ^ a *
      ∏ i, eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (recursive_weight_bound γ₀ (σ.l β i) (σ.S β i)) / ((x i (σ.l β i))⁻¹ • x i) (l' i) ^ b =
        ω ^ a * ∏ i, aeval (x i) (recursive_weight_bound γ l₀ S₀) / x i (l' i) ^ b := by
  have le_mul_pow_succ_of_div_le : (aeval z (map v (P.u β)) / aeval z (map v (P.h β))) ^ a * _ = _ := (pa.val β).2.2.2
  have e : ∀ i, aeval ((P.eval_eq_zero_of_aeval_eq_zero_of_indep v).field_range_le_of_ratios_generate (algebraMap E L) β z i) (recursive_weight_bound γ (σ.l β i) (σ.S β i)) =
      eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (recursive_weight_bound γ₀ (σ.l β i) (σ.S β i)) := fun i => by
    rw [(pa.val β).2.1 i, recursive_weight_bound, recursive_weight_bound, ← hγ, aeval_map_eq_eval_two]
  rw [aeval_map_eq_eval_two, aeval_map_eq_eval_two, Finset.prod_congr rfl fun i _ => e i] at le_mul_pow_succ_of_div_le
  rw [Finset.prod_div_distrib, ← mul_div_assoc, le_mul_pow_succ_of_div_le, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_div, ← mul_pow, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (inv_eq_zero.not.1 (left_ne_zero_of_mul (h i)))]

end

theorem exists_adjoin_lift {k E : Type} [Field k] [Field E] [Algebra k E] {m : ℕ} {y : Fin m → E} {A₀ A : Subalgebra k E} (g : A₀ = Algebra.adjoin k (Set.range y))
    {y₁ : Fin m → A} (hy : ∀ i, (y₁ i : E) = y i) : ∃ ι : A₀ →+* A, (A.val : A →+* E).comp ι = A₀.val ∧ ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F := by
  have le : A₀ ≤ A := g.le.trans (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; rw [← hy i]; exact (y₁ i).2))
  refine ⟨Subalgebra.inclusion le, RingHom.ext fun _ => rfl, fun c => ?_⟩
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval k y).le (g.le c.2))
  refine ⟨F, Subtype.ext (hF.symm.trans ?_)⟩
  rw [← funext hy]
  exact (comp_aeval_apply _ A.val F).symm

theorem polynomial_product_degree_filtration {k E L J : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] {N n a r m b κ p : ℕ}
    {τ : Fin p → E} {y : Fin m → E} {G : J → is_polynomial_map N E} {γ : map_111 N n a E} {l : Fin N} {S : Fin n → Fin N} {x : Fin r → Fin N → L}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k L L} {ω : L} (local_exponent_sum_sub_correction : FilteredPolynomialPointData b κ τ y G γ l S x D ω) {A₀ : Subalgebra k E}
    (g : A₀ = Algebra.adjoin k (Set.range y)) (t : Fin r → L) (l' : Fin r → Fin N) (O : ValuationSubring L)
    (hc : ∀ c, (algebraMap E L).comp (A₀.val : A₀ →+* E) c ∈ O) (hx : ∀ i, (t i • x i) (l' i) ≠ 0 ∧ ∀ q, (t i • x i) q / (t i • x i) (l' i) ∈ O) :
    ω ^ a * ∏ i, aeval (x i) (recursive_weight_bound γ l S) / x i (l' i) ^ b ∈ O := by
  refine local_exponent_sum_sub_correction.int O l' (fun c => ?_) (fun i => hc ⟨y i, g.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) fun i => ⟨right_ne_zero_of_mul (hx i).1, fun s => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k E L]
    exact hc (algebraMap k A₀ c)
  · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul (hx i).1)]
    exact (hx i).2 s

end ProjectiveVarieties_1.HomogeneousValuations
