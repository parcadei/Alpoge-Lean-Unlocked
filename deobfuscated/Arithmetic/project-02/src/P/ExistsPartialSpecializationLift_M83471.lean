import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtension_12
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def exists_partial_specialization_lift (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem map_partial_specialization_1 (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (exists_partial_specialization_lift f x y G) = exists_partial_specialization_lift (g.comp f) (g x) (g y) G := by
  have : g.comp (exists_partial_specialization_lift f x y) = exists_partial_specialization_lift (g.comp f) (g x) (g y) := by ext <;> simp [exists_partial_specialization_lift]
  exact congr($this G)

theorem partial_specialization_map (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    exists_partial_specialization_lift g x y (G.map (mapRingHom f)) = exists_partial_specialization_lift (g.comp f) x y G := by
  have : (exists_partial_specialization_lift g x y).comp (mapRingHom (mapRingHom f)) = exists_partial_specialization_lift (g.comp f) x y := by ext <;> simp [exists_partial_specialization_lift]
  exact congr($this G)

theorem aeval_aeval_eq_specialization [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = exists_partial_specialization_lift (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = exists_partial_specialization_lift (algebraMap A B) x y := by ext <;> simp [exists_partial_specialization_lift]
  exact congr($this G)

theorem aeval_aeval_map [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = exists_partial_specialization_lift ((algebraMap B B').comp f) x y G := by rw [aeval_aeval_eq_specialization, partial_specialization_map]

theorem aeval_aeval_eq_eval_map [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [aeval_aeval_eq_specialization, eval_map]; rfl

end

theorem root_eq_zero_or_mem {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, (coeff_mul_C _ _ _).symm⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

def toSplitLieQuotient (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem algebra_map_adjoin_eval (p : K[X]) : algebraMap K⟮x⟯ L (toSplitLieQuotient x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem injective_of_transcendental_2 (h : Transcendental K x) : Function.Injective (toSplitLieQuotient (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← algebra_map_adjoin_eval, ← algebra_map_adjoin_eval, e])

theorem aeval_map_eq_aeval_aeval (G : K[X][Y]) : aeval y (G.map (toSplitLieQuotient x)) = aevalAeval x y G := by
  rw [aeval_aeval_eq_eval_map, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext algebra_map_adjoin_eval

theorem exists_generators_in_adjoin (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrank_span_le_of_generic_relations (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toSplitLieQuotient x) ≠ 0 := (Polynomial.map_ne_zero_iff (injective_of_transcendental_2 tr)).2 h0
  have r : aeval y (p.map (toSplitLieQuotient x)) = 0 := by rw [aeval_map_eq_aeval_aeval, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← exists_generators_in_adjoin top, adjoin.finrank i, ← natDegree_map_eq_of_injective (injective_of_transcendental_2 tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem dvd_of_monic_degree_eq_finrank (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrank_span_le_of_generic_relations top tr n r)

theorem exists_relation_of_general_position [IsAlgClosed K] [Mie_100 K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := exists_rational_function_tower tr
  have := finite_dimensional_adjoin_transcendental tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [aeval_aeval_eq_eval_map, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem valuation_transport_cancel (tr : Transcendental K x) : Transcendental K x⁻¹ := fun h => tr (IsAlgebraic.inv_iff.1 h)

theorem exists_local_integral_of_valuation_mem [IsAlgClosed K] [Mie_100 K L] (tr : Transcendental K x) (Q : PadicComplexValuation K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : PadicComplexValuation K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | frame_residual
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := specialization_comparison (valuation_transport_cancel tr) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (transcendental_ne_zero_2 tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := exists_stable_degree_threshold (k := K) (F := L)
  set D : Isr_100 K L := (N + (exists_monic_division_degree_bound K y)⁻.degree) • field_range_le_of_ratios_generate o - (exists_monic_division_degree_bound K y)⁻
  have hD : ∀ P : PadicComplexValuation K L, P.1 x ≤ 1 → D P = - (P.valuation_pow_degree_le_of_total_degree_le y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, local_order_eq_valuation_exponent]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.valuation_exponent_nonneg y).2 hy)]; rfl, fun P hP => ?_⟩
  have := mem_divisor_space_iff.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.valuation_eq_exp_neg_valuation_exponent frame_residual]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

end w_arith.UniformTestBounds.ValuationExtension_12
