import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.LocalFieldExtension_1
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

theorem bivariate_eval_mem (f : A →+* B) (S : Subring B) {x y : B} (hf : ∀ a, f a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (G : A[X][Y]) :
    exists_partial_specialization_lift f x y G ∈ S := by
  have := map_partial_specialization_1 S.subtype (f.codRestrict S hf) ⟨x, hx⟩ ⟨y, hy⟩ G
  exact (congrArg (· ∈ S) this).mp (Subtype.property _)

theorem exists_common_number_field (S : Subring A) (G : A[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ S) :
    ∃ G' : S[X][Y], G'.map (mapRingHom S.subtype) = G := by
  refine (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun i => ?_)
  exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, h i j⟩, rfl⟩)

def diagonal_commutator_eq_smul (G : A[X][Y]) : A[X][Y] := G.sum fun n a => monomial n (derivative a)

theorem coeff_diagonal_commutator_eq_derivative (G : A[X][Y]) (n : ℕ) : (diagonal_commutator_eq_smul G).coeff n = derivative (G.coeff n) := by
  simp only [diagonal_commutator_eq_smul, sum, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, derivative_zero]

theorem diagonal_derivation_map (f : A →+* B) (G : A[X][Y]) : diagonal_commutator_eq_smul (G.map (mapRingHom f)) = (diagonal_commutator_eq_smul G).map (mapRingHom f) := by
  ext1 n; simp [coeff_diagonal_commutator_eq_derivative, derivative_map]

theorem diagonal_derivation_mul (G H : A[X][Y]) : diagonal_commutator_eq_smul (G * H) = diagonal_commutator_eq_smul G * H + G * diagonal_commutator_eq_smul H := by
  ext1 n; simp [coeff_diagonal_commutator_eq_derivative, coeff_mul, Finset.sum_add_distrib]

theorem partial_derivative_add (G H : A[X][Y]) : diagonal_commutator_eq_smul (G + H) = diagonal_commutator_eq_smul G + diagonal_commutator_eq_smul H := by ext1 n; simp [coeff_diagonal_commutator_eq_derivative]

theorem partial_derivative_sub (G H : A[X][Y]) : diagonal_commutator_eq_smul (G - H) = diagonal_commutator_eq_smul G - diagonal_commutator_eq_smul H := by ext1 n; simp [coeff_diagonal_commutator_eq_derivative]

theorem partial_derivative_const_1 (p : A[X]) : diagonal_commutator_eq_smul (C p) = C (derivative p) := by
  ext1 n; simp only [coeff_diagonal_commutator_eq_derivative, coeff_C]; split_ifs <;> simp

theorem partial_derivative_y : diagonal_commutator_eq_smul (Y : A[X][Y]) = 0 := by
  ext1 n; simp only [coeff_diagonal_commutator_eq_derivative, coeff_X]; split_ifs <;> simp

end

theorem root_eq_zero_or_mem {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, by simp⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

theorem bivariate_derivation_identity (G : K[X][Y]) : deriv_coordinate_ratio G = diagonal_commutator_eq_smul G := rfl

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

theorem exists_local_integral_of_valuation_mem [IsAlgClosed K] [Mie_100 K L] (tr : Transcendental K x) (Q : PadicComplexValuation K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : PadicComplexValuation K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | frame_residual
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := specialization_comparison (k := K) (t := x⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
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

variable {W : ValuationSubring K} (V : ValuationExtensionWithFrame L W)

theorem residue_eval_relation (hx : x ∈ V.V) (hy : y ∈ V.V) (G : W[X][Y]) : aevalAeval x y (G.map (mapRingHom W.subtype)) ∈ V.V ∧
    V.dist_le_of_rare_residue_error (aevalAeval x y (G.map (mapRingHom W.subtype))) =
      aevalAeval (V.dist_le_of_rare_residue_error x) (V.dist_le_of_rare_residue_error y) (G.map (mapRingHom (residue W))) := by
  have e : aevalAeval x y (G.map (mapRingHom W.subtype)) = (exists_partial_specialization_lift V.exists_adjoin_lift ⟨x, hx⟩ ⟨y, hy⟩ G : V.V) := by
    rw [aeval_aeval_map]; exact (map_partial_specialization_1 V.V.subtype V.exists_adjoin_lift ⟨x, hx⟩ ⟨y, hy⟩ G).symm
  rw [e, V.dist_le_of_rare_residue_error_eq_residue, map_partial_specialization_1, aeval_aeval_map, V.residue_map_eq_residue_of_mem hx, V.residue_map_eq_residue_of_mem hy]
  exact ⟨Subtype.property _, rfl⟩

theorem lift_fst_eq_sum (G : K[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ W) :
    ∃ G' : W[X][Y], G'.map (mapRingHom W.subtype) = G := exists_common_number_field W.toSubring G h

theorem aeval_aeval_mem_subring {R : Subring K} {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    {G : K[X][Y]} (h : ∀ i j, (G.coeff i).coeff j ∈ R) : aevalAeval x y G ∈ S := by
  obtain ⟨G, rfl⟩ := exists_common_number_field R G h
  rw [aeval_aeval_map]
  exact bivariate_eval_mem _ S (fun a : R => hc a a.2) hx hy G

theorem valuation_aeval_le (P : PadicComplexValuation K L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (G : K[X][Y]) : P.1 (aevalAeval x y G) ≤ 1 :=
  aeval_aeval_mem_subring (R := ⊤) (S := P.1.valuationSubring.toSubring) (fun a _ => valuation_algebra_map_le_one_3 P a) hx hy fun _ _ => trivial

theorem exists_eval_sub_eq_sum (a b : K) (p : K[X][Y]) :
    ∃ (c : K) (H H' : K[X][Y]), p = C (C c) + C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨H', e'⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C b)
  obtain ⟨H, e⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C b)) (a := a)
  refine ⟨(p.eval (C b)).eval a, C H, H', ?_⟩
  rw [← e', ← C_mul, ← e, C_sub]; ring

theorem mem_of_section_frame {R : Subring K} {U : ValuationSubring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ U) (hx : x ∈ U) :
    preserves_product_and_polynomial_of_approx R x ≤ U.toSubring := fun y hy => by
  have le : gen R {x} ≤ U.toSubring := gen_mono_of_span_le.2 ⟨hc, Set.singleton_subset_iff.2 hx⟩
  obtain ⟨p, m, hp⟩ := mem_integral_closure_adjoin_iff.1 hy
  have m' := m.map (gen R {x}).subtype
  refine root_eq_zero_or_mem U m'.ne_zero (fun i => ?_) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _) (by rwa [eval_map])
  rw [coeff_map]; exact le (Subtype.property _)

theorem adjoin_member_satisfies_approximation {R : Subring K} : gen R {x} ≤ preserves_product_and_polynomial_of_approx R x := fun y hy =>
  mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : gen R {x})))

end w_arith.UniformTestBounds.LocalFieldExtension_1
