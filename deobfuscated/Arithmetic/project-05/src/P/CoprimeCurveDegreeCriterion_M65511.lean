module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

open Polynomial IntermediateField

namespace w_arith.Deduction_1.RationalValues_1
namespace valuation_regular_of_quotient

section Valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_eval_near_simple_root_1 {p : L[X]} {t : L} (ht : 1 < O.valuation t)
    (hc : ∀ k, O.valuation (p.coeff k) ≤ 1) (hl : O.valuation p.leadingCoeff = 1) :
    O.valuation (p.eval t) = O.valuation t ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlt : O.valuation (∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k) <
      O.valuation t ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one ht))) ?_
    intro k hk
    rw [Valuation.map_mul, Valuation.map_pow]
    calc O.valuation (p.coeff k) * O.valuation t ^ k ≤ 1 * O.valuation t ^ k := by
          gcongr; exact hc k
      _ = O.valuation t ^ k := one_mul _
      _ < O.valuation t ^ p.natDegree := pow_lt_pow_right₀ ht (Finset.mem_range.mp hk)
  have htop :
      O.valuation (p.coeff p.natDegree * t ^ p.natDegree) = O.valuation t ^ p.natDegree := by
    rw [Valuation.map_mul, Valuation.map_pow, ← leadingCoeff, hl, one_mul]
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [htop]; exact hlt), htop]

theorem valuation_eval_le_pow {p : L[X]} {t : L} {n : ℕ} (ht : 1 ≤ O.valuation t)
    (hc : ∀ k, O.valuation (p.coeff k) ≤ 1) (hn : p.natDegree ≤ n) :
    O.valuation (p.eval t) ≤ O.valuation t ^ n := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  calc O.valuation (p.coeff k) * O.valuation t ^ k ≤ 1 * O.valuation t ^ k := by
        gcongr; exact hc k
    _ = O.valuation t ^ k := one_mul _
    _ ≤ O.valuation t ^ n := pow_le_pow_right₀ ht (by have := Finset.mem_range.mp hk; omega)

theorem valuation_eval_le_one_of_coeff_le_one {p : L[X]} {t : L} (ht : O.valuation t ≤ 1)
    (hc : ∀ k, O.valuation (p.coeff k) ≤ 1) : O.valuation (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_one' (hc k) (pow_le_one' ht k)

variable [CharZero L]

theorem valuation_rat_cast (hQ : ∀ q : ℚ, (q : L) ∈ O) {q : ℚ} (hq : q ≠ 0) :
    O.valuation (q : L) = 1 := by
  have h1 : O.valuation (q : L) * O.valuation ((q : L)⁻¹) = 1 := by
    rw [← Valuation.map_mul, mul_inv_cancel₀ (by exact_mod_cast hq), Valuation.map_one]
  have h2 : O.valuation ((q : L)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hQ q⁻¹)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (hQ q)) ?_
  calc 1 = O.valuation (q : L) * O.valuation ((q : L)⁻¹) := h1.symm
    _ ≤ O.valuation (q : L) * 1 := by gcongr
    _ = O.valuation (q : L) := mul_one _

theorem valuation_aeval_eq_pow_nat_degree_3 (hQ : ∀ q : ℚ, (q : L) ∈ O) {x : L} (hx : 1 < O.valuation x)
    {p : ℚ[X]} (hp : p ≠ 0) : O.valuation (aeval x p) = O.valuation x ^ p.natDegree := by
  rw [aeval_def, eval₂_eq_eval_map]
  rw [valuation_eval_near_simple_root_1 O hx, natDegree_map]
  · intro k
    rw [coeff_map, eq_ratCast]
    exact (O.valuation_le_one_iff _).2 (hQ _)
  · rw [leadingCoeff_map, eq_ratCast]
    exact valuation_rat_cast O hQ (leadingCoeff_ne_zero.2 hp)

theorem binary_eval_eq_map_eval (x y : L) (H : BinaryPolynomial_1) :
    aevalAeval x y H = (H.map (aeval x).toRingHom).eval y := by
  have : ((aevalAeval x y : BinaryPolynomial_1 →ₐ[ℚ] L) : BinaryPolynomial_1 →+* L) =
      (evalRingHom y).comp (mapRingHom (aeval x).toRingHom) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  exact congrArg (fun f : BinaryPolynomial_1 →+* L => f H) this

end Valuation

theorem coprime_curve_degree_criterion : ∃ (O : ValuationSubring (AlgebraicClosure (RatFunc ℚ)))
    (x : AlgebraicClosure (RatFunc ℚ)),
    (∀ q : ℚ, (q : AlgebraicClosure (RatFunc ℚ)) ∈ O) ∧ x ∉ O := by
  let ψ : ℚ[X] →+* AlgebraicClosure (RatFunc ℚ) :=
    (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).comp (algebraMap ℚ[X] (RatFunc ℚ))
  have hψ : Function.Injective ψ :=
    (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).injective.comp
      (RatFunc.algebraMap_injective ℚ)
  let t : ψ.range := ⟨ψ X, X, rfl⟩
  have hI : Ideal.span {t} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro ht
    obtain ⟨⟨_, p, rfl⟩, hp⟩ := ht.exists_left_inv
    have h1 : ψ (p * X) = ψ 1 := by
      rw [map_mul, map_one]
      exact congrArg Subtype.val hp
    have h2 : p * X = 1 := hψ h1
    exact not_isUnit_X ⟨⟨X, p, by rw [mul_comm]; exact h2, h2⟩, rfl⟩
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_loc_24386 : ψ X ≠ 0 := (map_ne_zero_iff ψ hψ).2 X_ne_zero
  refine ⟨B, (ψ X)⁻¹, fun q => ?_, ?_⟩
  · have e : ψ (C q) = q := eq_ratCast (ψ.comp C) q
    exact e ▸ hAB ⟨C q, rfl⟩
  · have h : ψ X ∈ B.nonunits := hIB ⟨t, Ideal.mem_span_singleton_self t, rfl⟩
    rw [← inv_inv (ψ X)] at h
    exact (B.inv_mem_nonunits_iff.mp h).resolve_left (inv_ne_zero h_loc_24386)

section GradedCoefficientSystem
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

theorem packing_coeff_eq_zero_of_not_mem (hS : Isn_100) {G A : BinaryPolynomial_1} (hG : G.Monic) (hs : Smooth_1 G)
    (hA : packing_polynomial_relation_1 G A) (O : ValuationSubring L) (x : L) (hQ : ∀ q : ℚ, (q : L) ∈ O)
    (hx : x ∉ O) : A.coeff (G.natDegree - 1) = 0 := by
  classical
  have hvx : 1 < O.valuation x := by
    rw [← not_le, O.valuation_le_one_iff]; exact hx
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG hs
  set φ : ℚ[X] →+* L := (aeval x).toRingHom
  set g := G.map φ with hg
  have hgm : g.Monic := hG.map φ
  have hgd : g.natDegree = G.natDegree := hG.natDegree_map φ
  have hw' : φ w ≠ 0 := by
    intro h
    have := valuation_aeval_eq_pow_nat_degree_3 O hQ hvx hw
    rw [show aeval x w = φ w from rfl, h, Valuation.map_zero] at this
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hvx)) this.symm
  have hsep : g.Separable := by
    rw [Polynomial.separable_def]
    refine ⟨C (φ w)⁻¹ * p.map φ, C (φ w)⁻¹ * q.map φ, ?_⟩
    have := congrArg (Polynomial.map φ) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
    rw [← derivative_map] at this
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ hw', C_1]
  have hnd : g.roots.Nodup := nodup_roots hsep
  set s := g.roots.toFinset with h_arg_4937
  have hs1 : s.val = g.roots := Multiset.dedup_eq_self.2 hnd
  have h_loc_3722 : Lagrange.nodal s id = g := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs1]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgm IsAlgClosed.card_roots_eq_natDegree
  have hcard : s.card = G.natDegree := by
    rw [h_arg_4937, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hgd]
  have exists_weighted_homogeneous_monic_relation : (A.map φ).degree < s.card := by
    rw [hcard]
    refine (degree_map_le).trans_lt ((degree_le_natDegree).trans_lt ?_)
    exact_mod_cast hA.1
  have hsum := Lagrange.coeff_eq_sum (Set.injOn_id (s : Set L)) exists_weighted_homogeneous_monic_relation
  rw [hcard, coeff_map] at hsum
  have height_bound_prod : ∀ i ∈ s, ∏ j ∈ s.erase i, (id i - id j) = (derivative g).eval i := by
    intro i hi
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hi
    rw [Lagrange.eval_nodal] at h
    rw [← h_loc_3722]
    exact h.symm
  have hlt : O.valuation (x * φ (A.coeff (G.natDegree - 1))) < 1 := by
    rw [hsum, Finset.mul_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [height_bound_prod i hi, ← mul_div_assoc]
    have scaled_root_bound : aevalAeval x i G = 0 := by
      rw [binary_eval_eq_map_eval]
      have : i ∈ g.roots := Multiset.mem_toFinset.mp hi
      exact (mem_roots hgm.ne_zero).mp this
    have := hA.2 L O x i hQ hx scaled_root_bound
    rw [binary_eval_eq_map_eval, binary_eval_eq_map_eval] at this
    rw [hg, derivative_map]
    exact this
  by_contra hc
  have h1 := valuation_aeval_eq_pow_nat_degree_3 O hQ hvx hc
  rw [Valuation.map_mul, show φ (A.coeff (G.natDegree - 1)) = aeval x (A.coeff (G.natDegree - 1))
    from rfl, h1, ← pow_succ'] at hlt
  exact absurd hlt (not_lt.2 (one_le_pow₀ hvx.le))

end GradedCoefficientSystem

theorem packing_coeff_eq_zero_of_smooth (hS : Isn_100) {G A : BinaryPolynomial_1} (hG : G.Monic) (hs : Smooth_1 G)
    (hA : packing_polynomial_relation_1 G A) : A.coeff (G.natDegree - 1) = 0 := by
  obtain ⟨O, x, hQ, hx⟩ := coprime_curve_degree_criterion
  exact packing_coeff_eq_zero_of_not_mem hS hG hs hA O x hQ hx



section GaloisEquivariantPlaneData
variable {M : Type} [Field M] [CharZero M]

theorem binary_polynomial_image_ne_zero (P : GaloisEquivariantPlaneData M) {g : BinaryPolynomial_1} (hg : g ≠ 0) : P.fif_100 g ≠ 0 := by
  let ι : BinaryPolynomial_1 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := 
    aevalAeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)
  let κ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] BinaryPolynomial_1 := MvPolynomial.aeval ![C X, X]
  have h_le_2181 : κ.comp ι = AlgHom.id ℚ BinaryPolynomial_1 :=
    Polynomial.algHom_ext' (by ext; simp [ι, κ]) (by simp [ι, κ])
  have exi_115 : (MvPolynomial.aeval ![P.x, P.y]).comp ι = aevalAeval P.x P.y :=
    Polynomial.algHom_ext' (by ext; simp [ι]) (by simp [ι])
  intro h
  apply hg
  have h1 : MvPolynomial.aeval ![P.x, P.y] (ι g) =
      MvPolynomial.aeval ![P.x, P.y] (0 : MvPolynomial (Fin 2) ℚ) := by
    rw [map_zero, ← AlgHom.comp_apply, exi_115]
    exact h
  have h2 : ι g = 0 := P.independent h1
  have h3 := congrArg κ h2
  rwa [← AlgHom.comp_apply, h_le_2181, map_zero] at h3

theorem deriv_binary_polynomial_image (P : GaloisEquivariantPlaneData M) (g : BinaryPolynomial_1) : P.D₂ (P.fif_100 g) = P.fif_100 (derivative g) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [GaloisEquivariantPlaneData.fif_100, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a =>
    have h0 : P.D₂ (aeval P.x a) = 0 := by
      rw [Derivation.map_aeval, P.dual.2.2.1, smul_zero]
    simp only [GaloisEquivariantPlaneData.fif_100, binary_eval_eq_map_eval, derivative_monomial, Polynomial.map_monomial,
      eval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, P.dual.2.2.2, h0]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_zero, add_zero, mul_one]
    ring

theorem exists_nonzero_polynomial_of_small_valuation (P : GaloisEquivariantPlaneData M) (O : ValuationSubring M) (hO : O ≠ ⊤)
    (hmem : ∀ g : BinaryPolynomial_1, O.valuation (P.fif_100 g) ≤ 1) :
    ∃ m : BinaryPolynomial_1, m ≠ 0 ∧ O.valuation (P.fif_100 m) < 1 := by
  by_contra eva_108
  simp only [not_exists, not_and, not_lt] at eva_108
  apply hO
  have hK : ∀ k ∈ ℚ⟮P.x, P.y⟯, k ∈ O := by
    intro k hk
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hk
    have hle : Algebra.adjoin ℚ {P.x, P.y} ≤ (aevalAeval P.x P.y : BinaryPolynomial_1 →ₐ[ℚ] M).range := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact ⟨C X, by simp⟩
      · exact ⟨X, by simp⟩
    obtain ⟨g, rfl⟩ := hle hr
    obtain ⟨h, rfl⟩ := hle hs
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · have h1 : O.valuation (aevalAeval P.x P.y h) = 1 := le_antisymm (hmem h) (eva_108 h h0)
      rw [← O.valuation_le_one_iff, Valuation.map_div]
      change O.valuation (aevalAeval P.x P.y g) / O.valuation (aevalAeval P.x P.y h) ≤ 1
      rw [h1, div_one]
      exact hmem g
  refine eq_top_iff.2 fun z _ => ?_
  by_contra hz
  have h_loc_12225 : 1 < O.valuation z := by
    rw [← not_le, O.valuation_le_one_iff]
    exact hz
  have hint : IsIntegral ℚ⟮P.x, P.y⟯ z := (P.is_algebraic_of_is_integral_adjoin z).isIntegral
  have projection_intertwines_matrix := (minpoly.monic hint).map (algebraMap ℚ⟮P.x, P.y⟯ M)
  have h0 : ((minpoly ℚ⟮P.x, P.y⟯ z).map (algebraMap ℚ⟮P.x, P.y⟯ M)).eval z = 0 := by
    rw [eval_map_algebraMap, minpoly.aeval]
  have := valuation_eval_near_simple_root_1 O h_loc_12225 (fun k => ?_) (by rw [projection_intertwines_matrix.leadingCoeff, Valuation.map_one])
  · rw [h0, Valuation.map_zero] at this
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h_loc_12225)) this.symm
  · rw [coeff_map, IntermediateField.algebraMap_apply]
    exact (O.valuation_le_one_iff _).2 (hK _ (SetLike.coe_mem _))

end GaloisEquivariantPlaneData

theorem valuation_criterion_of_nonsingular_coordinates (hS : Isn_100) : packing_polynomial_uniqueness_1 := by
  intro M _ _ P O G A hG hs hA hO hx h_loc_10308
  have hx1 : O.valuation P.x = 1 := by simpa using hx X X_ne_zero
  have h_loc_16179 : ∀ (g : BinaryPolynomial_1) k, O.valuation ((g.map (aeval P.x).toRingHom).coeff k) ≤ 1 := by
    intro g k
    rw [coeff_map]
    rcases eq_or_ne (g.coeff k) 0 with h | h
    · rw [h, map_zero, Valuation.map_zero]
      exact zero_le
    · exact (hx _ h).le
  have pairing_neg_left : ∀ g : BinaryPolynomial_1, P.fif_100 g = (g.map (aeval P.x).toRingHom).eval P.y := fun g =>
    binary_eval_eq_map_eval _ _ g
  have hx0 : P.x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hx1
    exact zero_ne_one hx1
  have h_loc_2086 : ∀ g : BinaryPolynomial_1, P.exists_section_derivative_matrix P.x (P.fif_100 g) = P.fif_100 (derivative g) := by
    intro g
    rw [GaloisEquivariantPlaneData.exists_section_derivative_matrix, P.dual.1, P.dual.2.2.1, deriv_binary_polynomial_image]
    ring
  by_cases hy : P.y ∈ O
  · have hmem : ∀ g : BinaryPolynomial_1, O.valuation (P.fif_100 g) ≤ 1 := fun g => by
      rw [pairing_neg_left]
      exact valuation_eval_le_one_of_coeff_le_one O ((O.valuation_le_one_iff _).2 hy) (h_loc_16179 g)
    have continuous_matrix_eq : O.valuation (P.fif_100 G) = 1 := le_antisymm (hmem G) h_loc_10308
    obtain ⟨m₀, hm₀, hv₀⟩ := exists_nonzero_polynomial_of_small_valuation P O hO hmem
    have hex : ∃ n : ℕ, ∃ m : BinaryPolynomial_1, m ≠ 0 ∧ m.natDegree = n ∧ O.valuation (P.fif_100 m) < 1 :=
      ⟨_, m₀, hm₀, rfl, hv₀⟩
    classical
    obtain ⟨m, hm0, h_le_3771, h_cont_63⟩ := Nat.find_spec hex
    have stable_subspace_of_commuting_span : ∀ m' : BinaryPolynomial_1, m' ≠ 0 → m'.natDegree < m.natDegree → O.valuation (P.fif_100 m') = 1 := by
      intro m' h0 hlt
      refine le_antisymm (hmem m') (not_lt.1 fun h => ?_)
      exact Nat.find_min hex (h_le_3771 ▸ hlt) ⟨m', h0, rfl, h⟩
    have h_le_2241 : m.natDegree ≠ 0 := by
      intro h
      have hc : m.coeff 0 ≠ 0 := by
        rw [← h]
        exact leadingCoeff_ne_zero.2 hm0
      have hfm : P.fif_100 m = aeval P.x (m.coeff 0) := by
        rw [GaloisEquivariantPlaneData.fif_100]
        conv_lhs => rw [eq_C_of_natDegree_eq_zero h]
        exact aevalAeval_C _ _ _
      rw [hfm, hx _ hc] at h_cont_63
      exact lt_irrefl _ h_cont_63
    set m' := derivative m with hm'
    have h_ne_zero_258 : m' ≠ 0 := fun h => h_le_2241 (derivative_eq_zero.1 h)
    have h_le_2904 : O.valuation (P.fif_100 m') = 1 := stable_subspace_of_commuting_span m' h_ne_zero_258 (natDegree_derivative_lt h_le_2241)
    have h_ne_zero_1156 : P.fif_100 m ≠ 0 := binary_polynomial_image_ne_zero P hm0
    have h_ne_zero_504 : P.fif_100 m' ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h_le_2904
      exact zero_ne_one h_le_2904
    have hne_106 : P.fif_100 G ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at continuous_matrix_eq
      exact zero_ne_one continuous_matrix_eq
    refine ⟨1, fun _ => P.x * P.fif_100 m * P.fif_100 A / (P.fif_100 G * P.fif_100 m'), fun _ => P.x,
      fun _ => P.fif_100 m, fun _ => ?_, ?_⟩
    · rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hx1, continuous_matrix_eq,
        h_le_2904, one_mul, one_mul, div_one]
      calc O.valuation (P.fif_100 m) * O.valuation (P.fif_100 A) ≤ O.valuation (P.fif_100 m) * 1 := by
            gcongr
            exact hmem A
        _ = O.valuation (P.fif_100 m) := mul_one _
        _ < 1 := h_cont_63
    · rw [Fin.sum_univ_one, h_loc_2086, ← hm']
      field_simp
  · have hvy : 1 < O.valuation P.y := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hy
    have h_ne_zero_377 : O.valuation P.y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hvy)
    have hy0 : P.y ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h_ne_zero_377
      exact h_ne_zero_377 rfl
    have h_loc_24351 : O.valuation (P.fif_100 G) = O.valuation P.y ^ G.natDegree := by
      rw [pairing_neg_left, valuation_eval_near_simple_root_1 O hvy (h_loc_16179 G)
        (by rw [(hG.map _).leadingCoeff, Valuation.map_one]), hG.natDegree_map]
    have hne_106 : P.fif_100 G ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h_loc_24351
      exact pow_ne_zero _ h_ne_zero_377 h_loc_24351.symm
    rcases eq_or_ne A 0 with rfl | h_ne_zero_861
    · refine ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun i => i.elim0, ?_⟩
      simp [GaloisEquivariantPlaneData.fif_100]
    have hc := packing_coeff_eq_zero_of_smooth hS hG hs hA
    have exists_weighted_homogeneous_monic_relation : A.natDegree + 2 ≤ G.natDegree := by
      have h1 := hA.1
      have h2 : A.natDegree ≠ G.natDegree - 1 := by
        intro h
        apply h_ne_zero_861
        rw [← leadingCoeff_eq_zero, leadingCoeff, h]
        exact hc
      omega
    have hAv : O.valuation (P.fif_100 A) ≤ O.valuation P.y ^ (G.natDegree - 2) := by
      rw [pairing_neg_left]
      exact valuation_eval_le_pow O hvy.le (h_loc_16179 A) (natDegree_map_le.trans (by omega))
    refine ⟨1, fun _ => P.x * P.y * P.fif_100 A / P.fif_100 G, fun _ => P.x, fun _ => P.y, fun _ => ?_, ?_⟩
    · rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, hx1, one_mul, h_loc_24351,
        div_lt_one₀ (zero_lt_iff.2 (pow_ne_zero _ h_ne_zero_377))]
      calc O.valuation P.y * O.valuation (P.fif_100 A) ≤
            O.valuation P.y * O.valuation P.y ^ (G.natDegree - 2) := by gcongr
        _ = O.valuation P.y ^ (G.natDegree - 1) := by
            rw [← pow_succ']
            congr 1
            omega
        _ < O.valuation P.y ^ G.natDegree := pow_lt_pow_right₀ hvy (by omega)
    · have hj : P.exists_section_derivative_matrix P.x P.y = 1 := by
        rw [GaloisEquivariantPlaneData.exists_section_derivative_matrix, P.dual.1, P.dual.2.1, P.dual.2.2.1, P.dual.2.2.2]
        ring
      rw [Fin.sum_univ_one, hj]
      field_simp

end valuation_regular_of_quotient

theorem subfield_valuation_property : valuation_regular_of_quotient := valuation_regular_of_quotient.valuation_criterion_of_nonsingular_coordinates

end w_arith.Deduction_1.RationalValues_1
