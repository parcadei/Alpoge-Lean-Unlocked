module
public import P.LocalValuationCondition_M30898
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AlgebraicGeometry Module IsLocalRing w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace place_bound_of_ramification_and_product_formula

private theorem exists_affine_spec_preimage {k : Type} [Field k] {V : ProperIntegralVariety k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem exists_derivation_lift {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem derivations_compatible_under_map {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (exists_section_derivative_matrix δ' u) = exists_section_derivative_matrix δ fun i => ρ (u i) := by
  unfold exists_section_derivative_matrix
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem two_sided_phase_product_identity {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem det_eq_submatrix_of_identity_rows {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ a ∉ Set.range l, ∀ b, M a b = if a = b then 1 else 0) :
    M.det = (M.submatrix l l).det := by
  classical
  let e : Fin m ⊕ {a // a ∉ Set.range l} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range l))
  have he₁ : ∀ i, e (Sum.inl i) = l i := fun i => rfl
  have he₂ : ∀ c, e (Sum.inr c) = c.1 := fun c => rfl
  have h₂₁ : (M.submatrix e e).toBlocks₂₁ = 0 := by
    ext c j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, he₁, he₂,
      Matrix.zero_apply]
    simp only [hM c.1 c.2, ite_eq_right_iff]
    exact fun h => absurd ⟨j, h.symm⟩ c.2
  have h₂₂ : (M.submatrix e e).toBlocks₂₂ = 1 := by
    ext c c'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, he₂, Matrix.one_apply,
      hM c.1 c.2, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (M.submatrix e e), h₂₁,
    h₂₂, Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero]
  rfl

private theorem valuation_overring_of_stalk_domination {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : Dominates_1 O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW h_arg_8509
  by_contra hxW
  obtain ⟨f, h_mem_1994, h_loc_9919⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', h_arg_8509⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (h_mem_1994 h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at h_loc_9919
  obtain ⟨e, he⟩ := h_loc_9919
  have hlt := hmax _ ((IsLocalRing.mem_maximalIdeal _).2 hxf)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx', ← he] at hlt
  set ρ := algebraMap (X.presheaf.stalk x') X.functionField
  have h0 : ρ e ≠ 0 := fun h => by
    have h1 := congrArg ρ e.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hinv : (ρ e)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  have wed_100 := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at wed_100
  exact not_le.2 hlt wed_100

private theorem local_membership_of_specialization {k : Type} [Field k] {V : ProperIntegralVariety k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ point_function_set Y x') :
    f ∈ point_function_set Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem exists_integral_trace_denominator {k : Type} [Field k] {V : ProperIntegralVariety k}
    (h_arg_14714 : Module.rank V.K Ω[V.K⁄k] = V.dim) (h_loc_3995 : intermediate_field_arithmetic_condition) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (h_loc_18213 : ∀ f, formal_series_relation x f → ∃ c : Fin V.dim → V.K, (∀ l, formal_series_relation x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, formal_series_relation x f → formal_series_relation x (d l f)) ∧ ∀ w, plucker_coordinates w = exists_section_derivative_matrix d w • plucker_coordinates v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq h_arg_14714
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat h_arg_14714
  have hlo_136 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hlo_136.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (v l) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  refine ⟨d, fun i l => ?_, fun c g f hf l => ?_, fun l f hf => ?_, fun w => ?_⟩
  · rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  · rw [hd, hf, map_sum]
    simp [hd]
  · obtain ⟨c, hc, hcf⟩ := h_loc_18213 f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := h_loc_3995 k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have wed_100 : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [wed_100, b.det_self, smul_eq_mul, mul_one] at hL
    have h_loc_2086 : exists_section_derivative_matrix d w = s := by
      rw [← hL, b.det_apply, exists_section_derivative_matrix, ← Matrix.det_transpose]
      congr 1
    rw [h_loc_2086]
    exact hs

private theorem linear_independent_of_local_matrix {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k}
    (h_arg_1597 : number_field_valuation_condition_199) (h_loc_22465 : ramification_condition_6) (h_arg_13044 : local_valuation_condition_25)
    (h_arg_14714 : number_field_valuation_approximation) (h_loc_3995 : intermediate_field_arithmetic_condition) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : HomogeneousVanishingPoint U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (h_arg_2066 : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : Dominates_1 O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, formal_series_relation x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : top_form_regular_at x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : local_ring_coordinate_condition z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • plucker_coordinates u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with h_loc_19799
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have h_loc_12522 : ∀ f, formal_series_relation x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have h_loc_13370 : ∀ y ∈ U.1, ∀ j, formal_series_relation y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, h_loc_18213⟩ := h_arg_1597 k V U s t x ht hxU
  obtain ⟨has_deriv_at_linear_exp_action, -, -, h_arg_7813, h_arg_11767⟩ := exists_integral_trace_denominator (h_arg_14714 k V) h_loc_3995 hli h_loc_18213
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have h_loc_12867 : ∑ a, c a • plucker_coordinates (w a) = (∑ a, c a * exists_section_derivative_matrix has_deriv_at_linear_exp_action (w a)) • plucker_coordinates (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_arg_11767 (w a), smul_smul]
  have h_mem_2505 : ∑ a, c a * exists_section_derivative_matrix has_deriv_at_linear_exp_action (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (two_sided_phase_product_identity O.toSubring _ fun i j => hreg _ (h_arg_7813 _ _ (hw a i)))
  obtain ⟨I', h_linIndep_29, h_loc_21385⟩ := h_arg_1597 k V U s t x' ht hx'U
  obtain ⟨d, hdt, coefficient_linear_map_3, h_arg_88, h_loc_24226⟩ := exists_integral_trace_denominator (h_arg_14714 k V) h_loc_3995 h_linIndep_29 h_loc_21385
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : exists_section_derivative_matrix d (fun l => t (I l)) ∈ O :=
    two_sided_phase_product_identity O.toSubring _ fun i j => h_loc_12522 _ (h_arg_88 _ _ (h_loc_13370 x' hx'U _))
  choose d' hd' using fun l => exists_derivation_lift ρ hρ (d l) fun a => h_arg_88 l _ ⟨a, rfl⟩
  choose y hy using fun i => h_loc_13370 x' hx'U (I' i)
  have h_loc_14963 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, h_arg_11727, h_arg_6546⟩ := h_loc_22465 k V x' h_arg_2066
  have hunit : IsUnit (exists_section_derivative_matrix d' p) := by
    choose e he hed using fun i => h_arg_6546 (t (I' i)) (h_loc_13370 x' hx'U (I' i))
    choose e' lie_bracket_eq_zero_of_ne using fun i l => (he i l : ∃ a, ρ a = e i l)
    have height_bihomogeneous_le : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (coefficient_linear_map_3 (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have h_le_7173 : ρ ((Matrix.of e').det * exists_section_derivative_matrix d' p) = 1 := by
      unfold exists_section_derivative_matrix
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← lie_bracket_eq_zero_of_ne] at height_bihomogeneous_le
      exact height_bihomogeneous_le i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (h_le_7173.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := h_arg_13044 (V.X.presheaf.stalk x') V.dim m d' p z h_arg_11727 hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have h_loc_25126 : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have h_loc_19824 : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have h_loc_2086 : exists_section_derivative_matrix d' u' = exists_section_derivative_matrix (d' ∘ l) z := by
    unfold exists_section_derivative_matrix
    rw [det_eq_submatrix_of_identity_rows l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, h_loc_25126]
    · intro a ha b
      simp only [Matrix.of_apply, h_loc_19824 a ha, h_loc_14963]
  have h_loc_11524 : IsUnit (exists_section_derivative_matrix d' u') := by
    rw [h_loc_2086]
    exact hl
  obtain ⟨J, blo_104⟩ := h_loc_11524
  have hJK : exists_section_derivative_matrix d (fun a => ρ (u' a)) = ρ J := by rw [blo_104, derivations_compatible_under_map ρ d' d hd' u']
  have h_loc_16021 : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_mem_1229 : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * exists_section_derivative_matrix has_deriv_at_linear_exp_action (w a)) * exists_section_derivative_matrix d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem h_mem_2505 hJx) h_mem_1229, fun a => hle (hdom.1 _), fun a h0 => h_loc_16021 ?_, ?_,
    fun i => congrArg ρ (h_loc_25126 i)⟩
  · rw [← hJK]
    unfold exists_section_derivative_matrix
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [h_loc_12867, h_loc_24226 (fun l => t (I l)), h_loc_24226 (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ h_loc_16021]

end place_bound_of_ramification_and_product_formula

open place_bound_of_ramification_and_product_formula in
theorem infinite_place_estimate : place_bound_of_ramification_and_product_formula := by
  unfold place_bound_of_ramification_and_product_formula number_field_place_bound_3 rational_bound_condition complex_curve_relation
  intro h_loc_11925 h_loc_22465 h_arg_7521 h_arg_1597 h_loc_3995 h_arg_13044 h_arg_14714 _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, h_mem_825⟩ := exists_affine_spec_preimage x₀
    obtain ⟨x, -, h_mem_1407, -⟩ := h_loc_11925 k V U ⊤ ⟨x₀, h_mem_825⟩ fun _ _ => trivial
    obtain ⟨z, hz, h_lt_201⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) h_mem_1407
    have h_loc_8439 : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', h_loc_4638, a, ha, period_pairing_add_left_1⟩ := h_lt_201 i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply stalk_to_function_field_injective x
      rw [← period_pairing_add_left_1]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [h_loc_8439]) 0) isUnit_one
  · intro h
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    have h1 := congrArg (fun I : V.X.IdealSheafData => x₀ ∈ I.support) h
    simp only [Scheme.IdealSheafData.support_top, Scheme.IdealSheafData.support_bot] at h1
    have h2 : x₀ ∈ (⊥ : TopologicalSpace.Closeds V.X) := by
      rw [h1]
      trivial
    simp [← SetLike.mem_coe] at h2
  · intro x O _ hreg hmax η hη j hj
    rw [NNRat.num_natCast, NNRat.den_natCast]
    simp only [pow_one]
    obtain ⟨U, hxU⟩ := exists_affine_spec_preimage x
    obtain ⟨s, t, ht⟩ := h_arg_7521 k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, h_arg_2066, O', hle, hdom⟩ :=
      h_loc_11925 k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have commuting_matrix_polynomial_relation : x ⤳ x' := valuation_overring_of_stalk_domination U hxU hx'U hle hmax hdom
    have h_mem_1935 : j ∈ O := by
      obtain ⟨U', h_loc_4638, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases h_loc_9271 : x ∈ Y.support
    · obtain ⟨z, hz, h_lt_201⟩ := hY x' (commuting_matrix_polynomial_relation.mem_closed Y.support.isClosed h_loc_9271) h_arg_2066
      obtain ⟨u, σ, l, hσ, h_mem_540, hu0, h_mem_151, hul⟩ :=
        linear_independent_of_local_matrix h_arg_1597 h_loc_22465 h_arg_13044 h_arg_14714 h_loc_3995 ht hxU hx'U h_arg_2066 hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have log_height_linear_family : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, local_membership_of_specialization commuting_matrix_polynomial_relation (h_lt_201 i₀), log_height_linear_family, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_mem_151
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem h_mem_1935 (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 log_height_linear_family)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (h_mem_540 a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at h_loc_9271
      push Not at h_loc_9271
      obtain ⟨a, ha, hxa⟩ := h_loc_9271
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have h_le_3400 : is_unit_at x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        unit_at_iff_stalk_unit.2 hxa
      obtain ⟨u, σ, -, hσ, h_mem_540, hu0, h_mem_151, -⟩ :=
        linear_independent_of_local_matrix h_arg_1597 h_loc_22465 h_arg_13044 h_arg_14714 h_loc_3995 ht hxU hx'U h_arg_2066 hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, h_le_3400.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_mem_151
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem h_mem_1935 (mul_mem hσ (prod_mem fun a _ => h_mem_540 a)))
          (pow_mem (hreg _ h_le_3400.2.2) _)

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
