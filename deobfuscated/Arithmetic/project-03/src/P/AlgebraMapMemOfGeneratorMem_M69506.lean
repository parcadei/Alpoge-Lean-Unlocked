module
public import P.ExistsSectionDerivativeMatrix_M69096
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Module IsLocalRing w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace is_locally_integral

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

private theorem map_iterated_derivation {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (apply_derivation_list δ' L h) = apply_derivation_list δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [apply_derivation_list, List.foldr_cons] at ih ⊢
    rw [hδ, ih]

private theorem derivations_compatible_under_map {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (exists_section_derivative_matrix δ' u) = exists_section_derivative_matrix δ fun i => ρ (u i) := by
  unfold exists_section_derivative_matrix
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem one_le_valuation_of_le {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf

private theorem algebra_map_mem_of_generator_mem {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2

private theorem ideal_condition_mul_1 {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : local_equation_condition h) : local_equation_condition (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, eval2_smul_of_is_homogeneous, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, eval2_smul_of_is_homogeneous, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha

end is_locally_integral

open is_locally_integral

theorem locally_integral : is_locally_integral := by
  unfold is_locally_integral valuation_approximation_condition_4
  intro h_loc_10724 h_loc_11925 h_arg_1597 h_loc_22465 h_arg_14714 h_loc_3995 k _ _ V U s t PrimitiveIdempotentData D ω κ h O hU ht h_arg_12275 hκ hD hh hO
  have h_loc_6529 : ∀ c : k, algebraMap k V.K c ∈ O := algebra_map_mem_of_generator_mem O hO.1
  have h_mem_1740 : ∀ f, (∀ x ∈ U.1, formal_series_relation x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact h_loc_6529 r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, h_mem_1407, O', h_arg_9838, hdom⟩ := h_loc_11925 k V U O hU h_mem_1740
  obtain ⟨I, hli, h_loc_18213⟩ := h_arg_1597 k V U s t x ht hxU
  obtain ⟨p, h_arg_11727, h_arg_6546⟩ := h_loc_22465 k V x h_mem_1407
  obtain ⟨hx0, h_loc_24398, h_arg_14124⟩ := hD x h_mem_1407
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with h_loc_19799
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (h_arg_14714 k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (h_arg_14714 k V)
  have hlo_136 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hlo_136.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := h_loc_18213 (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => exists_derivation_lift ρ hρ (d l) (hreg l)
  have h_loc_13370 : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => h_loc_13370 (I i)
  have h_loc_14963 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (exists_section_derivative_matrix d' p) := by
    choose e he hed using fun i => h_arg_6546 (t (I i)) (h_loc_13370 (I i))
    choose e' lie_bracket_eq_zero_of_ne using fun i l => (he i l : ∃ a, ρ a = e i l)
    have height_bihomogeneous_le : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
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
    have h1 := hρ (h_le_7173.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨eva_108, ⟨e, he⟩, ⟨e', lie_bracket_eq_zero_of_ne⟩⟩ := hh x hxU
  obtain ⟨h_ne_zero_782, h_arg_2291⟩ := div_ne_zero_iff.1 eva_108
  have h_loc_10549 : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, lie_bracket_eq_zero_of_ne, mul_inv_cancel₀ eva_108, map_one]
  have h_le_1549 : ρ (e * hx0) = h := by
    rw [map_mul, he, h_loc_24398, div_mul_cancel₀ _ h_arg_2291]
  obtain ⟨u, hu, h_loc_2086, com_102⟩ := h_loc_10724 (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom h_loc_14963 h_arg_11727 hunit (by rw [h_le_1549]; exact h_ne_zero_782) (ideal_condition_mul_1 h_loc_10549 h_arg_14124)
  have h_loc_19749 : ρ (exists_section_derivative_matrix d' u) = exists_section_derivative_matrix d fun i => ρ (u i) := derivations_compatible_under_map ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, h_arg_8367⟩ := hκ x hxU
    have complex_function_pairing : top_form_regular_at x (κ⁻¹ • ω) :=
      (h_arg_12275.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact h_arg_8367)
    obtain ⟨T, c, z, hc, hz, h_loc_18924⟩ := complex_function_pairing
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := h_loc_18213 (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := h_loc_3995 k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, h_arg_9838 (hdom.1 s0), ?_⟩
    rw [← h_loc_19799] at hs0
    simp only [hy] at hs0
    rw [h_loc_18924]
    have h_loc_12471 : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', h_loc_12471, plucker_coordinates, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, map_iterated_derivation ρ d' d hd', h_le_1549]⟩
  · apply one_le_valuation_of_le h_arg_9838
    rw [h_loc_19749] at h_loc_2086 com_102
    rw [h_le_1549] at com_102
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply h_loc_2086
      unfold exists_section_derivative_matrix
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end w_arith.MonotoneChainCompleteness
